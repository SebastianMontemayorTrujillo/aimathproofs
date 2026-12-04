#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <numeric>
#include <string_view>
#include <vector>

using u64 = uint64_t;
using u128 = __uint128_t;
using i128 = __int128_t;

u64 modular_power(u64 a, u64 b, u64 modulus) {
    u64 result = 1;
    for (; b; b >>= 1, a = u128(a) * a % modulus)
        if (b & 1) result = u128(result) * a % modulus;
    return result;
}

// Deterministic Miller–Rabin for unsigned 64-bit integers.
bool is_prime(u64 n) {
    if (n < 2) return false;
    for (u64 p : {2,3,5,7,11,13,17,19,23,29,31,37})
        if (n % p == 0) return n == p;
    int s = __builtin_ctzll(n - 1);
    u64 d = (n - 1) >> s;
    for (u64 a : {2,325,9375,28178,450775,9780504,1795265022}) {
        if (a % n == 0) continue;
        u64 value = modular_power(a % n, d, n);
        if (value == 1 || value == n - 1) continue;
        for (int j = 1; j < s && value != n - 1; ++j)
            value = u128(value) * value % n;
        if (value != n - 1) return false;
    }
    return true;
}

u64 totient(u64 n) {
    u64 result = n;
    for (u64 p = 2; p <= n / p; ++p) {
        if (n % p) continue;
        result -= result / p;
        do n /= p; while (n % p == 0);
    }
    if (n > 1) result -= result / n;
    return result;
}

void families(unsigned bound) {
    std::vector<unsigned> phi(bound + 1), sigma(bound + 1);
    std::iota(phi.begin(), phi.end(), 0);
    for (unsigned p = 2; p <= bound; ++p)
        if (phi[p] == p)
            for (unsigned n = p; n <= bound; n += p) phi[n] -= phi[n] / p;
    for (unsigned d = 1; d <= bound; ++d)
        for (unsigned n = d; n <= bound; n += d) sigma[n] += d;
    unsigned found = 0;
    for (unsigned b = 2; b <= bound; ++b) {
        if (sigma[b] >= 2 * b) continue;
        unsigned D = 2 * b - sigma[b], E = 2 * (sigma[b] - b);
        if (E % D) continue;
        u64 d = E / D;
        if (d % 2 || totient(phi[b] * d) != E) continue;
        ++found;
        printf("FAMILY b=%u d=%lu D=%u E=%u\n", b, d, D, E);
    }
    printf("b<=%u families=%u\n", bound, found);
}

struct Search {
    const unsigned bound, prefix_bound, depth;
    std::vector<unsigned> phi, sigma, least, primes, largest, radical;
    u64 b, C, D, E, F, t = 0, H = 0, required;
    u64 matches = 0, visits = 0, repeated = 0;

    Search(unsigned B, unsigned P, unsigned K):
        bound(B), prefix_bound(P), depth(K), phi(B + 1), sigma(B + 1),
        least(std::max(6 * B, P) + 1), largest(B + 1), radical(2 * B + 1) {
        for (unsigned p = 2; p < least.size(); ++p) {
            if (least[p]) continue;
            if (p <= P) primes.push_back(p);
            least[p] = p;
            for (u64 n = u64(p) * p; n < least.size(); n += p)
                if (!least[n]) least[n] = p;
        }
        phi[1] = sigma[1] = radical[1] = largest[1] = 1;
        for (unsigned n = 2; n < radical.size(); ++n) {
            unsigned p = least[n], d = n / p;
            radical[n] = d % p ? radical[d] * p : radical[d];
            if (n > bound) continue;
            largest[n] = std::max(p, largest[d]);
            if (d % p) {
                phi[n] = phi[d] * (p - 1);
                sigma[n] = sigma[d] * (p + 1);
            } else {
                phi[n] = phi[d] * p;
                do d /= p; while (d % p == 0);
                sigma[n] = p * sigma[n / p] + sigma[d];
            }
        }
    }

    std::vector<unsigned> divisors(unsigned n) const {
        std::vector<unsigned> result{1};
        while (n > 1) {
            unsigned p = least[n], power = 1;
            size_t count = result.size();
            do {
                n /= p;
                power *= p;
                for (size_t i = 0; i < count; ++i) result.push_back(result[i] * power);
            } while (n % p == 0);
        }
        return result;
    }

    void hit(u64 q, unsigned exponent = 1) {
        u128 n = b;
        for (unsigned i = 0; i < exponent; ++i) n *= q;
        if (n <= 76 || (exponent == 1 && b == 10)) return;
        ++matches;
        if (n <= UINT64_MAX) printf("HIT n=%lu ", u64(n));
        printf("b=%lu q=%lu a=%u t=%lu H=%lu\n", b, q, exponent, t, H);
    }

    void candidate(u64 R, u64 r, u64 need) {
        if (C % r == 0 || (need != 1 && need != r)) return;
        u128 m = u128(t) * R * r;
        if (m >= UINT64_MAX || m + 1 <= largest[b]) return;
        if (is_prime(r) && is_prime(u64(m) + 1)) hit(u64(m) + 1);
    }

    void finish(u64 R, u64 f, u64 min_r) {
        // After adjoining the last prime r, D*R*r - F*f*(r-1) = H.
        i128 coefficient = i128(D) * R - i128(F) * f;
        i128 rhs = i128(H) - i128(F) * f;
        u64 need = required / std::gcd(required, R);
        if (coefficient == 0) {
            if (rhs != 0) return;
            // If no prime is missing, r is genuinely free. The families scan
            // independently checks all such cases on a larger cofactor range.
            if (need == 1) printf("FREE b=%lu d=%lu\n", b, t * R);
            else if (need >= min_r) candidate(R, need, need);
            return;
        }
        if (rhs % coefficient || rhs / coefficient < i128(min_r) ||
            rhs / coefficient > UINT64_MAX) return;
        candidate(R, u64(rhs / coefficient), need);
    }

    void search(u64 R, u64 f, unsigned first, unsigned count) {
        ++visits;
        if (count == 1) {
            finish(R, f, first ? u64(primes[first - 1]) + 1 : 2);
            return;
        }
        u128 FR = u128(F) * f, DR = u128(D) * R;
        u64 need = required / std::gcd(required, R);
        for (unsigned i = first; i < primes.size(); ++i) {
            unsigned p = primes[i];
            if (u128(t) * R * p >= UINT64_MAX) break;
            // By Bernoulli, all count factors together decrease the
            // totient ratio by at most count/p.
            if (FR > DR && (FR - DR) * p >= FR * count) break;
            // A positive deficit cannot shrink when adding more primes.
            if (DR >= FR && (DR - FR) * p + FR >= H) break;
            if (need > 1 && least[need] < p) break;
            if (C % p) search(R * p, f * (p - 1), i + 1, count - 1);
        }
    }

    void repeated_prime() {
        // If q is the largest prime factor of b*q^a, q never divides phi(b).
        for (unsigned m : divisors(3 * sigma[b] - 2 * b)) {
            u64 q = u64(m) + 1;
            if (q <= largest[b] || !is_prime(q)) continue;
            ++repeated;
            if (u128(sigma[b]) * (q * q + q + 1) + u128(totient(C * m)) * m ==
                u128(2) * b * q * q) hit(q, 2);
        }
        unsigned s = sigma[b];
        while (s > 1) {
            u64 q = least[s];
            unsigned v = 0;
            do { s /= q; ++v; } while (s % q == 0);
            if (q <= largest[b]) continue;
            u128 power = u128(q) * q, power_sum = power + q + 1;
            u128 twice_phi = u128(totient(C * (q - 1))) * (q - 1);
            for (unsigned a = 3; a <= v + 2; ++a) {
                power *= q;
                power_sum += power;
                twice_phi *= q;
                ++repeated;
                if (sigma[b] * power_sum + twice_phi == 2 * b * power) hit(q, a);
            }
        }
    }

    void run() {
        for (b = 2; b <= bound; ++b) {
            if (sigma[b] >= 2 * b) continue;
            C = phi[b];
            F = phi[C];
            D = 2 * b - sigma[b];
            E = 2 * (sigma[b] - b);
            if (depth == 0) { repeated_prime(); continue; }
            if (b == 10 || (D > F && E / (D - F) < largest[b])) continue;
            u64 gcd = std::gcd(D, F);
            if (E % gcd) continue;
            for (unsigned divisor : divisors(E)) {
                t = divisor;
                if (b > 2 && t % 2) continue;
                H = E / t;
                if (H % gcd) continue;
                required = radical[t] / std::gcd<u64>(radical[t], C);
                if (required == 1 && D == F + H && t + 1 > largest[b] &&
                    is_prime(t + 1)) hit(t + 1);
                for (unsigned k = 1; k <= depth; ++k) search(1, 1, 0, k);
            }
        }
        printf("B=%u P=%u K=%u visits=%lu repeat_candidates=%lu solutions=%lu\n",
            bound, prefix_bound, depth, visits, repeated, matches);
    }
};

int main(int argc, char **argv) {
    if (argc == 3 && std::string_view(argv[1]) == "families") {
        families(std::strtoul(argv[2], nullptr, 10));
        return 0;
    }
    if (argc != 4) return 2;
    Search search(std::strtoul(argv[1], nullptr, 10), std::strtoul(argv[2], nullptr, 10),
                  std::strtoul(argv[3], nullptr, 10));
    search.run();
}
