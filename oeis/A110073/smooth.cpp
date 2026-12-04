#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <vector>

using u64 = uint64_t;
using u128 = __uint128_t;

struct SmoothSearch {
    const std::vector<unsigned> primes{2,3,5,7,11,13,17,19,23,29,31,37,41,43,47};
    std::vector<unsigned> masks;
    u64 bound, visited = 0, matches = 0;
    unsigned prime_bound;

    void descend(unsigned first, u64 n, u64 phi, u64 sigma, unsigned mask) {
        ++visited;
        u64 twice_phi = phi;
        for (unsigned m = mask; m; m &= m - 1)
            twice_phi -= twice_phi / primes[__builtin_ctz(m)];
        if (u128(sigma) + twice_phi == u128(2) * n) {
            printf("n=%lu sigma=%lu phi=%lu phi_phi=%lu\n", n, sigma, phi, twice_phi);
            ++matches;
        }
        for (unsigned i = first; i < masks.size(); ++i) {
            u64 p = primes[i];
            if (p > bound / n) break;
            u64 power = p, F = p - 1;
            u128 S = 1 + p;
            unsigned factor_mask = masks[i];
            while (power <= bound / n && S * sigma < u128(2) * power * n) {
                descend(i + 1, n * power, phi * F, u64(sigma * S), mask | factor_mask);
                if (power > bound / n / p) break;
                power *= p;
                F *= p;
                S += power;
                factor_mask |= 1U << i;
            }
        }
    }

    void run() {
        for (unsigned p : primes) {
            if (p > prime_bound) break;
            unsigned mask = 0;
            for (unsigned i = 0; primes[i] < p; ++i)
                if ((p - 1) % primes[i] == 0) mask |= 1U << i;
            masks.push_back(mask);
        }
        descend(0, 1, 1, 1, 0);
        printf("N=%lu P=%u deficient smooth integers visited=%lu solutions=%lu\n",
            bound, prime_bound, visited, matches);
    }
};

int main(int argc, char **argv) {
    if (argc != 3) return 2;
    SmoothSearch search;
    search.bound = std::strtoull(argv[1], nullptr, 10);
    search.prime_bound = std::strtoul(argv[2], nullptr, 10);
    search.run();
}
