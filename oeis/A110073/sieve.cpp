#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <vector>

using u64 = uint64_t;
using u32 = uint32_t;

int main(int argc, char **argv) {
    if (argc != 2) return 2;
    u32 bound = std::strtoul(argv[1], nullptr, 10);
    std::vector<u32> primes;
    for (u32 n = 2; u64(n) * n <= bound; ++n) {
        bool is_prime = true;
        for (u32 p : primes) {
            if (u64(p) * p > n) break;
            if (n % p == 0) { is_prime = false; break; }
        }
        if (is_prime) primes.push_back(n);
    }

    // Index of the smallest prime factor of each odd composite <= bound/2.
    // Zero means prime or 1. Index 255 marks a prime index of at least 255.
    std::vector<uint8_t> small(bound / 4 + 1);
    for (size_t i = 1; i < primes.size(); ++i) {
        u32 p = primes[i];
        for (u64 d = u64(p) * p; d <= bound / 2; d += 2 * p)
            if (!small[d / 2]) small[d / 2] = std::min<size_t>(i, 255);
    }

    auto totient_of_even = [&](u32 n) {
        unsigned twos = __builtin_ctz(n);
        u32 odd = n >> twos;
        u32 phi = odd;
        while (odd > 1) {
            unsigned i = small[odd / 2];
            if (i == 0) { phi -= phi / odd; break; }
            if (i == 255) while (odd % primes[i]) ++i;
            u32 p = primes[i];
            phi -= phi / p;
            do odd /= p; while (odd % p == 0);
        }
        return phi << (twos - 1);
    };

    constexpr u32 block = 1 << 19;
    std::vector<u32> remainder(block), phi(block);
    std::vector<u64> sigma(block);
    u32 matches = 0, exceptions = 0, last = 0, through_bfile = 0;
    for (u32 start = 1; start <= bound; start += block) {
        u32 end = std::min<u64>(u64(bound) + 1, u64(start) + block);
        u32 size = end - start;
        for (u32 i = 0; i < size; ++i) {
            remainder[i] = phi[i] = start + i;
            sigma[i] = 1;
        }
        for (u32 p : primes) {
            if (u64(p) * p >= end) break;
            for (u64 n = (u64(start) + p - 1) / p * p; n < end; n += p) {
                u32 i = n - start, r = remainder[i] / p, power = p;
                u64 sum = p + 1;
                while (r % p == 0) {
                    r /= p;
                    power *= p;
                    sum += power;
                }
                remainder[i] = r;
                phi[i] -= phi[i] / p;
                sigma[i] *= sum;
            }
        }
        for (u32 i = 0; i < size; ++i) {
            u32 n = start + i, r = remainder[i], twice_phi;
            if (r > 1) {
                phi[i] -= phi[i] / r;
                sigma[i] *= u64(r) + 1;
            }
            if (phi[i] <= 2) twice_phi = 1;
            else {
                if ((sigma[i] & 1) || sigma[i] >= 2 * u64(n) ||
                    2 * (2 * u64(n) - sigma[i]) > phi[i]) continue;
                twice_phi = totient_of_even(phi[i]);
            }
            if (sigma[i] + twice_phi != 2 * u64(n)) continue;
            ++matches;
            if (n <= 118666490) ++through_bfile;
            last = n;
            bool predicted = n % 80 == 10 && n > 90;
            if (predicted) {
                u32 p = (n - 10) / 80, q = n / 10;
                for (u32 a : primes) {
                    if (u64(a) * a > q) break;
                    if (q % a == 0 || (u64(a) * a <= p && p % a == 0)) {
                        predicted = false;
                        break;
                    }
                }
            }
            if (n <= 76 || !predicted) {
                if (n > 76) ++exceptions;
                printf("n=%u sigma=%lu phi=%u phi_phi=%u\n", n, sigma[i], phi[i], twice_phi);
            }
        }
    }
    printf("N=%u matches=%u through_bfile=%u exceptions=%u last=%u\n",
        bound, matches, through_bfile, exceptions, last);
}
