#include <array>
#include <cstdlib>
#include <iostream>
#include <string>
#include <algorithm>
using U = __uint128_t;
std::array<unsigned, 100000> sum;
std::array<U, 39> powers;
unsigned sd(U n) {
    unsigned s = 0;
    while (n >= 100000) {
        s += sum[n % 100000];
        n /= 100000;
    }
    return s + sum[n];
}
std::string str(U n) {
    std::string s;
    do { s += '0' + n % 10; n /= 10; } while(n);
    std::reverse(s.begin(), s.end());
    return s;
}
int p, d, cutoff, support, hits;
unsigned long long tested;
void test(U m) {
    if (m % p) return;
    auto n = m / p;
    if (n % 10 == 0) return;
    tested++;
    for(int k = p+1; k <= cutoff; k++) {
        if (sd(n*k) == k) return;
    }
    std::cout << p << " " << d << " " << str(n) << " " << str(m) << std::endl;
    ++hits;
}
void gen(U m, int i, int rem, int slots) {
    if (slots == 0) {
        if (rem == 0) test(m);
        return;
    }
    for (int j = i; j < d-1; j++) {
        for (int a = 1; a <= std::min(9, rem-slots+1); a++) {
            if (rem-a <= 9*(slots-1)) gen(m + a*powers[j], j+1, rem-a, slots-1);
        }
    }
}
int main(int argc, char** argv) {
    for(unsigned i = 1; i < sum.size(); i++) sum[i] = i%10 + sum[i/10];
    powers[0] = 1;
    for(int i = 1; i < (int)powers.size(); i++) powers[i] = 10*powers[i-1];
    if (argc != 4) {
        std::cerr << "Usage: sparse p digits support\n";
        return 2;
    }
    p = atoi(argv[1]);
    const int maxDigits = atoi(argv[2]), maxSupport = atoi(argv[3]);
    // These bounds keep n*k within the unsigned 128-bit accumulator.
    if (p < 2 || p > 11 || maxDigits < 2 || maxDigits > 36 ||
        maxSupport < 2 || maxSupport > maxDigits) return 2;
    for(d = 2; d <= maxDigits; d++) {
        cutoff = 9*(d+3);
        for(support = 2; support <= maxSupport; support++) {
            if (support > d) break;
            for (int a = 1; a < p && a <= 9; a++) {
                for(int b = 1; a+b <= p && b <=9; b++) {
                    gen(a*powers[d-1]+b,1,p-a-b,support-2);
                }
            }
        }
        std::cerr << "p=" << p << " d=" << d << " tested=" << tested << " hits=" << hits << std::endl;
    }
}
