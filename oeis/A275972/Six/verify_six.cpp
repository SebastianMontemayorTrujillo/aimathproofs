// A275972. Finite check based on @Value-DD, Left to Solve note 733239.
// c++ -O3 -std=c++20 verify_six.cpp -o verify_six && ./verify_six
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <cstdlib>
#include <iostream>

using std::int64_t;
using std::uint64_t;
constexpr int limit = 667;
std::array<int64_t, limit + 1> count{};
int64_t prefixes = 0;

struct Bits {
    uint64_t words[limit / 64 + 2]{};

    void set(int i) { words[i / 64] |= uint64_t{1} << (i % 64); }
    bool has(int i) const { return words[i / 64] >> (i % 64) & 1; }

    // Bits at positions i, ..., i+63, with zero padding on the right.
    uint64_t window(int i) const {
        int w = i / 64, b = i % 64;
        return (words[w] >> b) | (b ? words[w + 1] << (64 - b) : 0);
    }
};

// Positive differences of subset sums. Repetitions do not change a bit mask.
using Diff = std::array<int,40>;

void finish(int sum, int start, const Diff &D) {
    ++prefixes;
    Bits direct, reversed, parity[2];
    for (int t : D) {
        direct.set(t);
        reversed.set(limit - t);
        parity[t % 2].set(limit / 2 - t / 2);
    }
    // For the last two parts x < y with m = x+y, exclude all four possible
    // absolute differences x, y, y-x and x+y that meet the old differences.
    for (int m = 2*start+1; m <= limit-sum; ++m) {
        if (direct.has(m)) continue;
        int last = (m-1)/2;
        for (int x = start; x <= last; x += 64) {
            int y = m-x;
            uint64_t forbidden = direct.window(x) | reversed.window(limit-y)
                | parity[m%2].window(limit/2 - (y-x)/2);
            uint64_t range = ~uint64_t{0} >> std::max(0, 63-(last-x));
            count[sum+m] += std::popcount(range & ~forbidden);
        }
    }
}

void search(int remaining, int sum, int start, const Diff &D, int length) {
    if (remaining == 2) {
        finish(sum, start, D);
        return;
    }
    int stop = (limit-sum-remaining*(remaining-1)/2) / remaining;
    for (int z = start; z <= stop; ++z) {
        if (std::find(D.begin(), D.begin()+length, z) != D.begin()+length) continue;
        Diff next;
        int n = 0;
        next[n++] = z;
        for (int i = 0; i < length; ++i) {
            next[n++] = D[i];
            next[n++] = D[i]+z;
            next[n++] = std::abs(D[i]-z);
        }
        search(remaining-1, sum+z, z+1, next, n);
    }
}

int main() {
    search(6, 0, 1, {}, 0);
    int64_t total = 0;
    for (int n = 0; n <= limit; ++n) total += count[n];
    if (prefixes != 20176676 || total != 95776417270LL) {
        std::cerr << prefixes << " prefixes, " << total << " partitions\n";
        return 1;
    }
    for (int n = 2; n < limit; n += 2) {
        if (count[n-1] < count[n] || count[n+1] < count[n] ||
            (count[n-1] > count[n]) != (n >= 66) ||
            (count[n+1] > count[n]) != (n >= 62)) return 1;
    }
    std::cout << "n,D6\n";
    for (int n = 0; n <= limit; ++n)
        std::cout << n << ',' << count[n] << '\n';
}
