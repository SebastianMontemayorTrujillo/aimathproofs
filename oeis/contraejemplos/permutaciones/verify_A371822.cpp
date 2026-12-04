// Reproduce the insertion-and-rotation obstruction for OEIS A371822, row 17.
// Build using c++ -O2 -std=c++20 verify_A371822.cpp -o verify_A371822
// Run ./verify_A371822. The checker does not need input or external libraries.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <set>
#include <vector>
#include <iostream>

using Row = std::array<int, 17>;
using Six = std::array<int, 6>;

constexpr std::array<int, 14> published = {11,6,1,14,9,4,12,7,2,10,5,13,8,3};
constexpr Row greedy = {8,3,16,11,6,1,14,9,17,4,12,7,15,2,10,5,13};
constexpr Row arnarson = {6,14,10,2,13,17,5,8,3,12,9,16,1,7,11,4,15};

// Patience sorting computes the longest increasing or decreasing subsequence.
int monotoneLength(const Row& row, int sign) {
    Row tails{};
    int size = 0;
    for (int v : row) {
        const int target = sign * v;
        auto it = std::lower_bound(tails.begin(), tails.begin() + size, target);
        if (it == tails.begin() + size) ++size;
        *it = target;
    }
    return size;
}

// Lexicographic Lehmer rank, with digits counting smaller elements to the right.
int patternRank(const Six& xs) {
    int rank = 0;
    for (int i = 0; i < 6; ++i) {
        int digit = 0;
        for (int j = i + 1; j < 6; ++j) digit += xs[j] < xs[i];
        rank = rank * (6 - i) + digit;
    }
    return rank;
}

// Enumerate every 6-subsequence in increasing order of its positions.
int countSix(const Row& row) {
    std::array<bool, 720> seen{};
    for (int a=0; a<12; ++a)
    for (int b=a+1; b<13; ++b)
    for (int c=b+1; c<14; ++c)
    for (int d=c+1; d<15; ++d)
    for (int e=d+1; e<16; ++e)
    for (int f=e+1; f<17; ++f)
        seen[patternRank({row[a],row[b],row[c],row[d],row[e],row[f]})] = true;
    return std::count(seen.begin(), seen.end(), true);
}

using Permutation = std::vector<int>;

// Build order-type codes by removing the smallest selected label, recording
// its position among the selected labels. This code and patternRank use
// different rankings of the six-patterns.
int totalPatterns(const Permutation& p) {
    using Integer = std::uint64_t;
    const int n = static_cast<int>(p.size());
    std::vector<unsigned> before(n);
    unsigned encountered = 0;
    for (int value : p) {
        before[value - 1] = encountered;
        encountered |= 1u << (value - 1);
    }
    std::vector<Integer> offsets(n+1,0);
    Integer factorial = 1;
    for (int k = 1; k <= n; ++k) {
        offsets[k] = offsets[k-1] + factorial;
        factorial *= k;
    }
    const unsigned limit = 1u << n;
    std::vector<Integer> code(limit,0);
    std::vector<Integer> keys;
    keys.reserve(limit-1);
    for (unsigned subset = 1; subset < limit; ++subset) {
        const int k = std::popcount(subset);
        const int smallest = std::countr_zero(subset);
        const unsigned remaining = subset & (subset-1);
        code[subset] = k*code[remaining] + std::popcount(before[smallest] & subset);
        keys.push_back(offsets[k] + code[subset]);
    }
    std::sort(keys.begin(),keys.end());
    return static_cast<int>(std::unique(keys.begin(),keys.end())-keys.begin());
}

Permutation greedyNext(const Permutation& previous) {
    const int n = static_cast<int>(previous.size()+1);
    std::set<Permutation> candidates;
    for (int pos=0; pos<n; ++pos) {
        Permutation p;
        p.reserve(n);
        const auto split = previous.begin() + pos;
        p.insert(p.end(), previous.begin(), split);
        p.push_back(n);
        p.insert(p.end(), split, previous.end());
        for (int shift=0; shift<n; ++shift) {
            candidates.insert(p);
            std::rotate(p.begin(),p.begin()+1,p.end());
        }
    }
    Permutation best;
    int bestScore = -1;
    for (const auto& p : candidates) {
        const int score = totalPatterns(p);
        if (score > bestScore) {
            bestScore = score;
            best = p;
        }
    }
    std::cout << "n=" << n << " candidates=" << candidates.size() << " bestScore=" << bestScore << '\n';
    return best;
}

int main() {
    // Check the ranking is a bijection on all 720 patterns.
    Six pattern{1,2,3,4,5,6};
    int expected = 0;
    do {
        if (patternRank(pattern) != expected++) return 1;
    } while (std::next_permutation(pattern.begin(),pattern.end()));

    int count = 0, both = 0, superpatterns = 0, bestAmongBoth = 0;
    for (int shift = 0; shift < 14; ++shift)
    for (int i = 0; i < 15; ++i)
    for (int j = i+1; j < 16; ++j)
    for (int k = j+1; k < 17; ++k) {
        std::array<int,3> extra{15,16,17};
        do {
            Row row{};
            int next = shift;
            for (int pos = 0; pos < 17; ++pos) {
                if (pos == i) row[pos] = extra[0];
                else if (pos == j) row[pos] = extra[1];
                else if (pos == k) row[pos] = extra[2];
                else row[pos] = published[next++ % 14];
            }
            ++count;
            if (monotoneLength(row,1) < 6 || monotoneLength(row,-1) < 6)
                continue;
            ++both;
            const int total = countSix(row);
            bestAmongBoth = std::max(bestAmongBoth, total);
            superpatterns += (total == 720);
        } while (std::next_permutation(extra.begin(),extra.end()));
    }
    std::cout << "continuations: " << count
              << "\nwith both monotone patterns: " << both
              << "\nmaximum among those with both: " << bestAmongBoth
              << "\n6-superpatterns: " << superpatterns
              << "\npatterns in computed greedy row: " << countSix(greedy)
              << "\npatterns in Arnarson's independent example: " << countSix(arnarson) << '\n';
    Permutation computed(published.begin(),published.end());
    for (int n=15; n<=17; ++n) computed = greedyNext(computed);
    if (!std::equal(computed.begin(),computed.end(),greedy.begin())) return 1;

    // The b-file and lexicographic specification already disagree at n=3.
    // Also check the literal recurrence from row 1.
    Permutation literal{1};
    for (int n=2; n<=17; ++n) literal = greedyNext(literal);
    if (!std::equal(literal.begin(),literal.end(),greedy.rbegin())) return 1;
    return !(count == 57120 && both == 6044 && bestAmongBoth == 710 &&
             superpatterns == 0 && countSix(greedy) == 710 && countSix(arnarson) == 720);
}
