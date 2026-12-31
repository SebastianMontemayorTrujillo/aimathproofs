// OEIS A275972. Rank counts and incidence samples for six parts.
// Method of @Value-DD, Left to Solve board, note 733239.
// Compile with c++ -O3 -std=c++17 rank.cpp -o rank and run in an empty directory.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <numeric>
#include <unordered_map>
#include <vector>

using namespace std;
using Normal = array<int,6>;
constexpr int N = 301;
vector<Normal> normals;
bool leastPair[N][N];

void makeNormals() {
    for (int i = 0; i < 729; ++i) {
        Normal a;
        int j = i;
        for (int& x : a) { x = j%3 - 1; j /= 3; }
        auto lead = find_if(a.begin(), a.end(), [](int x) { return x != 0; });
        if (lead != a.end() && *lead == 1 && find(a.begin(), a.end(), -1) != a.end())
            normals.push_back(a);
    }
    assert(normals.size() == N);
}

// Primitive exterior coordinates, with the first nonzero entry positive,
// identify each row space. Entries are in [-4,4], and 9^20 fits in uint64_t.
template<size_t L>
uint64_t key(const array<int,L>& minors, int divisor) {
    assert(divisor > 0);
    for (int x : minors) if (x) {
        if (x < 0) divisor = -divisor;
        break;
    }
    uint64_t code = 0;
    for (int x : minors) {
        int digit = x / divisor + 4;
        assert(0 <= digit && digit < 9);
        code = 9*code + digit;
    }
    return code;
}

// A nonnegative cofactor vector, up to sign, is a nonnegative kernel vector.
// The supports of these vectors cover all columns iff a strictly positive
// kernel vector exists. Sum the covering vectors for the reverse implication.
template<size_t R>
bool cover(int& mask, const array<int,R>& column, const array<int,R>& cofactor) {
    bool pos = false, neg = false;
    int support = 0;
    for (size_t i = 0; i < R; ++i) {
        pos |= cofactor[i] > 0;
        neg |= cofactor[i] < 0;
        if (cofactor[i]) support |= 1 << column[i];
    }
    if (pos && neg) return false;
    mask |= support;
    return support != 0;
}

int p2[6][6], p3[6][6][6];
void indexMinors() {
    int s = 0, t = 0;
    for (int i = 0; i < 6; ++i) for (int j = i+1; j < 6; ++j) {
        p2[i][j] = s++;
        for (int k = j+1; k < 6; ++k) p3[i][j][k] = t++;
    }
}

array<int,15> pairMinors(int a, int b) {
    array<int,15> u;
    for (int i = 0; i < 6; ++i) for (int j = i+1; j < 6; ++j)
        u[p2[i][j]] = normals[a][i]*normals[b][j] - normals[a][j]*normals[b][i];
    return u;
}

// Sort six positive parts and restore all labelings by their multinomial weight.
using Counts = array<int64_t,3>;
array<Counts,73> totals{};
void visit(Normal& part, int i, int n) {
    if (i < 6) {
        for (int x = i ? part[i-1] : 1; n + (6-i)*x <= 72; ++x) {
            part[i] = x;
            visit(part, i+1, n+x);
        }
        return;
    }
    int64_t w = 720;
    for (int j = 1, same = 1; j < 6; ++j) {
        same = part[j-1] == part[j] ? same+1 : 1;
        w /= same;
    }
    int active[N], h = 0, marked = 0;
    for (int a = 0; a < N; ++a) {
        if (inner_product(part.begin(),part.end(),normals[a].begin(),0)) continue;
        for (int j = 0; j < h; ++j) marked += leastPair[active[j]][a];
        active[h++] = a;
    }
    totals[n][0] += w;
    totals[n][1] += w*h;
    totals[n][2] += w*marked;
}

int main() {
    makeNormals();
    indexMinors();
    unordered_map<uint64_t,int> first2, first3;
    first3.reserve(800000);
    int pairs = 0, triples = 0, marked = 0;
    map<array<int,4>,int> histogram;
    for (int a = 0; a < N; ++a) for (int b = a+1; b < N; ++b) {
        auto u = pairMinors(a,b);
        int g2 = 0, support = 0;
        for (int m : u) g2 = gcd(g2,m);
        for (int i = 0; i < 6; ++i) for (int j = i+1; j < 6; ++j)
        for (int k = j+1; k < 6; ++k) {
            array<int,3> cof{u[p2[j][k]], -u[p2[i][k]], u[p2[i][j]]};
            if (cover<3>(support, {i,j,k}, cof)) {
                // Normalizing the primitive cofactor vector to sum one gives this denominator.
                int d = abs(cof[0]+cof[1]+cof[2]) / gcd(gcd(cof[0],cof[1]),cof[2]);
                assert(12 % d == 0);
            }
        }
        if (support != 63) continue;
        ++pairs;
        // Traversal in lexicographic order gives the minimum index in each span.
        leastPair[a][b] = first2.emplace(key(u,g2),a).first->second == a;
    }
    assert(pairs == 35700 && first2.size() == 26900);

    for (int a = 0; a < N; ++a) for (int b = a+1; b < N; ++b) {
        auto u = pairMinors(a,b);
        for (int c = b+1; c < N; ++c) {
            array<int,20> v;
            int g3 = 0, support = 0;
            for (int i = 0; i < 6; ++i) for (int j = i+1; j < 6; ++j)
            for (int k = j+1; k < 6; ++k) {
                int m = normals[c][i]*u[p2[j][k]] - normals[c][j]*u[p2[i][k]]
                      + normals[c][k]*u[p2[i][j]];
                v[p3[i][j][k]] = m;
                g3 = gcd(g3,m);
            }
            if (!g3) continue;
            int D = 0, g = 0;
            for (int i = 0; i < 6; ++i) for (int j = i+1; j < 6; ++j)
            for (int k = j+1; k < 6; ++k) for (int l = k+1; l < 6; ++l) {
                array<int,4> cof{v[p3[j][k][l]], -v[p3[i][k][l]],
                                v[p3[i][j][l]], -v[p3[i][j][k]]};
                cover<4>(support, {i,j,k,l}, cof);
                int m = abs(cof[0]+cof[1]+cof[2]+cof[3]);
                D = max(D,m);
                g = gcd(g,m);
            }
            if (support != 63) continue;
            ++triples;
            if (first3.emplace(key(v,g3),a).first->second != a || !leastPair[b][c])
                continue;
            ++marked;
            ++histogram[{D,g,D/g,g/gcd(g,g3)}];
        }
    }
    assert(triples == 2076360 && first3.size() == 795495 && marked == 1301290);
    cerr << pairs << " pairs, " << first2.size() << " planes, " << triples
         << " triples, " << first3.size() << " rank-3 spans, " << marked << " marked triples\n";
    ofstream out("histogram.csv");
    out << "D,g,h,o,count\n";
    for (auto [v,count] : histogram)
        out << v[0] << ',' << v[1] << ',' << v[2] << ',' << v[3] << ',' << count << '\n';
    out.close();
    assert(out);

    Normal part;
    visit(part,0,0);
    ofstream table("samples.csv");
    table << "n,T,S1,S2\n";
    for (int n = 1; n <= 72; ++n)
        table << n << ',' << totals[n][0] << ',' << totals[n][1] << ',' << totals[n][2] << '\n';
    table.close();
    assert(table);
}
