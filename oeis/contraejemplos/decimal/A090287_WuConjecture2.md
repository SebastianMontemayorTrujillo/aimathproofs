# A counterexample to Wu’s second conjecture for A090287

**At $n=3{,}638{,}760{,}318{,}991$, A090287 is zero.** The index has 13 digits and satisfies $n\equiv1\pmod3$ and $n\equiv6\pmod{11}$. Wu’s Conjecture 2 predicts that every zero outside the even-length multiples of 11 has index divisible by 3. The sequence starts at index 0, and a zero means that every choice of the surrounding digit and positive repetition count gives a composite integer. [Wu, Conjecture 2, p. 5](https://arxiv.org/pdf/1503.08883v2#page=5) · [A090287](https://oeis.org/A090287)

## Proof

Write $R_m=(10^m-1)/9$. For a decimal digit $1\le d\le9$ and $m\ge1$, the sandwich about this particular index is

$$
F(d,m) = dR_m(10^{13}10^m+1)+n10^m.
$$

Set $M=10R_{24}$. Increasing $m$ by 24 changes $R_m$ by $10^m R_{24}$ and changes $10^m$ by $9\cdot10^mR_{24}$. Both differences are divisible by $M$ because $m\ge1$. Thus $F(d,m+24)\equiv F(d,m)\pmod M$ for every digit and positive length.

For the 216 pairs with $1\le d\le9$ and $1\le m\le24$, the smallest value of $\gcd(F(d,m),M)$ is 2 and the largest is 7,950,503. Every sandwich in that residue class shares that divisor and is greater than $n$. This proves that every sandwich is composite.

The following Python 3 code verifies all 216 gcd bounds by constructing the decimal strings directly.

```python
from math import gcd

n = 3638760318991
M = 10 * int("1" * 24)
g = []
for d in "123456789":
    for m in range(1, 25):
        outer = d * m
        g.append(gcd(int(outer + str(n) + outer), M))
assert (len(str(n)), n % 3, n % 11) == (13, 1, 6)
assert (len(g), min(g), max(g)) == (216, 2, 7950503)
```

The search treated $n$ as an unknown residue for each candidate divisor. It selected compatible congruences covering the possible pairs of digit and length, then combined them by the Chinese remainder theorem. For this witness, the residues modulo $3,7,11,13,37,73,101,137,9901$ are respectively $1,0,6,5,9,0,0,28,6967$. These primes cover digits 1, 3, 7 and 9. Digits 2, 4, 6 and 8 give an even integer, and digit 5 gives a multiple of 5.

## An infinite family

The same divisors work after appending any multiple of 24 zeros to the center. For $t\ge0$, let $N=n10^{24t}$, and write $F_N$ for the sandwich with center $N$. Since $N$ has $13+24t$ digits,

$$
F_N(d,m)-F_n(d,m)=(10^{24t}-1)\,10^m(dR_m10^{13}+n).
$$

The first factor is divisible by $R_{24}$ and the second by 10. Thus the difference is divisible by $M$. The factor already certified for $F_n(d,m)$ also divides $F_N(d,m)$ and is smaller than $N$. Each $N$ has odd width and is 1 modulo 3. This gives infinitely many distinct counterexamples.

## Lean verification

The companion certificate formalizes the specific index $n=3{,}638{,}760{,}318{,}991$ and the universal quantifier over surrounding lengths. It uses only Lean's `Init` library. From the directory containing the file, run

```sh
lean -j 1 A090287_WuConjecture2.lean
```

Lean 4.36.0 prints

```text
'A090287.witness_zero' depends on axioms: [propext, Quot.sound]
'A090287.refutes_wu_conjecture2' depends on axioms: [propext, Quot.sound]
```

## Prior art

Wu’s 2015 paper already refutes the original A090287 conjecture with $n=231$ and $420$, both divisible by 3. It then proposes Conjecture 2 and reports a search with 4,919 exceptional indices through $10^7$, all divisible by 3. The OEIS entry and its revision history record the earlier disproof. The A090287 table covers indices 0 through 365. The related A338366 lists the least repdigit giving a prime, and A338712 lists candidate outer repdigits. I found no earlier refutation of Conjecture 2 in these sources or in searches by conjecture wording, paper title, sequence number, and witness. Minimality remains open here. [Wu’s paper](https://arxiv.org/abs/1503.08883) · [OEIS revisions](https://oeis.org/history?seq=A090287) · [OEIS table](https://oeis.org/A090287/b090287.txt) · [A338366](https://oeis.org/A338366) · [A338712](https://oeis.org/A338712)

Two related results concern different digit placements. A disproof for A256481 treats appending a repdigit on the right, Wu’s Conjecture 4. Jones and Lamarche place the repeated digit in the middle between two copies of a fixed integer. [A256481 disproof](https://github.com/GuillaumeBAUD-coder/open-math-agents/pull/7125) · [Jones and Lamarche, equation (1.1)](https://math.colgate.edu/~integers/p10erdos/p10erdos.pdf)
