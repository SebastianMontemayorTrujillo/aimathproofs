# A381927 has equal terms at indices 15 and 16

Let `tau(k)` count the positive divisors of `k`, let `sigma(d)` be their sum for `d`, and put

    C(k) = #{positive d dividing k with sigma(d) = tau(k)}.

Felix Huber defines `a(n)` to be the least positive `k` with `C(k) ≥ n`, starting at `n = 1`. The second conjecture says that `C(a(n)) = n`, equivalently that consecutive defined terms increase strictly. The counterexample is

    a(15) = a(16) = N = 19,804,679,294,400,     C(N) = 16.

The conjecture concerning infinitely many defined terms is a separate assertion. [OEIS entry](https://oeis.org/A381927) · [OEIS source, revision 12](https://raw.githubusercontent.com/oeis/oeisdata/main/seq/A381/A381927.seq)

## The witness

The prime factorization is

    N = 2^6 · 3^2 · 5^2 · 7 · 11 · 13 · 23 · 31 · 41 · 47.

Thus `tau(N) = 7 · 3 · 3 · 2^7 = 8064`. Its divisors having sum of divisors 8064 are

    2730, 2820, 2976, 3036, 3220, 3666, 4030, 4186,
    4305, 4324, 4485, 5005, 5781, 6355, 6601, 6721.

For example, `2730 = 2 · 3 · 5 · 7 · 13` and `sigma(2730) = 3 · 4 · 6 · 8 · 14 = 8064`. The local check in `verify_lcm.py` counts all divisors of `N` in complementary pairs, tests every divisor `d ≤ 8064`, and sums the divisor pairs of each such `d`. This bound is exhaustive because `sigma(d) ≥ d`.

## Proof of minimality by subset least common multiples

The following reductions and the finite integer calculation in `verify_lcm.py` prove that `N` is the only `k ∈ [1,N]` with `C(k) ≥ 15`.

1. Enumerate every possible value of `tau(k)` for `k ≤ N`. For any prime exponent multiset, placing its exponents in decreasing order on successive primes starting with 2 gives the smallest integer with that multiset. Closing a gap between primes decreases the product. Swapping exponents `a < b` on primes `p < q` decreases the product by the factor `(p/q)^(b-a)`. These operations preserve the divisor count. The recursion in `attainable_counts` grows precisely these ordered prime products up to `N`, including the empty product. The product of the first thirteen primes exceeds `N`, and `2^e ≤ N` bounds the first exponent. This yields 874 possible counts with maximum 12288.
2. For every possible count `t`, form the complete fiber `D(t) = {d ≥ 1 : sigma(d) = t}`. Since `d ≤ sigma(d)`, sieving divisor sums through 12288 suffices. Only 57 fibers have size at least 15.
3. Compute all subset least common multiples within each of these fibers, starting with 1. For each new member `d`, retain every existing value `L` and adjoin each `lcm(L,d) ≤ N`. Induction on the number of members processed proves this gives all eligible subset LCMs. Once the bound is exceeded, adding more members cannot decrease an LCM.
4. Keep each base `L` divisible by at least fifteen members of its fiber. For every multiple `k` of that base up to `N`, test `tau(k) = t` by exact trial division. A successful candidate has at least those fifteen qualifying divisors. Conversely, if `C(k) ≥ 15`, choose fifteen qualifying divisors. Their LCM divides `k` and is among the tested bases. This proves the final list covers every solution in the closed interval.

The sole returned integer is `N`. Since `C(N) = 16`, both minima are attained there.

## Independent exhaustion by prime valuations

The second implementation uses a different bound on divisor counts, computes divisor sums by prime factorization, and finds candidates by branching on prime valuations. It also returns just `N`.

For a prime power `p^e` dividing `k` exactly, its contribution to `tau(k)^4/k` is `(e+1)^4/p^e`. This is at most 1 for `p ≥ 16`, since `e+1 ≤ 2^e`. For each smaller prime the ratio of successive contributions is `((e+2)/(e+1))^4 / p`, decreasing with `e`. Hence the loop in `count_bound` finds the maximum for each of the six smaller primes. The product of these maxima times `N` bounds `tau(k)^4`. Rational and integer arithmetic gives `tau(k) ≤ 17819`.

For each fiber with at least fifteen members, a recurrence checks whether its value `t` can be a divisor count up to `N`. For the least integer with count `t > 1` using only primes from `p_i` onward, its first prime must be `p_i`, since replacing a larger first prime decreases the integer. If its exponent there is `r-1`, then `r | t`, and the remaining factor has count `t/r` and uses later primes. Trying all such `r ≥ 2` with `2^(r-1) ≤ N` gives the recurrence, with 1 as the minimum for count 1. The code can cap all larger results at `N+1`. The prime list suffices because the count drops by at least a factor of two at each recursive call.

Now fix a surviving fiber `D(t)`. The search visits every prime occurring in its members. For a prospective integer `k`, its branch at prime `p` is the smaller of its valuation and the largest valuation required by any still-surviving member. Every member dividing `k` survives this branch. The running product of chosen prime powers divides `k`. Thus a branch with fewer than fifteen surviving members or product exceeding `N` can be discarded. At a leaf, checking all multiples of the product up to `N` includes every sought integer on that branch. Each returned integer is checked again for the correct divisor count and at least fifteen qualifying divisors. Repeated coverage is harmless.

## Reproduce

Run the following from this directory with standard Python 3.9 or newer.

```sh
python3 verify_lcm.py
python3 verify_valuations.py
```

The LCM search prints the 874 counts, the maximum 12288, the 57 fibers, the unique hit, and the complete list of sixteen divisors. The valuation search visits 1,370,433 nodes, reaches 579 leaves and performs 3,807 multiple checks, counting repetitions.

## Lean coverage

`A381927_Witness.lean` proves from mathlib's definitions that the displayed integer has 8064 divisors and at least sixteen satisfy the qualifying equation. Its second printed theorem proves both minima conditional on the exclusion for smaller integers. The exclusion is proved by the two exhaustive calculations above. A full kernel certificate would also require formalizing the enumeration and its completeness and certifying the finite search.

The following command uses the installed Lean 4.36.0 and mathlib commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. It was run using Bash.

```bash
# From the repository root
lake env lean -j 1 oeis/contraejemplos/divisores/A381927/A381927_Witness.lean
```

Axiom output

```text
'OEIS.A381927.sixteen' depends on axioms: [propext, Classical.choice, Quot.sound]
'OEIS.A381927.plateau_of_exclusion' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Prior-art check

OEIS revision 12 lists terms only through index 6. The two linked sequences identify integers with at least one qualifying divisor and the smallest such divisor. Their published tables end at row 10,000, corresponding to `k = 62964`. [A381927 history](https://oeis.org/history?seq=A381927) · [A381927 table](https://oeis.org/A381927/b381927.txt) · [A381925](https://oeis.org/A381925) · [A381926](https://oeis.org/A381926)

A public formalization and a subsequent proof concern the existence of arbitrarily large qualifying counts. Web and GitHub searches for the sequence ID, the witness and the exact-count claim turned up no earlier report of this plateau as of December 1, 2026. This search establishes no priority guarantee. [Prior statement](https://github.com/lefttosolve2/open-math-agents/pull/58802/files) · [Prior proof of the infinitude claim](https://github.com/lefttosolve2/open-math-agents/pull/111594/files)
