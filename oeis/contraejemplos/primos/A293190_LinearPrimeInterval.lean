import Init

/-!
# The linear prime assertion in OEIS A293190(ii)

In revision 5 (October 2, 2017), Zhi-Wei Sun added part (ii) to A293190.
It asks for a prime value of `2*z + 3` (or `20*z^2 + 3`) between any
two distinct positive perfect powers, with both endpoints included.
The theorem below concerns the linear polynomial alone.

The known close pair `8158^3 < 736844^2` bounds 25 integers including both
endpoints. The list below supplies a proper divisor at each offset, in order.
The endpoints are `542939080312` and `542939080336`. For an independent
check, run the following with Python 3. It computes a divisor from scratch.

```
from math import isqrt
for z in range(8158**3, 736844**2 + 1):
    n = 2*z + 3
    print(next(d for d in range(2, isqrt(n) + 1) if n % d == 0))
```

The quadratic alternative produces the prime `5895656898622525283559383`
at `z = 8158^3 + 1`. The following Python 3 checks give a Lucas certificate.
For each prime divisor r of p, they force the order of 5 modulo r to equal
p - 1. Thus r is at least p, proving p prime.

```
from math import gcd, isqrt, prod
p = 20 * (8158**3 + 1)**2 + 3
qs = (2, 76423, 2322112459, 16610965463)
assert prod(qs) == p - 1
assert all(all(q % d for d in range(2, isqrt(q) + 1)) for q in qs)
assert pow(5, p - 1, p) == 1
assert all(gcd(pow(5, (p - 1) // q, p) - 1, p) == 1 for q in qs)
```

This interval therefore satisfies the disjunctive reading of part (ii).
The sequence has offset 1. Its linked table, for indices 1 through 5000,
counts prime values of a third polynomial, `2*z^2 - 1`, in part (i).

Ove Hemer tabulated the pair (8158, 736844) for the difference 24 in 1954
(p. 74). Rivera's Prime Curios entry identifies the unique ordinary prime
between the same powers. The OEIS revisions and sources examined did not
identify an earlier use of the pair against the linear assertion.

Check with Lean 4.36.0 using `lean -j 1 A293190_LinearPrimeInterval.lean`.

* https://oeis.org/A293190
* https://oeis.org/history/view?seq=A293190&v=5
* https://oeis.org/A293190/b293190.txt
* https://doi.org/10.1007/BF02589282
* https://people.math.harvard.edu/~elkies/hall.html
* https://t5k.org/curios/page.php/542939080319.html
-/

namespace A293190

/-- Divisor characterization of primality in the natural numbers. -/
def IsPrime (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

def LinearPrimeInterval : Prop :=
  ∀ x m y n : Nat, 2 ≤ m → 2 ≤ n → 0 < x ^ m → x ^ m < y ^ n →
    ∃ z : Nat, x ^ m ≤ z ∧ z ≤ y ^ n ∧ IsPrime (2 * z + 3)

private def divisorAt (j : Fin 25) : Nat :=
  [13, 991, 3, 7, 5, 3, 449941, 19, 3, 5, 7, 3, 1889, 11, 3, 17, 823,
   3, 63313, 5, 3, 241, 71, 3, 5].getD j.val 0

private theorem certifiedDivisors : ∀ j : Fin 25,
    let t := 2 * (542939080312 + j.val) + 3
    1 < divisorAt j ∧ divisorAt j < t ∧ t % divisorAt j = 0 := by decide

theorem interval_composite (z : Nat) (lo : 8158 ^ 3 ≤ z) (hi : z ≤ 736844 ^ 2) :
    ¬ IsPrime (2 * z + 3) := by
  change 542939080312 ≤ z at lo
  change z ≤ 542939080336 at hi
  let j : Fin 25 := ⟨z - 542939080312, by omega⟩
  have hz : 542939080312 + j.val = z := by dsimp [j]; omega
  obtain ⟨hlarge, hsmall, hmod⟩ := certifiedDivisors j
  rw [hz] at hsmall hmod
  intro hp
  have heq := hp.2 (divisorAt j) (Nat.dvd_of_mod_eq_zero hmod)
  omega

theorem linearPrimeInterval_false : ¬ LinearPrimeInterval := by
  intro h
  obtain ⟨z, lo, hi, hp⟩ := h 8158 3 736844 2 (by decide) (by decide) (by decide) (by decide)
  exact interval_composite z lo hi hp

#print axioms A293190.linearPrimeInterval_false

end A293190
