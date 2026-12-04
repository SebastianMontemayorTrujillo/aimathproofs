import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Simproc.Factors

/-!
# A common term of OEIS A387160 and A228058

A387160 (offset 1, revision 16) conjectures that its set of terms is disjoint
from A228058 (offset 1). The definitions below use mathlib's usual primes,
divisor sum and prime factorizations. The two indices need not coincide.

* https://oeis.org/A387160
* https://oeis.org/A351554
* https://oeis.org/A003961
* https://oeis.org/A228058
* https://oeis.org/A386430
-/

namespace OEIS.A387160

open ArithmeticFunction

abbrev sigma (n : ℕ) : ℕ := ArithmeticFunction.sigma 1 n

/-- The first prime strictly after p. -/
def nextPrime (p : ℕ) : ℕ := Nat.find (Nat.exists_infinite_primes (p + 1))

/-- Shift each prime factor of n to the next prime, retaining multiplicities. -/
def A003961 (n : ℕ) : ℕ := (n.primeFactorsList.map nextPrime).prod

/-- At every odd prime dividing the divisor sum, either its valuation agrees
with the valuation of n or the prime divides A003961(n). -/
def InA351554 (n : ℕ) : Prop :=
  0 < n ∧ ∀ p : ℕ, p.Prime → Odd p → p ∣ sigma n →
    p ∣ A003961 n ∨ n.factorization p = (sigma n).factorization p

def InA387160 (n : ℕ) : Prop :=
  InA351554 n ∧ ∃ p m : ℕ, p.Prime ∧ 0 < m ∧ n = p * m ^ 2

def InA228058 (n : ℕ) : Prop :=
  Odd n ∧ ∃ p k r : ℕ, p.Prime ∧ p % 4 = 1 ∧ 1 < r ∧ Nat.Coprime p r ∧
    n = p ^ (1 + 4 * k) * r ^ 2

abbrev witness : ℕ := 15037792411941

private theorem factors_witness : witness.primeFactorsList =
    [3, 3, 13, 13, 29, 29, 61, 439, 439] := by
  simp [witness]

private theorem factors_sum : (24815540086038 : ℕ).primeFactorsList =
    [2, 3, 3, 13, 13, 31, 31, 31, 61, 67, 67] := by
  simp

private theorem primeSquareSum {p : ℕ} (hp : p.Prime) :
    sigma (p ^ 2) = 1 + p + p ^ 2 := by
  simpa [Finset.sum_range_succ] using (sigma_one_apply_prime_pow (i := 2) hp)

private theorem primeSum {p : ℕ} (hp : p.Prime) : sigma p = 1 + p := by
  simpa [Finset.sum_range_succ] using (sigma_one_apply_prime_pow (i := 1) hp)

private theorem sigma_mul {m n : ℕ} (h : m.gcd n = 1) :
    sigma (m * n) = sigma m * sigma n :=
  (isMultiplicative_sigma (k := 1)).map_mul_of_coprime h

theorem sigma_witness : sigma witness = 24815540086038 := by
  rw [show witness = 3^2 * 13^2 * 29^2 * 61 * 439^2 by decide]
  rw [sigma_mul (m := 3^2 * 13^2 * 29^2 * 61)
      (n := 439^2) (by decide),
    sigma_mul (m := 3^2 * 13^2 * 29^2)
      (n := 61) (by decide),
    sigma_mul (m := 3^2 * 13^2)
      (n := 29^2) (by decide),
    sigma_mul (m := 3^2)
      (n := 13^2) (by decide)]
  calc
    _ = (1+3+3^2) * (1+13+13^2) * (1+29+29^2) * (1+61) * (1+439+439^2) := by
      rw [primeSquareSum (by norm_num : Nat.Prime 3),
        primeSquareSum (by norm_num : Nat.Prime 13),
        primeSquareSum (by norm_num : Nat.Prime 29),
        primeSum (by norm_num : Nat.Prime 61),
        primeSquareSum (by norm_num : Nat.Prime 439)]
    _ = _ := by decide

private theorem next_eq {p q : ℕ} (h₁ : p + 1 ≤ q) (h₂ : q.Prime)
    (h₃ : ∀ t : ℕ, p + 1 ≤ t → t < q → ¬t.Prime) : nextPrime p = q := by
  unfold nextPrime
  apply (Nat.find_eq_iff _).mpr
  exact ⟨⟨h₁, h₂⟩, fun t ht h => h₃ t h.1 ht h.2⟩

private theorem shifted_witness : A003961 witness = 91294264522675 := by
  have n3 : nextPrime 3 = 5 := by
    apply next_eq (by decide) (by norm_num)
    intro t hl hu
    interval_cases t; norm_num
  have n13 : nextPrime 13 = 17 := by
    apply next_eq (by decide) (by norm_num)
    intro t hl hu
    interval_cases t <;> norm_num
  have n29 : nextPrime 29 = 31 := by
    apply next_eq (by decide) (by norm_num)
    intro t hl hu
    interval_cases t; norm_num
  have n61 : nextPrime 61 = 67 := by
    apply next_eq (by decide) (by norm_num)
    intro t hl hu
    interval_cases t <;> norm_num
  have n439 : nextPrime 439 = 443 := by
    apply next_eq (by decide) (by norm_num)
    intro t hl hu
    interval_cases t <;> norm_num
  simp [A003961, factors_witness, n3, n13, n29, n61, n439]

theorem inA351554 : InA351554 witness := by
  refine ⟨by decide, ?_⟩
  intro p hp hodd hd
  rw [sigma_witness] at hd ⊢
  have hm := (Nat.mem_primeFactorsList_iff_dvd (by decide : 24815540086038 ≠ 0) hp).2 hd
  rw [factors_sum] at hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rw [shifted_witness, ← Nat.primeFactorsList_count_eq, ← Nat.primeFactorsList_count_eq,
    factors_witness, factors_sum]
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · obtain ⟨k, hk⟩ := hodd
    omega
  all_goals decide

theorem common_term : InA387160 witness ∧ InA228058 witness :=
  ⟨⟨inA351554, 61, 496509, by norm_num, by decide, by decide⟩,
   ⟨by decide, 61, 0, 496509, by norm_num, by decide, by decide, by decide, by decide⟩⟩

theorem disjointness_refuted : ¬ (∀ n, InA387160 n → ¬ InA228058 n) :=
  fun h => h witness common_term.1 common_term.2

/-- The related A386430 formula and PARI code test odd primes via A351555.
The displayed name omits the word “odd” before “prime factors”. -/
theorem A386430_formula_counterexample :
    Odd witness ∧ InA351554 witness ∧ witness ≠ 1 ∧
    sigma witness ≠ 2 * witness ∧ sigma witness % 4 = 2 := by
  rw [sigma_witness]
  exact ⟨by decide, inA351554, by decide, by decide, by decide⟩

#print axioms disjointness_refuted
#print axioms A386430_formula_counterexample

end OEIS.A387160
