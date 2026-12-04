import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Tactic.Simproc.Factors

namespace OEIS.A381927

abbrev witness : ℕ := 19804679294400

def qualifying (k : ℕ) : Finset ℕ :=
  k.divisors.filter (fun d => ArithmeticFunction.sigma 1 d = k.divisors.card)

def examples : List ℕ :=
  [2730,2820,2976,3036,3220,3666,4030,4186,4305,4324,4485,5005,5781,6355,6601,6721]

theorem tau_witness : witness.divisors.card = 8064 := by
  rw [Nat.card_divisors (by decide), Nat.primeFactors]
  simp only [← Nat.primeFactorsList_count_eq, witness, Nat.primeFactorsList_ofNat]
  decide

private theorem sigma_table : ∀ d ∈ examples, ArithmeticFunction.sigma 1 d = 8064 := by
  intro d hd
  simp only [examples, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    rw [ArithmeticFunction.sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul
      (by decide), Nat.primeFactors]
    simp only [← Nat.primeFactorsList_count_eq, Nat.primeFactorsList_ofNat]
    decide

theorem sixteen : 16 ≤ (qualifying witness).card := by
  have divides : ∀ d ∈ examples, d ∣ witness := by decide
  have sub : examples.toFinset ⊆ qualifying witness := by
    intro d hd
    have h := List.mem_toFinset.mp hd
    exact Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨divides d h, by decide⟩,
      (sigma_table d h).trans tau_witness.symm⟩
  exact (show examples.toFinset.card = 16 by decide) ▸ Finset.card_le_card sub

/-- The least positive integer satisfying the threshold, where it exists. -/
def IsTerm (i k : ℕ) : Prop :=
  0 < k ∧ i ≤ (qualifying k).card ∧
  ∀ j : ℕ, 0 < j → i ≤ (qualifying j).card → k ≤ j

/-- The Python verifiers establish the hypothesis by exhaustive search. -/
theorem plateau_of_exclusion
    (excluded : ∀ j : ℕ, 0 < j → j < witness → (qualifying j).card < 15) :
    IsTerm 15 witness ∧ IsTerm 16 witness := by
  have h := sixteen
  constructor <;> refine ⟨by decide, by omega, ?_⟩ <;> intro j hj hq <;>
    by_contra! hlt <;> have := excluded j hj hlt <;> omega

#print axioms sixteen
#print axioms plateau_of_exclusion
end OEIS.A381927
