import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith

namespace OEIS.A073642

/-- Sum of the zero-based positions of the ones in the binary expansion. -/
def a (n : ℕ) : ℕ :=
  ((List.range (n.log2 + 1)).filter (fun i => n.testBit i)).sum

theorem eleven_value : a 11 = 4 := by decide

theorem eleven_violates : ¬ ((a 11 : ℝ) < 11 / (2 * Real.log 11)) := by
  have hExp : Real.exp 2 < 11 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
    nlinarith [Real.exp_one_lt_three, Real.exp_pos 1,
      mul_self_lt_mul_self (Real.exp_pos 1).le Real.exp_one_lt_three]
  have hLog : 2 < Real.log 11 := (Real.lt_log_iff_exp_lt (by norm_num)).2 hExp
  rw [eleven_value]
  push_cast
  intro h
  have hmul := (lt_div_iff₀ (by linarith : 0 < 2 * Real.log 11)).mp h
  linarith

theorem not_formula_bound :
    ¬ (∀ n : ℕ, 10 < n → (a n : ℝ) < (n : ℝ) / (2 * Real.log n)) := by
  intro h
  exact eleven_violates (h 11 (by decide))

#print axioms not_formula_bound
end OEIS.A073642
