import Mathlib.Data.Int.ModEq
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace OEIS.A270594

def pen (y : ℤ) : ℤ := y * (3*y + 1) / 2
def tri (y : ℤ) : ℤ := y * (y+1) / 2
def tailTerm (z : ℤ) : ℤ := z * (3*z+2)

/-- The two expressions as printed in part (ii), including the repeated
argument y and the unused argument x. -/
def first (_x y z : ℤ) : ℤ := (pen y)^2 + 2*pen y + tailTerm z
def second (_x y z : ℤ) : ℤ := 2*(pen y)^2 + tri y + tailTerm z

private theorem residue (t z : ℤ) :
    (t^2 + 2*t + z*(3*z+2)) % 4 ≠ 2 := by
  let a := t % 4
  let b := z % 4
  have ha : a ≡ t [ZMOD 4] := Int.mod_modEq t 4
  have hb : b ≡ z [ZMOD 4] := Int.mod_modEq z 4
  have hc : a^2 + 2*a + b*(3*b+2) ≡ t^2 + 2*t + z*(3*z+2) [ZMOD 4] :=
    ((ha.pow 2).add (ha.mul_left 2)).add (hb.mul ((hb.mul_left 3).add_right 2))
  have left : (a^2 + 2*a + b*(3*b+2)) % 4 ≠ 2 := by
    have ha' : 0 ≤ a ∧ a ≤ 3 := by dsimp [a]; omega
    have hb' : 0 ≤ b ∧ b ≤ 3 := by dsimp [b]; omega
    obtain ⟨al, au⟩ := ha'
    obtain ⟨bl, bu⟩ := hb'
    clear_value a b
    interval_cases a <;> interval_cases b <;> decide
  exact fun h => left (Eq.trans hc h)

theorem first_mod_four (x y z : ℤ) : first x y z % 4 ≠ 2 := residue (pen y) z

private theorem tri_nonneg (y : ℤ) : 0 ≤ tri y := by
  have h : 0 ≤ y*(y+1) := by
    by_cases hy : 0 ≤ y
    · exact mul_nonneg hy (by omega)
    · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
  unfold tri
  omega

private theorem tail_nonneg (z : ℤ) : 0 ≤ tailTerm z := by
  unfold tailTerm
  by_cases hz : 0 ≤ z
  · exact mul_nonneg hz (by omega)
  · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)

private theorem small_indices (x y z : ℤ) (h : second x y z ≤ 6) :
    (-1 ≤ y ∧ y ≤ 0) ∧ (-1 ≤ z ∧ z ≤ 1) := by
  unfold second at h
  have htri := tri_nonneg y
  have htail := tail_nonneg z
  have hs := sq_nonneg (pen y)
  have hp : pen y ≤ 1 := by
    by_contra! hp
    nlinarith [sq_nonneg (pen y - 2)]
  unfold pen at hp
  have hprod : y*(3*y+1) ≤ 3 := by omega
  have hZ : z*(3*z+2) ≤ 6 := by unfold tailTerm at *; linarith
  constructor <;> constructor <;> by_contra! bad
  · nlinarith [sq_nonneg (y+2)]
  · nlinarith [sq_nonneg (y-1)]
  · nlinarith [sq_nonneg (z+2)]
  · nlinarith [sq_nonneg (z-2)]

theorem second_misses_four_and_six (x y z : ℤ) :
    second x y z ≠ 4 ∧ second x y z ≠ 6 := by
  have h : ¬ (second x y z = 4 ∨ second x y z = 6) := by
    intro hn
    obtain ⟨⟨hl,hu⟩,⟨kl,ku⟩⟩ := small_indices x y z (by omega)
    interval_cases y <;> interval_cases z <;>
      norm_num [second, pen, tri, tailTerm] at hn
  exact ⟨fun e => h (Or.inl e), fun e => h (Or.inr e)⟩

def Universal (f : ℤ → ℤ → ℤ → ℤ) : Prop :=
  ∀ n : ℕ, ∃ x y z : ℤ, f x y z = n

theorem two_failed_universalities : ¬Universal first ∧ ¬Universal second := by
  constructor
  · intro h
    obtain ⟨x,y,z,he⟩ := h 6
    apply first_mod_four x y z
    rw [he]
    decide
  · intro h
    obtain ⟨x,y,z,he⟩ := h 6
    exact (second_misses_four_and_six x y z).2 he

#print axioms first_mod_four
#print axioms second_misses_four_and_six
#print axioms two_failed_universalities
end OEIS.A270594
