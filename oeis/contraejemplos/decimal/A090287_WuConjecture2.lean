import Init

/-!
A counterexample to Conjecture 2, page 5, of Chai Wah Wu,
"On a conjecture regarding primality of numbers constructed from prepending
and appending identical digits", arXiv:1503.08883v2.
The OEIS entry A090287 starts at n = 0. Its zero convention is equivalent
to the predicate `ZeroAt` below.
-/
namespace A090287

def width (n : Nat) : Nat := (Nat.toDigits 10 n).length

/-- The number consisting of m copies of the digit 1. -/
def rep : Nat → Nat
  | 0 => 0
  | m + 1 => rep m * 10 + 1

/-- In order, the left repdigit, the middle number, and the right repdigit. -/
def sandwich (n d m : Nat) : Nat :=
  d * rep m * (10 ^ width n * 10 ^ m) + n * 10 ^ m + d * rep m

/-- Divisor characterization of primality for natural numbers. -/
def IsPrime (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

def ZeroAt (n : Nat) : Prop :=
  ∀ d, 0 < d → d < 10 → ∀ m, 0 < m → ¬ IsPrime (sandwich n d m)

def WuConjecture2 : Prop :=
  ∀ n, ¬ (11 ∣ n ∧ width n % 2 = 0) → ZeroAt n → 3 ∣ n

def witness : Nat := 3638760318991
private def period : Nat := 24
private def modulus : Nat := 10 * rep period

private def StateEq (i j : Nat) : Prop :=
  rep i % modulus = rep j % modulus ∧ 10 ^ i % modulus = 10 ^ j % modulus

private theorem mul_congr {a b c d : Nat}
    (h : a % modulus = b % modulus) (g : c % modulus = d % modulus) :
    (a*c) % modulus = (b*d) % modulus := by
  rw [Nat.mul_mod a c, Nat.mul_mod b d, h, g]

private theorem add_congr {a b c d : Nat}
    (h : a % modulus = b % modulus) (g : c % modulus = d % modulus) :
    (a+c) % modulus = (b+d) % modulus := by
  rw [Nat.add_mod a c, Nat.add_mod b d, h, g]

private theorem periodic (t : Nat) : StateEq (t + 1 + period) (t + 1) := by
  induction t with
  | zero =>
    constructor <;> decide
  | succ t ih =>
    rw [show t + 1 + 1 + period = (t + 1 + period) + 1 by omega]
    obtain ⟨hu, hx⟩ := ih
    constructor
    · exact add_congr (mul_congr hu (rfl (a := 10 % modulus))) (rfl (a := 1 % modulus))
    · simpa only [Nat.pow_succ] using mul_congr hx (rfl (a := 10 % modulus))

private theorem reduce_periods (q r : Nat) :
    StateEq (r + 1 + period * q) (r + 1) := by
  induction q with
  | zero => exact ⟨by simp, by simp⟩
  | succ q ih =>
    have h := periodic (r + period * q)
    rw [show r + period * q + 1 = r + 1 + period * q by omega] at h
    rw [Nat.mul_succ, ← Nat.add_assoc]
    exact ⟨h.1.trans ih.1, h.2.trans ih.2⟩

private theorem sandwich_congr {i j : Nat} (h : StateEq i j) (n d : Nat) :
    sandwich n d i % modulus = sandwich n d j % modulus := by
  obtain ⟨hu, hx⟩ := h
  have hrep := mul_congr (rfl (a := d % modulus)) hu
  have hscale := mul_congr (rfl (a := 10 ^ width n % modulus)) hx
  exact add_congr (add_congr (mul_congr hrep hscale) (mul_congr (rfl (a := n % modulus)) hx)) hrep

/-- Compute a common proper factor using the representative of each positive
length modulo the period. The gcd is bounded by the center itself. -/
private def factor (d r : Nat) := Nat.gcd (sandwich witness d (r + 1)) modulus

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private theorem finite_cover :
    ∀ d : Fin 9, ∀ r : Fin period,
      1 < factor (d.val + 1) r.val ∧ factor (d.val + 1) r.val < witness := by
  decide

theorem witness_zero : ZeroAt witness := by
  intro d hd hD m hm
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  let r := k % period
  have hr : r < period := Nat.mod_lt _ (by decide)
  have hd' : d - 1 + 1 = d := by omega
  have hb := finite_cover ⟨d - 1, by omega⟩ ⟨r, hr⟩
  change 1 < factor (d - 1 + 1) r ∧ factor (d - 1 + 1) r < witness at hb
  rw [hd'] at hb
  have h := reduce_periods (k / period) r
  have hk := Nat.mod_add_div k period
  change r + period * (k / period) = k at hk
  rw [show r + 1 + period * (k / period) = k + 1 by omega] at h
  have hg : factor d r ∣ sandwich witness d (k + 1) :=
    by
      have hf : factor d r ∣ modulus := Nat.gcd_dvd_right _ _
      have hrm : factor d r ∣ sandwich witness d (r+1) := Nat.gcd_dvd_left _ _
      apply Nat.dvd_of_mod_eq_zero
      rw [← Nat.mod_mod_of_dvd _ hf, sandwich_congr h, Nat.mod_mod_of_dvd _ hf]
      exact Nat.mod_eq_zero_of_dvd hrm
  have hpow : 0 < (10 : Nat) ^ (k + 1) := Nat.pow_pos (by decide)
  have hle : witness ≤ witness * 10 ^ (k + 1) := Nat.le_mul_of_pos_right _ hpow
  have hlt : factor d r < sandwich witness d (k + 1) := by
    unfold sandwich
    omega
  intro hp
  rcases hp.2 (factor d r) hg with hunit | hwhole
  · exact (Nat.ne_of_gt hb.1) hunit
  · exact (Nat.ne_of_lt hlt) hwhole

theorem refutes_wu_conjecture2 : ¬ WuConjecture2 := by
  intro claim
  have width_eq : width witness = 13 := by decide
  have h := claim witness (by rw [width_eq]; decide) witness_zero
  exact (by decide : ¬ 3 ∣ witness) h

#print axioms A090287.witness_zero
#print axioms A090287.refutes_wu_conjecture2
end A090287
