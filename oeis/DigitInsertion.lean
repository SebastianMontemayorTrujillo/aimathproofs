import Std

/-!
# Two decimal digit-insertion conjectures of Amarnath Murthy

A110735 inserts a digit at each end and between consecutive original digits.
A110734 inserts digits only between consecutive original digits. Each sequence
returns the least multiple obtained this way, or zero when there is none.

The first zero of A110735 occurs at 101. Both sequences vanish at every
100^k + 1 for k ≥ 1. This refutes the nonvanishing conjecture in A110735
and the eventual nonvanishing conjecture in A110734.

For 101 the candidate a1b0c1d reduces modulo 101 to 20 - a + b - c + d.
For the family with k ≥ 2, put T = 100^k and write the candidate in three
blocks A + T*B + T²*C. Modulo T+1 this reduces to R = A-B+C.
The digit bounds give |R| < T+1. Its residue modulo 100 is between 11
and 38, so R cannot be zero. In detail, A = 10 + L and B = H, where
L and H have only digits 0 through 9 in base 100. Thus 11*L < T and
11*H < T. The top block C has form 100*f + 10 + e, with f,e decimal
digits. If l,h are the low base-100 digits of L,H, respectively,
then R is congruent to 20 + l - h + e modulo 100.
Allowing a leading zero lets the same proof
cover interior insertions by placing a zero at each end.

Original conjectures, August 2005:
* https://oeis.org/A110735
* https://oeis.org/A110734

Checked with Lean 4.36.0 and its bundled standard library.
-/

namespace Murthy

abbrev Digit := Fin 10

/-- Value of a list of decimal digits, least significant digit first. -/
def decimal : List Digit → Nat
  | [] => 0
  | a :: ds => a.val + 10 * decimal ds

/-- Insert a digit at each end and in every gap. The flag also allows a
padded leading zero, which will connect the two insertion rules. -/
inductive InsertedAux (allowLeadingZero : Bool) : List Digit → Nat → Prop where
  | nil (b : Digit) (hb : allowLeadingZero = true ∨ 0 < b.val) : InsertedAux allowLeadingZero [] b.val
  | cons (a b : Digit) {ds : List Digit} {t : Nat} (h : InsertedAux allowLeadingZero ds t) :
      InsertedAux allowLeadingZero (a :: ds) (b.val + 10 * a.val + 100 * t)

/-- The OEIS convention requires the new leading digit to be nonzero. -/
abbrev Inserted := InsertedAux false

/-- Each positive integer, represented by decimal digits with nonzero leading
digit, has a multiple of the prescribed form. Equivalently, A110735 never vanishes. -/
def Conjecture : Prop :=
  ∀ (ds : List Digit) (top : Digit), 0 < top.val →
    ∃ m, Inserted (ds ++ [top]) m ∧ decimal (ds ++ [top]) ∣ m

/-- No seven-digit number of the form a1b0c1d is divisible by 101. -/
theorem no_multiple_101 {z : Bool} (m : Nat) (hm : InsertedAux z [1, 0, 1] m) : ¬ 101 ∣ m := by
  cases hm with | cons _ d inner =>
    cases inner with | cons _ c inner =>
      cases inner with | cons _ b inner =>
        cases inner with | nil a ha =>
          change ¬ 101 ∣ d.val + 10 + 100 * (c.val + 0 + 100 * (b.val + 10 + 100 * a.val))
          intro hd
          obtain ⟨q, hq⟩ := hd
          have hd' := d.isLt
          have hc' := c.isLt
          have hb' := b.isLt
          have ha' := a.isLt
          have hsmall : 101 * (9901 * a.val + 99 * b.val + c.val + 990) < 101 * q := by omega
          have hlarge : 101 * q < 101 * (9901 * a.val + 99 * b.val + c.val + 991) := by omega
          have hlow := Nat.lt_of_mul_lt_mul_left hsmall
          have hhigh := Nat.lt_of_mul_lt_mul_left hlarge
          omega

theorem a110735_conjecture_false : ¬ Conjecture := by
  intro H
  obtain ⟨m, hm, hdiv⟩ := H [1, 0] 1 (by decide)
  exact no_multiple_101 m hm hdiv

/-- Handle a single nonzero input digit. -/
private theorem oneDigit (a : Digit) (ha : 0 < a.val) :
    ∃ m, Inserted [a] m ∧ decimal [a] ∣ m := by
  have allDigits : ∀ d : Digit, d.val = 0 ∨ ∃ b c : Digit, 0 < b.val ∧
      d.val ∣ (c.val + 10 * d.val + 100 * b.val) := by decide
  rcases allDigits a with hz | ⟨b, c, hb, hd⟩
  · omega
  · exact ⟨_, .cons a c (.nil b (Or.inr hb)), by simpa [decimal] using hd⟩

/-- For input 10*b+a, an entry xyz selects the candidate xbyaz. -/
private def twoDigitWitness (a b : Digit) : Nat :=
  let table : Array Nat := #[
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    100, 101, 108, 107, 106, 105, 118, 121, 108, 106,
    100, 102, 112, 126, 108, 100, 104, 117, 110, 103,
    120, 113, 104, 105, 190, 105, 108, 112, 116, 129,
    100, 154, 108, 123, 134, 135, 118, 146, 168, 178,
    100, 180, 108, 165, 144, 145, 104, 126, 100, 139,
    120, 174, 110, 162, 148, 105, 138, 509, 114, 141,
    150, 111, 144, 179, 122, 120, 180, 111, 102, 166,
    100, 171, 112, 217, 114, 195, 100, 120, 140, 160,
    180, 109, 128, 147, 166, 185, 198, 279, 298, 189]
  table[10*b.val + a.val]?.getD 0

private def witnessDigit (n place : Nat) : Digit := Fin.ofNat 10 (n / place)

private theorem twoDigits (a b : Digit) (hb : 0 < b.val) :
    ∃ m, Inserted [a, b] m ∧ decimal [a,b] ∣ m := by
  have cert : ∀ i j : Digit, j.val ≠ 0 →
      let code := twoDigitWitness i j
      let x := witnessDigit code 100
      let y := witnessDigit code 10
      let z := witnessDigit code 1
      0 < x.val ∧ (i.val + 10*j.val) ∣
        (z.val + 10*i.val + 100*(y.val + 10*j.val + 100*x.val)) := by decide +kernel
  let code := twoDigitWitness a b
  obtain ⟨hx, hd⟩ := cert a b (by omega)
  exact ⟨_, .cons a (witnessDigit code 1)
    (.cons b (witnessDigit code 10) (.nil (witnessDigit code 100) (Or.inr hx))),
    by simpa [decimal] using hd⟩

private theorem decimal_pos (ds : List Digit) (top : Digit) (ht : 0 < top.val) :
    0 < decimal (ds ++ [top]) := by
  induction ds with
  | nil => simpa [decimal] using ht
  | cons a ds ih =>
      simp only [List.cons_append, decimal]
      omega

theorem has_multiple_below_101 (ds : List Digit) (top : Digit) (ht : 0 < top.val)
    (hn : decimal (ds ++ [top]) < 101) :
    ∃ m, Inserted (ds ++ [top]) m ∧ decimal (ds ++ [top]) ∣ m := by
  cases ds with
  | nil => exact oneDigit top ht
  | cons a ds =>
    cases ds with
    | nil => exact twoDigits a top ht
    | cons b ds =>
      have hp := decimal_pos ds top ht
      simp only [List.cons_append, decimal] at hn
      have ha : a = 0 := Fin.ext (by change a.val = 0; omega)
      have hb : b = 0 := Fin.ext (by change b.val = 0; omega)
      subst a; subst b
      cases ds with
      | nil =>
        simp [decimal] at hn
        have ht1 : top = 1 := Fin.ext (by change top.val = 1; omega)
        subst top
        exact ⟨_, .cons 0 0 (.cons 0 0 (.cons 1 0 (.nil 1 (Or.inr (by decide))))), by decide⟩
      | cons c ds =>
        have hpos := decimal_pos ds top ht
        simp only [List.cons_append, decimal] at hn
        omega

/-- Decimal digits of 100^(s + 2) + 1, least significant first. -/
def familyDigits (s : Nat) : List Digit :=
  1 :: (List.replicate (s+1) 0 ++ (0 :: (List.replicate (s+1) 0 ++ [1])))

private theorem decimal_zeros (s : Nat) (ds : List Digit) :
    decimal (List.replicate s 0 ++ ds) = 10^s * decimal ds := by
  induction s with
  | zero => simp
  | succ s ih =>
    simp only [List.replicate_succ, List.cons_append, decimal, Fin.val_zero,
      Nat.zero_add, ih, Nat.pow_succ]
    ac_rfl

theorem family_value (s : Nat) : decimal (familyDigits s) = 100^(s+2) + 1 := by
  have hp : 10^s * 10^s = 100^s := by rw [← Nat.mul_pow]
  simp only [familyDigits, decimal, decimal_zeros, Fin.val_zero, Fin.val_one, Nat.zero_add,
    Nat.mul_zero, Nat.add_zero, Nat.mul_one]
  simp only [Nat.pow_succ]
  grind

theorem family_unbounded (s : Nat) : s < decimal (familyDigits s) := by
  rw [family_value]
  have bound : s < 100^(s+2) := by
    induction s with
    | zero => decide
    | succ s ih =>
      rw [Nat.pow_succ]
      omega
  omega

/-- Removing s zero digits of the input exposes a base-100 block of inserted
digits. Its numeric value u satisfies 11*u < 100^s. -/
private theorem splitZeros {z : Bool} (s : Nat) (ds : List Digit) {m : Nat}
    (h : InsertedAux z (List.replicate s 0 ++ ds) m) :
    ∃ u q, InsertedAux z ds q ∧ m = u + 100^s*q ∧ 11*u < 100^s := by
  induction s generalizing m with
  | zero => exact ⟨0, m, by simpa using h, by simp, by decide⟩
  | succ s ih =>
    simp only [List.replicate_succ, List.cons_append] at h
    cases h with
    | cons _ b tail =>
      obtain ⟨u, q, hq, heq, hlim⟩ := ih tail
      refine ⟨b.val + 100*u, q, hq, ?_, ?_⟩
      · rw [heq, Nat.pow_succ]
        simp only [Fin.val_zero, Nat.mul_zero, Nat.add_zero]
        grind
      · rw [Nat.pow_succ]
        have := b.isLt
        omega

/-- The low base-100 digit includes the original digit a in its tens place. -/
private theorem splitBlock {z : Bool} (s : Nat) (a : Digit) (ds : List Digit) {m : Nat}
    (h : InsertedAux z (a :: (List.replicate s 0 ++ ds)) m) :
    ∃ (b : Digit) (u q : Nat), InsertedAux z ds q ∧
      m = (b.val + 100*u + 10*a.val) + 100^(s+1)*q ∧
      11*(b.val + 100*u) < 100^(s+1) := by
  cases h with
  | cons _ b tail =>
    obtain ⟨u, q, hq, heq, hlim⟩ := splitZeros s ds tail
    refine ⟨b, u, q, hq, ?_, ?_⟩
    · rw [heq, Nat.pow_succ]
      grind
    · rw [Nat.pow_succ]
      have := b.isLt
      omega

/-- Substituting -1 for the radix T preserves divisibility by T+1. -/
private theorem fold_dvd {t a b c : Int} (divides : t+1 ∣ a+t*(b+t*c)) :
    t+1 ∣ a-b+c := by
  apply (Int.dvd_iff_dvd_of_dvd_sub (a := t+1) (b := a+t*(b+t*c)) (c := a-b+c) ?_).mp divides
  exact ⟨b+(t-1)*c, by grind only⟩

private theorem small_multiple_zero {t r : Int} (divides : t ∣ r)
    (lo : -t < r) (hi : r < t) : r = 0 := by
  apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs divides
  by_cases pos : 0 ≤ r
  · exact Int.natAbs_lt_natAbs_of_nonneg_of_lt pos hi
  · rw [← Int.natAbs_neg r]
    exact Int.natAbs_lt_natAbs_of_nonneg_of_lt (by omega) (by omega)

theorem folded_not_dvd {T u v l h e f : Nat} (hT : 10000 ≤ T)
    (hu : 11 * (l + 100*u) < T) (hv : 11 * (h + 100*v) < T)
    (hl : l < 10) (hh : h < 10) (he : e < 10) (hf : f < 10) :
    ¬ (T+1 ∣ ((l + 100*u + 10) + T * ((h + 100*v) + T * (e + 10 + 100*f)))) := by
  intro hd
  have cast := Int.ofNat_dvd.mpr hd
  simp only [Int.natCast_add, Int.natCast_mul, Int.cast_ofNat_Int] at cast
  have folded := fold_dvd cast
  have zero := small_multiple_zero folded (by omega) (by omega)
  omega

/-- Every interleaving fails, even if the leading inserted digit may be zero. -/
theorem no_multiple_family {z : Bool} (s m : Nat) (hm : InsertedAux z (familyDigits s) m) :
    ¬ decimal (familyDigits s) ∣ m := by
  obtain ⟨l, u, q, hq, hlow, hu⟩ := splitBlock (s+1) 1 _ hm
  obtain ⟨h, v, p, hp, hmid, hv⟩ := splitBlock (s+1) 0 _ hq
  have hT : 10000 ≤ 100^(s+2) := by
    have bound : 0 < 100^s := Nat.pow_pos (by decide)
    simp only [Nat.pow_succ]
    omega
  cases hp with
  | cons _ e tail =>
    cases tail with
    | nil f _ =>
      rw [family_value, hlow, hmid]
      simp only [Fin.val_one, Fin.val_zero, Nat.mul_one, Nat.mul_zero, Nat.add_zero]
      exact folded_not_dvd hT hu hv l.isLt h.isLt e.isLt f.isLt

/-- A110734. Insert one digit in every interior gap, leaving both ends alone. -/
inductive Interior : List Digit → Nat → Prop where
  | single (a : Digit) : Interior [a] a.val
  | cons (a b : Digit) {ds : List Digit} {t : Nat} (h : Interior ds t) :
      Interior (a :: ds) (a.val + 10 * b.val + 100 * t)

/-- An interior insertion, followed by an extra units digit, is an endpoint
insertion with an implicit leading zero. -/
theorem pad_interior {ds : List Digit} {m : Nat} (h : Interior ds m) (k : Digit) :
    InsertedAux true ds (k.val + 10 * m) := by
  induction h generalizing k with
  | single a =>
      simpa using InsertedAux.cons a k (InsertedAux.nil (allowLeadingZero := true) 0 (Or.inl rfl))
  | cons a b h ih =>
      have h' := InsertedAux.cons a k (ih b)
      simpa [Nat.mul_add, Nat.add_assoc, ← Nat.mul_assoc] using h'

/-- Murthy's conjecture that A110734 is eventually nonzero. -/
def EventuallyHasInteriorMultiple : Prop :=
  ∃ N : Nat, ∀ (ds : List Digit) (top : Digit), 0 < top.val →
    N ≤ decimal (ds ++ [top]) →
    ∃ m, Interior (ds ++ [top]) m ∧ decimal (ds ++ [top]) ∣ m

/-- Both insertion rules fail throughout the family 100^(s+2) + 1. -/
theorem no_interior_multiple_family (s m : Nat) (hm : Interior (familyDigits s) m) :
    ¬ decimal (familyDigits s) ∣ m := by
  intro hd
  have hpad : InsertedAux true (familyDigits s) (10 * m) := by simpa using pad_interior hm 0
  exact no_multiple_family s (10 * m) hpad (Nat.dvd_mul_left_of_dvd hd 10)

theorem no_interior_multiple_101 (m : Nat) (hm : Interior [1, 0, 1] m) :
    ¬ 101 ∣ m := by
  intro hd
  have hpad : InsertedAux true [1, 0, 1] (10 * m) := by simpa using pad_interior hm 0
  exact no_multiple_101 _ hpad (Nat.dvd_mul_left_of_dvd hd 10)

/-- A110734 has zeros above every proposed cutoff. -/
theorem a110734_conjecture_false : ¬ EventuallyHasInteriorMultiple := by
  rintro ⟨N, hN⟩
  let lower : List Digit := 1 :: (List.replicate (N+1) 0 ++ (0 :: List.replicate (N+1) 0))
  have hword : familyDigits N = lower ++ [1] := by simp [familyDigits, lower, List.append_assoc]
  obtain ⟨m, hm, hd⟩ := hN lower 1 (by decide) (hword ▸ Nat.le_of_lt (family_unbounded N))
  rw [← hword] at hm hd
  exact no_interior_multiple_family N m hm hd

#print axioms a110735_conjecture_false
#print axioms has_multiple_below_101
#print axioms no_multiple_family
#print axioms no_interior_multiple_family
#print axioms a110734_conjecture_false

end Murthy
