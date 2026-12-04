module

public import Mathlib.Algebra.Polynomial.Expand
public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.Data.Nat.Digits.Defs
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.Primality.Lucas
import Mathlib.Tactic.NormNum.Prime

/-!
# A counterexample to the eleven-term conjecture in OEIS A279821

The definition of `qualifies` follows https://oeis.org/A279821/internal.
The coefficient is A002426. The Lucas congruence also appears in Deutsch and
Sagan, Theorem 4.7, https://arxiv.org/abs/math/0407326.

Pan and Sun's Theorem 1.1, https://arxiv.org/abs/2012.05121,
gives `T(31*q) ≡ T(31) (mod q^2)` for `q = 42472009`.
The computation of `T(31)` below then shows that this witness fails the
congruence modulo `q^2`, and hence modulo the square of the witness.
-/

@[expose] public section

open Polynomial
open scoped BigOperators

namespace A279821

private noncomputable def trinomial (R : Type*) [Semiring R] : Polynomial R :=
  X ^ 2 + X + 1

/-- The coefficient of `X^n` in `(X^2 + X + 1)^n` (OEIS A002426). -/
noncomputable def centralTrinomial (n : ℕ) : ℕ :=
  ((X ^ 2 + X + 1 : Polynomial ℕ) ^ n).coeff n

/-- The Laurent polynomial whose constant coefficients are the central trinomial coefficients. -/
noncomputable def laurentTrinomial (R : Type*) [Semiring R] : LaurentPolynomial R :=
  LaurentPolynomial.T (-1) + 1 + LaurentPolynomial.T 1

private theorem toLaurent_expand_trinomial (R : Type*) [CommSemiring R] (p : ℕ) :
    (expand R p (trinomial R)).toLaurent =
      (LaurentPolynomial.T (-(p : ℤ)) + 1 + LaurentPolynomial.T p) * LaurentPolynomial.T p := by
  simp only [trinomial, map_add, map_pow, expand_X, map_one, toLaurent_X,
    LaurentPolynomial.T_pow, mul_one, add_mul, one_mul, ← LaurentPolynomial.T_add,
    neg_add_cancel, LaurentPolynomial.T_zero, Nat.cast_ofNat, two_mul]
  ac_rfl

private theorem toLaurent_trinomial (R : Type*) [CommSemiring R] :
    (trinomial R).toLaurent = laurentTrinomial R * LaurentPolynomial.T 1 := by
  simpa [laurentTrinomial] using toLaurent_expand_trinomial R 1

/-- Multiplication by `X^n` translates Laurent exponent zero to ordinary exponent `n`. -/
theorem centralTrinomial_eq_laurent (n : ℕ) :
    centralTrinomial n = (laurentTrinomial ℕ ^ n).coeff 0 := by
  have h : ((trinomial ℕ) ^ n).toLaurent =
      laurentTrinomial ℕ ^ n * LaurentPolynomial.T n := by
    rw [map_pow, toLaurent_trinomial, mul_pow, LaurentPolynomial.T_pow, mul_one]
  have hcoeff := congrArg (fun f : LaurentPolynomial ℕ => f.coeff (n : ℤ)) h
  change (trinomial ℕ ^ n).toLaurent.coeff (n : ℤ) =
    (laurentTrinomial ℕ ^ n * LaurentPolynomial.T n).coeff (n : ℤ) at hcoeff
  rw [LaurentPolynomial.coeff_toLaurent] at hcoeff
  have hmap :
      (Finsupp.mapDomain (Nat.castEmbedding : ℕ ↪ ℤ)
        (AddMonoidAlgebra.coeff (trinomial ℕ ^ n))) (n : ℤ) = (trinomial ℕ ^ n).coeff n :=
    Finsupp.mapDomain_apply_of_injective (Nat.castEmbedding : ℕ ↪ ℤ).injective _ n
  rw [hmap] at hcoeff
  simp only [LaurentPolynomial.T, AddMonoidAlgebra.coeff_mul_single_apply, add_neg_cancel,
    mul_one] at hcoeff
  exact hcoeff

private theorem cast_centralTrinomial (p n : ℕ) :
    (centralTrinomial n : ZMod p) = (trinomial (ZMod p) ^ n).coeff n := by
  change (Nat.castRingHom (ZMod p)) (((trinomial ℕ) ^ n).coeff n) = _
  rw [← Polynomial.coeff_map, Polynomial.map_pow]
  simp [trinomial]

/-- Frobenius on `X^(-1)+1+X`, expressed using the shift by `X`. -/
private theorem trinomial_frobenius (p : ℕ) [Fact p.Prime] :
    trinomial (ZMod p) ^ p = expand (ZMod p) p (trinomial (ZMod p)) := by
  let C := LaurentPolynomial.C (R := ZMod p)
  have hC : Function.Injective C := by
    intro a b hab
    simpa [C] using congrArg (fun f : LaurentPolynomial (ZMod p) => f.coeff 0) hab
  let : CharP (LaurentPolynomial (ZMod p)) p := ⟨fun n => by
    rw [← map_natCast C n, ← map_zero C, hC.eq_iff, CharP.cast_eq_zero_iff]⟩
  apply Polynomial.toLaurent_injective
  rw [map_pow, toLaurent_trinomial, mul_pow, LaurentPolynomial.T_pow, mul_one,
    toLaurent_expand_trinomial]
  unfold laurentTrinomial
  rw [add_pow_char, add_pow_char]
  simp

private theorem trinomial_natDegree_le (R : Type*) [Semiring R] :
    (trinomial R).natDegree ≤ 2 := by
  unfold trinomial
  apply natDegree_add_le_of_degree_le
  · apply natDegree_add_le_of_degree_le
    · exact natDegree_X_pow_le 2
    · exact natDegree_X_le.trans (by decide)
  · simp

/-- The first exponent in the convolution is congruent to `d` modulo `p`
and lies in `[0, 2*d]`, so only the exponent `d` contributes. -/
private theorem coeff_mul_expand_centered {R : Type*} [CommSemiring R]
    {p d a : ℕ} (hd : d < p) (f g : Polynomial R) (hf : f.natDegree ≤ 2 * d) :
    (f * expand R p g).coeff (d + p * a) = f.coeff d * g.coeff a := by
  have hp : 0 < p := (Nat.zero_le d).trans_lt hd
  rw [coeff_mul, Finset.sum_eq_single (d, p * a)]
  · exact congrArg (f.coeff d * ·) (coeff_expand_mul' hp g a)
  · rintro ⟨i, j⟩ hij hne
    have hs : i + j = d + p * a := Finset.mem_antidiagonal.mp hij
    by_cases hi : 2 * d < i
    · rw [coeff_eq_zero_of_natDegree_lt (hf.trans_lt hi), zero_mul]
    by_cases hj : p ∣ j
    · have hmod : (i + j) % p = (d + p * a) % p := congrArg (· % p) hs
      rw [Nat.add_mod i j, Nat.add_mod d (p * a)] at hmod
      have hm : i % p = d := by
        simpa [Nat.mod_eq_zero_of_dvd hj, Nat.mod_eq_of_lt hd] using hmod
      have he : d + p * (i / p) = i := by
        simpa only [hm] using Nat.mod_add_div i p
      have hdiv : i / p = 0 := by
        by_contra h
        have hle := Nat.mul_le_mul_left p (Nat.pos_of_ne_zero h)
        rw [Nat.mul_one] at hle
        omega
      have hie : i = d := by simpa [hdiv] using he.symm
      exact (hne (Prod.ext hie (by omega))).elim
    · rw [coeff_expand hp, ite_eq_right hj, mul_zero]
  · simp

/-- One base-`p` digit of the Lucas congruence for the genuine coefficients. -/
theorem centralTrinomial_digit (p a d : ℕ) [Fact p.Prime] (hd : d < p) :
    (centralTrinomial (d + p * a) : ZMod p) =
      (centralTrinomial d : ZMod p) * (centralTrinomial a : ZMod p) := by
  simp only [cast_centralTrinomial]
  rw [pow_add, pow_mul, trinomial_frobenius, ← map_pow]
  apply coeff_mul_expand_centered hd
  simpa [Nat.mul_comm] using natDegree_pow_le_of_le d (trinomial_natDegree_le (ZMod p))

private def binomialSum (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 =>
    binomialSum n k + if 2 ∣ k then Nat.fast_choose n k * Nat.fast_choose k (k / 2) else 0

private theorem binomialSum_eq (n b : ℕ) :
    binomialSum n b =
      ∑ k ∈ Finset.range b, if 2 ∣ k then n.choose k * k.choose (k / 2) else 0 := by
  induction b with
  | zero => simp [binomialSum]
  | succ k ih =>
    rw [binomialSum, ih, Finset.sum_range_succ, ← Nat.choose_eq_fast_choose]

private theorem centralTrinomial_eq_binomialSum (n : ℕ) :
    centralTrinomial n = binomialSum n (n + 1) := by
  rw [binomialSum_eq, centralTrinomial, add_right_comm, add_pow, finsetSum_coeff]
  apply Finset.sum_congr rfl
  intro k hk
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hdegree : n - (n - k) = k := by omega
  rw [← C_eq_natCast, coeff_mul_C]
  have hshift :
      (((X ^ 2 + 1 : Polynomial ℕ) ^ k) * X ^ (n - k)).coeff n =
        ((X ^ 2 + 1 : Polynomial ℕ) ^ k).coeff k := by
    rw [coeff_mul_X_pow', ite_eq_left (Nat.sub_le _ _), hdegree]
  rw [hshift]
  have hexpand :
      (X ^ 2 + 1 : Polynomial ℕ) ^ k = expand ℕ 2 ((X + 1) ^ k) := by simp
  rw [hexpand, coeff_expand (by decide), coeff_X_add_one_pow]
  split_ifs <;> simp [Nat.mul_comm]

private def digitProduct (digits : List ℕ) : ℕ :=
  (digits.map (fun d => binomialSum d (d + 1))).prod

private theorem centralTrinomial_mod_ofDigits (p : ℕ) [Fact p.Prime] (digits : List ℕ)
    (hd : ∀ d ∈ digits, d < p) :
    centralTrinomial (Nat.ofDigits p digits) ≡ digitProduct digits [MOD p] := by
  apply (ZMod.natCast_eq_natCast_iff _ _ p).mp
  induction digits with
  | nil => simp [centralTrinomial, digitProduct]
  | cons d ds ih =>
    rw [Nat.ofDigits_cons, centralTrinomial_digit p _ d (hd d List.mem_cons_self)]
    rw [centralTrinomial_eq_binomialSum d, ih (fun e he => hd e (List.mem_cons_of_mem d he))]
    simp [digitProduct]

theorem prime31 : Nat.Prime 31 := by decide

/-- Lucas primality certificate with primitive root 7. -/
theorem prime42472009 : Nat.Prime 42472009 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a := 7)
    (factorization := [(2, 3), (3, 2), (29, 1), (20341, 1)])
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl <;> norm_num
  · decide +kernel

theorem residue_mod_31 : centralTrinomial 1316632279 ≡ 1 [MOD 31] := by
  let : Fact (Nat.Prime 31) := ⟨prime31⟩
  let digits := [0, 25, 19, 20, 30, 14, 1]
  have hvalue : Nat.ofDigits 31 digits = 1316632279 := rfl
  rw [← hvalue]
  apply (centralTrinomial_mod_ofDigits 31 digits (by simp [digits])).trans
  decide +kernel

theorem residue_mod_42472009 : centralTrinomial 1316632279 ≡ 1 [MOD 42472009] := by
  let : Fact (Nat.Prime 42472009) := ⟨prime42472009⟩
  let digits := [0, 31]
  have hvalue : Nat.ofDigits 42472009 digits = 1316632279 := rfl
  rw [← hvalue]
  apply (centralTrinomial_mod_ofDigits 42472009 digits (by simp [digits])).trans
  decide +kernel

theorem centralTrinomial_31 : centralTrinomial 31 = 53876592856681 := by
  rw [centralTrinomial_eq_binomialSum]
  rfl

theorem centralTrinomial_31_not_one_mod_q_sq :
    ¬ centralTrinomial 31 ≡ 1 [MOD 42472009 ^ 2] := by
  rw [centralTrinomial_31]
  decide

theorem factorization : 31 * 42472009 = (1316632279 : ℕ) := rfl

theorem composite : ¬ Nat.Prime 1316632279 := by
  rw [← factorization]
  exact Nat.not_prime_mul (by decide) (by decide)

theorem not_prime_square (p : ℕ) (hp : Nat.Prime p) : (1316632279 : ℕ) ≠ p ^ 2 := by
  intro he
  have hd : 31 ∣ p ^ 2 := he ▸ (by decide : 31 ∣ (1316632279 : ℕ))
  have heq := (Nat.prime_dvd_prime_iff_eq prime31 hp).mp (prime31.dvd_of_dvd_pow hd)
  subst p
  exact (by decide : (1316632279 : ℕ) ≠ 31 ^ 2) he

theorem residue_mod_m : centralTrinomial 1316632279 ≡ 1 [MOD 1316632279] := by
  have h := (Nat.modEq_and_modEq_iff_modEq_mul (by decide : Nat.Coprime 31 42472009)).mp
    ⟨residue_mod_31, residue_mod_42472009⟩
  rwa [factorization] at h

/-- Membership in OEIS A279821. -/
def qualifies (m : ℕ) : Prop :=
  1 < m ∧ ¬ Nat.Prime m ∧ (∀ p : ℕ, Nat.Prime p → m ≠ p ^ 2) ∧
    centralTrinomial m ≡ 1 [MOD m]

def listed : List ℕ :=
  [12, 30, 902, 1360, 2450, 3730, 21475, 74945, 82208, 88282, 254677]

theorem counterexample : qualifies 1316632279 ∧ 1316632279 ∉ listed :=
  ⟨⟨by decide, composite, not_prime_square, residue_mod_m⟩, by decide⟩

theorem not_elevenTermCompleteness : ¬ (∀ m, qualifies m → m ∈ listed) :=
  fun h => counterexample.2 (h _ counterexample.1)

#print axioms centralTrinomial_eq_laurent
#print axioms centralTrinomial_digit
#print axioms prime42472009
#print axioms residue_mod_31
#print axioms residue_mod_42472009
#print axioms counterexample
#print axioms not_elevenTermCompleteness

end A279821
