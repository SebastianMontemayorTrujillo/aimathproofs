module

public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.Data.Nat.Totient

@[expose] public section

namespace A110073

def IsTerm (n : ℕ) : Prop :=
  ArithmeticFunction.sigma 1 n + n.totient.totient = 2 * n

private theorem sigma_prime {q : ℕ} (hq : q.Prime) :
    ArithmeticFunction.sigma 1 q = q + 1 := by
  simpa [Finset.sum_range_succ, add_comm] using
    (ArithmeticFunction.sigma_one_apply_prime_pow (i := 1) hq)

theorem prime_cofactor_iff {b q : ℕ} (hq : q.Prime) (hc : b.Coprime q) :
    IsTerm (b * q) ↔
      ArithmeticFunction.sigma 1 b * (q + 1) + (b.totient * (q - 1)).totient =
        2 * (b * q) := by
  unfold IsTerm
  rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hc, sigma_prime hq,
    Nat.totient_mul hc, Nat.totient_prime hq]

theorem prime_cofactor_family {b d p D : ℕ}
    (hp : p.Prime) (hq : (d * p + 1).Prime) (hb : b.Coprime (d * p + 1))
    (hd : (b.totient * d).Coprime p)
    (hD : ArithmeticFunction.sigma 1 b + D = 2 * b)
    (hE : D * d + 2 * b = 2 * ArithmeticFunction.sigma 1 b)
    (hphi : (b.totient * d).totient = D * d) :
    IsTerm (b * (d * p + 1)) := by
  rw [prime_cofactor_iff hq hb, Nat.add_sub_cancel, ← mul_assoc,
    Nat.totient_mul hd, Nat.totient_prime hp, hphi]
  have hp₁ : p - 1 + 1 = p := Nat.sub_add_cancel hp.pos
  have hL : D * d * (p - 1) + D * d = D * d * p := by
    rw [← Nat.mul_succ, Nat.succ_eq_add_one, hp₁]
  have hR := congrArg (fun x : ℕ => x * (d * p + 1)) hD
  change (ArithmeticFunction.sigma 1 b + D) * (d * p + 1) =
    (2 * b) * (d * p + 1) at hR
  rw [add_mul, Nat.mul_add D, mul_one, ← mul_assoc D, mul_assoc 2 b] at hR
  rw [Nat.mul_add, mul_one]
  omega

private theorem power_of_two_cototient {m : ℕ} (hm : 0 < m) (hem : Even m)
    (h : 2 * m.totient + 8 = m) :
    ∃ p : ℕ, p.Prime ∧ Odd p ∧ m = 8 * p := by
  obtain ⟨k, t, hot, ht⟩ := Nat.exists_eq_two_pow_mul_odd (Nat.ne_of_gt hm)
  cases k with
  | zero =>
    simp only [pow_zero, one_mul] at ht
    exact (Nat.not_even_iff_odd.mpr hot (ht ▸ hem)).elim
  | succ k =>
    have hc := hot.coprime_two_left.pow_left (k + 1)
    have hφ : m.totient = 2 ^ k * t.totient := by
      rw [ht, Nat.totient_mul hc, Nat.totient_prime_pow_succ Nat.prime_two]
      simp
    have h₁ : 2 ^ (k + 1) * t.totient + 8 = 2 ^ (k + 1) * t := by
      rw [hφ, ht] at h
      simpa [pow_succ', mul_assoc] using h
    have hsub : 2 ^ (k + 1) * (t - t.totient) = 8 := by
      rw [Nat.mul_sub_left_distrib]
      omega
    have htbig : 2 < t := by
      by_contra hsmall
      have ht' : t = 0 ∨ t = 1 ∨ t = 2 := by omega
      rcases ht' with rfl | rfl | rfl
      · simp at ht
        omega
      · simp at hsub
      · exact Nat.not_even_iff_odd.mpr hot (by decide)
    have hodd : Odd (t - t.totient) :=
      (Nat.odd_sub (Nat.totient_le t)).mpr (iff_of_true hot (Nat.totient_even htbig))
    have hdiv : t - t.totient ∣ 2 ^ 3 := by
      refine ⟨2 ^ (k + 1), ?_⟩
      simpa [mul_comm] using hsub.symm
    obtain ⟨j, _, hj⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hdiv
    cases j with
    | zero =>
      simp only [pow_zero] at hj
      have hp : t.Prime := (Nat.totient_eq_iff_prime (by omega)).mp (by omega)
      have hk : 2 ^ (k + 1) = 8 := by simpa [hj] using hsub
      exact ⟨t, hp, hot, by simpa [hk] using ht⟩
    | succ j =>
      have hEven : Even (2 ^ (j + 1) : ℕ) := even_two.pow_of_ne_zero (Nat.succ_ne_zero j)
      exact (Nat.not_even_iff_odd.mpr hodd (hj.symm ▸ hEven)).elim

theorem ten_times_prime_iff {q : ℕ} (hq : q.Prime) (hq₅ : 5 < q) :
    IsTerm (10 * q) ↔ ∃ p : ℕ, p.Prime ∧ Odd p ∧ q = 8 * p + 1 := by
  have hc : Nat.Coprime 10 q := by
    apply Nat.Coprime.symm
    apply hq.coprime_iff_not_dvd.mpr
    intro hd
    have h : q ∣ 2 ∨ q ∣ 5 := hq.dvd_mul.mp hd
    rcases h with h | h
    · have := Nat.le_of_dvd (by decide : 0 < 2) h
      omega
    · have := Nat.le_of_dvd (by decide : 0 < 5) h
      omega
  have hσ : ArithmeticFunction.sigma 1 10 = 18 := by
    have h : Nat.Coprime 2 5 := by decide
    change ArithmeticFunction.sigma 1 (2 * 5) = 18
    rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime h,
      sigma_prime Nat.prime_two, sigma_prime (by decide : Nat.Prime 5)]
    decide
  have hφ : Nat.totient 10 = 4 := by decide
  have he : Even (q - 1) := hq.even_sub_one (by omega)
  have hφ₄ : (4 * (q - 1)).totient = 4 * (q - 1).totient := by
    have he₂ : Even (2 * (q - 1)) := ⟨q - 1, by omega⟩
    rw [show 4 * (q - 1) = 2 * (2 * (q - 1)) by omega,
      Nat.totient_two_mul_of_even he₂, Nat.totient_two_mul_of_even he]
    omega
  rw [prime_cofactor_iff hq hc, hσ, hφ, hφ₄]
  constructor
  · intro h
    have h' : 2 * (q - 1).totient + 8 = q - 1 := by omega
    obtain ⟨p, hp, hop, hqp⟩ := power_of_two_cototient (by omega) he h'
    exact ⟨p, hp, hop, by omega⟩
  · rintro ⟨p, hp, hop, rfl⟩
    have h₈ : (8 * p).totient = 4 * (p - 1) := by
      have he : (8 : ℕ) = 2 ^ 3 := by decide
      rw [he, Nat.totient_mul (hop.coprime_two_left.pow_left 3),
        Nat.totient_prime hp]
      have : Nat.totient (2 ^ 3) = 4 := by decide
      rw [this]
    rw [Nat.add_sub_cancel, h₈]
    have := hp.two_le
    omega

#print axioms A110073.prime_cofactor_iff
#print axioms A110073.prime_cofactor_family
#print axioms A110073.ten_times_prime_iff

end A110073
