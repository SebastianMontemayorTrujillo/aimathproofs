import Init

/-!
# The composite exponent 561 in OEIS A081863

Benoit Cloitre's entry (https://oeis.org/A081863) asks whether
`(2*n+1) ∣ a(n)` characterizes odd prime exponents. The row at `n = 280`
has gcd `481213504136640 = 561 * 857778082240`.

The proof uses the definition as the ordinary largest common divisor, with
the divisor sums taken over every odd input. The common lower bound follows
from congruences on odd bases modulo ten relatively prime factors. Two
divisor sums, at inputs 3 and 5, suffice for the upper bound.
-/
namespace A081863

set_option exponentiation.threshold 1024
set_option maxRecDepth 8192

/-- Sum of the `e`-th powers of the positive divisors of `t` up to `h`. -/
def sigmaUp (e t : Nat) : Nat → Nat
  | 0 => 0
  | h + 1 => sigmaUp e t h + if h + 1 ∣ t then (h+1)^e else 0

def sigma (e t : Nat) := sigmaUp e t t

def difference (n k : Nat) :=
  sigma (2*n+1) (2*k-1) - sigma 1 (2*k-1)

def Common (n m : Nat) := ∀ k, 1 ≤ k → m ∣ difference n k

def IsTerm (n a : Nat) := Common n a ∧ ∀ m, Common n m → m ≤ a

def IsPrime (p : Nat) := 2 ≤ p ∧ ∀ d, d ∣ p → d = 1 ∨ d = p

private def residuesPass (q : Nat) : Bool :=
  (List.range q).all (fun r => (2*r+1)^561 % q == (2*r+1)%q)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem residues :
    [64, 3, 5, 11, 17, 29, 41, 71, 113, 281].all residuesPass = true := by
  decide

private theorem oddPow (q u : Nat) (hq : 0 < q)
    (pass : residuesPass q = true) :
    (2*u+1)^561 % q = (2*u+1)%q := by
  have tab := List.all_eq_true.mp pass (u%q) (List.mem_range.mpr (Nat.mod_lt u hq))
  have ht : (2*(u%q)+1)^561 % q = (2*(u%q)+1)%q := by simpa using tab
  have hr : (2*(u%q)+1)%q = (2*u+1)%q := by
    rw [Nat.add_mod, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← Nat.add_mod]
  calc
    (2*u+1)^561 % q = ((2*u+1)%q)^561 % q := Nat.pow_mod _ _ _
    _ = ((2*(u%q)+1)%q)^561 % q := by rw [hr]
    _ = (2*(u%q)+1)^561 % q := (Nat.pow_mod _ _ _).symm
    _ = (2*u+1)%q := ht.trans hr

private theorem sigmaMod (q t : Nat) (hq : 0 < q) (ht : t % 2 = 1)
    (pass : residuesPass q = true) (h : Nat) :
    sigmaUp 561 t h % q = sigmaUp 1 t h % q := by
  induction h with
  | zero => rfl
  | succ h ih =>
    simp only [sigmaUp]
    by_cases hd : h+1 ∣ t
    · obtain ⟨s, hs⟩ := hd
      have hd' : h+1 ∣ t := ⟨s, hs⟩
      have odd : (h+1)%2 = 1 := by
        by_cases he : (h+1)%2 = 0
        · rw [hs, Nat.mul_mod, he] at ht
          simp at ht
        · omega
      have form : h+1 = 2*((h+1)/2)+1 := by omega
      have hp : (h+1)^561%q = (h+1)%q := by
        calc
          _ = (2*((h+1)/2)+1)^561 % q := congrArg (fun x : Nat => x^561%q) form
          _ = _ := (oddPow q _ hq pass).trans (congrArg (fun x : Nat => x%q) form.symm)
      simp only [ite_eq_left hd', Nat.pow_one]
      rw [Nat.add_mod, ih, hp, ← Nat.add_mod]
    · simp [hd, ih]

private theorem dividesDifference (q : Nat) (hq : 0 < q)
    (pass : residuesPass q = true) : Common 280 q := by
  intro k hk
  have ht : (2*k-1)%2 = 1 := by omega
  have hm := sigmaMod q (2*k-1) hq ht pass (2*k-1)
  change q ∣ sigmaUp 561 (2*k-1) (2*k-1) - sigmaUp 1 (2*k-1) (2*k-1)
  generalize sigmaUp 561 (2*k-1) (2*k-1) = a at *
  generalize sigmaUp 1 (2*k-1) (2*k-1) = b at *
  rw [← Nat.mod_add_div a q, ← Nat.mod_add_div b q, hm, Nat.add_sub_add_left]
  rw [← Nat.mul_sub]
  exact Nat.dvd_mul_right _ _

def value : Nat := 481213504136640

theorem term_280 : IsTerm 280 value := by
  constructor
  · intro k hk
    have part {q : Nat} (hq : 0 < q)
        (hmem : q ∈ [64, 3, 5, 11, 17, 29, 41, 71, 113, 281]) :
        q ∣ difference 280 k :=
      dividesDifference q hq (List.all_eq_true.mp residues q hmem) k hk
    -- The lcm of the ten checked moduli is `value`.
    change Nat.lcm 64 (Nat.lcm 3 (Nat.lcm 5 (Nat.lcm 11 (Nat.lcm 17
      (Nat.lcm 29 (Nat.lcm 41 (Nat.lcm 71 (Nat.lcm 113 281)))))))) ∣ _
    repeat' apply Nat.lcm_dvd
    all_goals exact part (by decide) (by decide)
  · intro m hm
    have bound := Nat.dvd_gcd (hm 2 (by decide)) (hm 3 (by decide))
    have h : Nat.gcd (difference 280 2) (difference 280 3) = value := by decide
    rw [h] at bound
    exact Nat.le_of_dvd (by decide : 0 < value) bound

theorem counterexample :
    ∃ n a, 1 ≤ n ∧ IsTerm n a ∧ (2*n+1) ∣ a ∧ ¬ IsPrime (2*n+1) := by
  refine ⟨280, value, by decide, term_280, by decide, ?_⟩
  intro h
  have := h.2 3 (by decide)
  omega

#print axioms counterexample
end A081863
