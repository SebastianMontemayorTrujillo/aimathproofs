import Init

/-!
# Counterexamples to Robert Israel's conjecture in OEIS A277223

For positive `n`, A277223(n) is the greatest `k` with decimal digit sum
`s(n*k) = k`. It is zero when there is no positive solution.

The OEIS entry links Israel's table through `n = 10000`. A052489 records
the corresponding maximal product `n*k`, and A037478 counts the positive
solutions. See https://oeis.org/A277223, https://oeis.org/A052489/list,
https://oeis.org/A037478 and https://oeis.org/A003635.

The conjecture already has a publicly available refutation. The manuscript and Lean
development at https://github.com/lightninnng/A277223 give the spectrum
`{0, 7, 9, 11}` below 12, including families for 7 and 11. Its displayed seed
products are `5*10^152 + 11` for 7 and `9*10^52 + 2` for 11. The witnesses
below use different products. The finite certificates check the adjacent
strict sign change of `s(n*k)-k` in every nonzero residue class and a strict
negative value at `k = 2*p` in the zero class. Subadditivity propagates the
signs. `multiplier_le` also gives an explicit finite digit bound for each
witness. For any solution, digit-sum congruence gives `9 | (n-1)*k`, so
the sparse-product search for either 7 or 11 can restrict to `n = 1 mod 9`.

## An infinite eleven family with no trailing zeros

For every integer `q >= 3`, put `T = 100^q`, `M = (11*T-38)/9`, and
`N = (2*100^M+9)/11`. Both quotients are integral since `100 = 1 mod 9`
and `100 = 1 mod 11`. Also `M > q+1`. The products `11*N = 2*100^M+9`
and `22*N = 4*100^M+18` have digit sums 11 and 13. In particular, the
zero class modulo 11 has no solution above 11.

Write `P = 100^M` and `R = (P-1)/99`. For `1 <= r <= 10`, let
`u = floor(2*r/11)`, `B = 18*r-99*u` and `C = 99-B`. Thus `u` is 0 or 1,
and `B` and `C` are in `09, 18, ..., 90`, with decimal digit sum 9.
The identities `N = 1+18*R` and `99*R = P-1` give
`N*r = u*P + B*R + (r-u)`. The low `M` base-100 blocks of `u*P+B*R`
each have decimal digit sum 9. Subadditivity and `r-u < 10` give
`s(N*r) <= 9*M+r`. Since `s(11*T*N)=11`, this yields
`s(N*(11*T+r)) <= 9*M+11+r < 11*T+r`.

For the negative offset, put `delta = r-u-1`, between 0 and 9. Then
`N*(11*T-r)+delta = (2*T-u-1)*P + C*R + 9*T`. The low `M` blocks
are all `C` except at position `q`, where the block is `C+9`, whose
digit sum is at least 9. The high part `T+(T-1-u)` consists of a
leading 1 and `q` blocks of 99 except for the last, which is `99-u`.
Its sum is `1+18*q-u >= 18*q`. Subadditivity now gives
`s(N*(11*T-r)) >= 9*M+18*q-9 > 11*T-r` for `q >= 3`.

For each `r = 1, ..., 10`, the multipliers `11*T-r` and `11*T+11-r`
are adjacent in their residue class. The two bounds give opposite strict
signs at those multipliers. Since `s(x+y) <= s(x)+s(y)` and `s(11*N)=11`,
the difference `s(N*k)-k` is nonincreasing in steps of 11, so it never
vanishes in any nonzero class. Thus A277223(N) is 11. These integers
increase strictly and end in 9, giving a family distinct from the prior
eleven family, whose product `11*N` ends in 2. The proof is formalized
below in `elevenFamily_maximal` and `arbitrarily_large_eleven_ending_nine`.

Check from this directory with `lean -j 1 --error=warning A277223.lean`.
-/

namespace A277223

/-- The decimal digit sum, including the convention that the digit sum of zero is zero. -/
def digitSum (n : Nat) : Nat :=
  if h : n = 0 then 0 else n % 10 + digitSum (n / 10)
termination_by n
decreasing_by exact Nat.div_lt_self (Nat.pos_of_ne_zero h) (by decide)

@[simp] theorem digitSum_zero : digitSum 0 = 0 := by simp [digitSum]

theorem digitSum_step (n : Nat) : digitSum n = n % 10 + digitSum (n / 10) := by
  by_cases h : n = 0
  · simp [h]
  · rw [digitSum, dite_eq_right h]

/-- A structurally recursive evaluator used for finite kernel checks. -/
private def digitSumFuel (n : Nat) : Nat → Nat
  | 0 => 0
  | d + 1 => n % 10 + digitSumFuel (n / 10) d

private theorem digitSumFuel_eq {n d : Nat} (h : n < 10^d) :
    digitSumFuel n d = digitSum n := by
  induction d generalizing n with
  | zero =>
    have : n = 0 := by simpa using h
    simp [digitSumFuel, this]
  | succ d ih =>
    have h' : n / 10 < 10^d := by rw [Nat.pow_succ] at h; omega
    rw [digitSumFuel, ih h', digitSum_step n]

private theorem digitSum_le {x d : Nat} (h : x < 10^d) : digitSum x ≤ 9*d := by
  induction d generalizing x with
  | zero =>
    have : x = 0 := by simpa using h
    simp [this]
  | succ d ih =>
    have h' : x / 10 < 10^d := by rw [Nat.pow_succ] at h; omega
    have := ih h'
    rw [digitSum_step x]
    omega

/-- For positive `n`, this condition holds exactly when A277223(n) equals `p`.
Including `k = 0` accounts for the no-positive-solution convention. -/
def IsMaximal (n p : Nat) : Prop :=
  digitSum (n*p) = p ∧ ∀ k, digitSum (n*k) = k → k ≤ p

/-- A starting digit bound gives an upper bound for all possible solutions. -/
theorem multiplier_le {n d k : Nat} (h : n * (9*(d+1)) < 10^d)
    (hk : digitSum (n*k) = k) : k ≤ 9*d := by
  have growth (e : Nat) (he : d ≤ e) : n * (9*(e+1)) < 10^e := by
    induction e with
    | zero =>
      have : d = 0 := by omega
      simpa [this] using h
    | succ e ih =>
      by_cases he' : d ≤ e
      · have scale : 9*(e+1+1) ≤ (9*(e+1))*10 := by omega
        have scale' := Nat.mul_le_mul_left n scale
        have step := Nat.mul_lt_mul_of_pos_right (ih he') (by decide : 0 < 10)
        rw [Nat.pow_succ]
        exact Nat.lt_of_le_of_lt (by simpa only [Nat.mul_assoc] using scale') step
      · have : d = e+1 := by omega
        simpa [this] using h
  by_cases hlarge : k ≤ 9*d
  · exact hlarge
  let e := (k-1)/9
  have he : d ≤ e := by dsimp [e]; omega
  have hke : k ≤ 9*(e+1) := by dsimp [e]; omega
  have hx := Nat.lt_of_le_of_lt (Nat.mul_le_mul_left n hke) (growth e he)
  have hb := digitSum_le hx
  omega

/-- A witness obtained by splitting the digit mass of `7*n` over three decimal positions. -/
def sevenWitness : Nat := (10^152 + 5*10^149 + 1)/7

/-- An eleven witness with `11*n = 3*10^80 + 8`. -/
def elevenWitness : Nat := (3*10^80 + 8)/11

theorem sevenWitness_product : sevenWitness*7 = 10^152 + 5*10^149 + 1 := by decide +kernel

theorem elevenWitness_product : elevenWitness*11 = 3*10^80 + 8 := by decide +kernel

private theorem digitSum_mul_ten (x : Nat) : digitSum (x*10) = digitSum x := by
  rw [digitSum_step (x*10)]
  simp

theorem digitSum_mul_ten_pow (x t : Nat) : digitSum (x*10^t) = digitSum x := by
  induction t with
  | zero => simp
  | succ t ih => rw [Nat.pow_succ, ← Nat.mul_assoc, digitSum_mul_ten, ih]

theorem maximal_mul_ten_pow {n p : Nat} (h : IsMaximal n p) (t : Nat) :
    IsMaximal (n*10^t) p := by
  have aux (k : Nat) : digitSum (n*10^t*k) = digitSum (n*k) := by
    rw [Nat.mul_right_comm, digitSum_mul_ten_pow]
  exact ⟨(aux _).trans h.1, fun k hk => h.2 k ((aux k).symm.trans hk)⟩

private theorem digitSum_add_carry (x y c : Nat) (hc : c ≤ 1) :
    digitSum (x+y+c) ≤ digitSum x + digitSum y + c := by
  by_cases h : x+y = 0
  · have hx : x = 0 := by omega
    have hy : y = 0 := by omega
    have hcd : c / 10 = 0 := by omega
    have hcm : c % 10 = c := by omega
    have hs : digitSum c = c := by rw [digitSum_step c, hcd, hcm]; simp
    simp [hx, hy, hs]
  · let s := x % 10 + y % 10 + c
    have hd : (x+y+c)/10 = x/10 + y/10 + s/10 := by dsimp [s]; omega
    have hm : (x+y+c)%10 = s%10 := by dsimp [s]; omega
    have hsmall : s/10 ≤ 1 := by dsimp [s]; omega
    have ih := digitSum_add_carry (x/10) (y/10) (s/10) hsmall
    rw [digitSum_step (x+y+c), digitSum_step x, digitSum_step y, hd, hm]
    dsimp [s] at ih ⊢
    omega
termination_by x+y
decreasing_by
  by_cases hx : x = 0
  · have hy : y ≠ 0 := by omega
    have := Nat.div_lt_self (Nat.pos_of_ne_zero hy) (by decide : 1 < 10)
    omega
  · have := Nat.div_lt_self (Nat.pos_of_ne_zero hx) (by decide : 1 < 10)
    omega

theorem digitSum_subadd (x y : Nat) : digitSum (x+y) ≤ digitSum x + digitSum y := by
  simpa using digitSum_add_carry x y 0 (by decide)

private theorem successive_multipliers {n p : Nat} (hp : digitSum (n*p) = p)
    (k t : Nat) : digitSum (n*(k+p*t)) ≤ digitSum (n*k)+p*t := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Nat.mul_succ, ← Nat.add_assoc, Nat.mul_add]
    have hs := digitSum_subadd (n*(k+p*t)) (n*p)
    rw [hp] at hs
    omega

private theorem maximal_of_crossings {n p : Nat} (hp : 0 < p)
    (good : digitSum (n*p) = p) (double : digitSum (n*(2*p)) < 2*p)
    (cross : ∀ r, 0 < r → r < p → ∃ j, r+p*j < digitSum (n*(r+p*j)) ∧
      digitSum (n*(r+p*(j+1))) < r+p*(j+1)) : IsMaximal n p := by
  refine ⟨good, ?_⟩
  intro k hk
  let r := k % p
  let t := k / p
  have hkt : k = r+p*t := (Nat.mod_add_div k p).symm
  by_cases hz : r = 0
  · by_cases hbig : k ≤ p
    · exact hbig
    have ht : 2 ≤ t := by
      by_cases h : 2 ≤ t
      · exact h
      have hmul := Nat.mul_le_mul_left p (show t ≤ 1 by omega)
      simp [hz] at hkt
      simp at hmul
      omega
    have heq : k = 2*p+p*(t-2) := by
      rw [hkt, hz, Nat.zero_add, Nat.mul_comm 2 p, ← Nat.mul_add]
      congr 1
      omega
    have hs := successive_multipliers good (2*p) (t-2)
    rw [← heq, hk] at hs
    omega
  · obtain ⟨j, hlo, hhi⟩ := cross r (Nat.pos_of_ne_zero hz) (Nat.mod_lt k hp)
    by_cases hj : t ≤ j
    · have heq : r+p*j = k+p*(j-t) := by
        rw [hkt, Nat.add_assoc, ← Nat.mul_add, Nat.add_sub_of_le hj]
      have hs := successive_multipliers good k (j-t)
      rw [← heq, hk] at hs
      omega
    · have heq : k = r+p*(j+1)+p*(t-(j+1)) := by
        rw [hkt, Nat.add_assoc, ← Nat.mul_add, Nat.add_sub_of_le (by omega : j+1 ≤ t)]
      have hs := successive_multipliers good (r+p*(j+1)) (t-(j+1))
      rw [← heq, hk] at hs
      omega

private theorem certifyCrossings {n p d : Nat} (hp : 0 < p)
    (h : n*(9*(d+1)) < 10^d) (hsmall : 2*p ≤ 9*d)
    (good : digitSumFuel (n*p) d = p) (double : digitSumFuel (n*(2*p)) d < 2*p)
    (points : List (Nat × Nat))
    (covers : (List.range' 1 (p-1)).all (fun r => points.any (fun point => point.1 == r)) = true)
    (checks : points.all (fun point =>
      let k := point.1+p*point.2
      decide (k+p ≤ 9*d ∧ k < digitSumFuel (n*k) d ∧
        digitSumFuel (n*(k+p)) d < k+p)) = true) : IsMaximal n p := by
  have digits (k : Nat) (hk : k ≤ 9*d) : digitSumFuel (n*k) d = digitSum (n*k) :=
    digitSumFuel_eq (Nat.lt_of_le_of_lt (Nat.mul_le_mul_left n (by omega)) h)
  apply maximal_of_crossings hp
  · simpa only [digits p (by omega)] using good
  · simpa only [digits (2*p) hsmall] using double
  · intro r hr hrp
    have hrmem : r ∈ List.range' 1 (p-1) := List.mem_range'_1.mpr (by omega)
    obtain ⟨⟨r', j⟩, hmem, hr'⟩ := List.any_eq_true.mp (List.all_eq_true.mp covers r hrmem)
    have hre : r' = r := beq_iff_eq.mp hr'
    subst r'
    have hc := of_decide_eq_true (List.all_eq_true.mp checks (r,j) hmem)
    change r+p*j+p ≤ 9*d ∧ r+p*j < digitSumFuel (n*(r+p*j)) d ∧
      digitSumFuel (n*(r+p*j+p)) d < r+p*j+p at hc
    rcases hc with ⟨hb, ha, hc⟩
    rw [digits _ (by omega : r+p*j ≤ 9*d)] at ha
    rw [digits _ hb] at hc
    exact ⟨j, ha, by simpa only [Nat.mul_succ, ← Nat.add_assoc] using hc⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem sevenWitness_maximal : IsMaximal sevenWitness 7 := by
  apply certifyCrossings (d := 155) (points := [(1,99), (2,99), (3,99), (4,98), (5,98), (6,98)]) <;> decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem elevenWitness_maximal : IsMaximal elevenWitness 11 := by
  apply certifyCrossings (d := 83) (points :=
    [(1,33), (2,33), (3,33), (4,32), (5,32), (6,32), (7,32), (8,32), (9,32), (10,32)]) <;> decide +kernel

theorem sevenWitness_bound {k : Nat} (h : digitSum (sevenWitness*k) = k) : k ≤ 1395 :=
  multiplier_le (d := 155) (by decide +kernel) h

theorem elevenWitness_bound {k : Nat} (h : digitSum (elevenWitness*k) = k) : k ≤ 747 :=
  multiplier_le (d := 83) (by decide +kernel) h

/-- Decimal shifts of a positive witness give arbitrarily large witnesses. -/
theorem arbitrarily_large_maximal {n p : Nat} (hn : 0 < n) (h : IsMaximal n p) :
    ∀ b, ∃ m, b < m ∧ IsMaximal m p := by
  intro b
  refine ⟨n*10^b, ?_, maximal_mul_ten_pow h b⟩
  have hpow : b < 10^b := Nat.lt_pow_self (by decide)
  have hmul := Nat.mul_le_mul_right (10^b) hn
  exact Nat.lt_of_lt_of_le hpow (by simpa using hmul)

private theorem digitSum_small {a : Nat} (ha : a < 10) : digitSum a = a := by
  rw [digitSum_step a, Nat.mod_eq_of_lt ha, Nat.div_eq_of_lt ha, digitSum_zero, Nat.add_zero]

private theorem digitSum_two_digits {a : Nat} (ha : a < 100) : digitSum a = a%10+a/10 := by
  rw [digitSum_step a, digitSum_small (by omega : a/10 < 10)]

private theorem digitSum_multiple_nine {a : Nat} (ha : 1 ≤ a) (hb : a ≤ 10) :
    digitSum (9*a) = 9 := by
  rw [digitSum_two_digits (by omega : 9*a < 100)]
  omega

private theorem digitSum_append100 (a b : Nat) (hb : b < 100) :
    digitSum (a*100+b) = digitSum a + digitSum b := by
  have hquo : (a*100+b)/10 = a*10+b/10 := by omega
  have hquo' : (a*10+b/10)/10 = a := by omega
  have hrem : (a*100+b)%10 = b%10 := by omega
  have hrem' : (a*10+b/10)%10 = b/10 := by omega
  rw [digitSum_step (a*100+b), hquo, hrem, digitSum_step (a*10+b/10), hquo', hrem',
    digitSum_two_digits hb]
  omega

private def repeat100 (b : Nat) : Nat → Nat
  | 0 => 0
  | d+1 => repeat100 b d * 100 + b

private theorem repeat100_succ (b d : Nat) :
    repeat100 b (d+1) = repeat100 b d * 100 + b := rfl

private theorem digitSum_repeat100 (a b m : Nat) (hb : b < 100) :
    digitSum (a*100^m+repeat100 b m) = digitSum a+m*digitSum b := by
  induction m with
  | zero => simp [repeat100]
  | succ m ih =>
    rw [Nat.pow_succ, ← Nat.mul_assoc, repeat100_succ, ← Nat.add_assoc, ← Nat.add_mul,
      digitSum_append100 _ _ hb, ih, Nat.succ_mul, Nat.add_assoc]

private theorem repeat100_add (b u v : Nat) :
    repeat100 b (u+v) = repeat100 b u * 100^v + repeat100 b v := by
  induction v with
  | zero => simp [repeat100]
  | succ v ih =>
    rw [← Nat.add_assoc, repeat100_succ, repeat100_succ, ih, Nat.add_mul,
      Nat.pow_succ, ← Nat.mul_assoc, Nat.add_assoc]

private theorem repeat100_eq_mul (b m : Nat) : repeat100 b m = b*repeat100 1 m := by
  induction m with
  | zero => simp [repeat100]
  | succ m ih =>
    rw [repeat100_succ, repeat100_succ, ih, Nat.mul_add, Nat.mul_assoc, Nat.mul_one]

private theorem repeat100_nines (m : Nat) : 99*repeat100 1 m+1 = 100^m := by
  induction m with
  | zero => simp [repeat100]
  | succ m ih =>
    rw [repeat100_succ, Nat.mul_add, ← Nat.mul_assoc, Nat.pow_succ, ← ih, Nat.add_mul]

private theorem digitSum_mul_hundred_pow (a q : Nat) : digitSum (a*100^q) = digitSum a := by
  simpa only [Nat.pow_mul] using digitSum_mul_ten_pow a (2*q)

private theorem digitSum_add_block (a b q m : Nat) (hqm : q < m) (hb : b+9 < 100) :
    digitSum (a*100^m+repeat100 b m+9*100^q) =
      digitSum a + (m-1)*digitSum b + digitSum (b+9) := by
  let l := m-q-1
  have hm : m = (l+1)+q := by dsimp [l]; omega
  have hsum : l+q = m-1 := by dsimp [l]; omega
  have heq : a*100^m+repeat100 b m+9*100^q =
      ((a*100^l+repeat100 b l)*100+(b+9))*100^q+repeat100 b q := by
    rw [hm, Nat.pow_add _ (l+1) q, Nat.pow_succ _ l, repeat100_add b (l+1) q, repeat100_succ]
    simp only [Nat.add_mul, Nat.mul_assoc]
    ac_rfl
  rw [heq, digitSum_repeat100 _ _ _ (by omega : b < 100), digitSum_append100 _ _ hb,
    digitSum_repeat100 _ _ _ (by omega : b < 100), ← hsum, Nat.add_mul]
  omega

private theorem digitSum_high_part (q u : Nat) (hq : 0 < q) (hu : u ≤ 1) :
    18*q ≤ digitSum (2*100^q-u-1) := by
  let j := q-1
  have hqj : j+1 = q := by dsimp [j]; omega
  have hrep : repeat100 99 j+1 = 100^j := by
    rw [repeat100_eq_mul, repeat100_nines]
  have heq : 2*100^q-u-1 = (1*100^j+repeat100 99 j)*100+(99-u) := by
    rw [← hqj, Nat.pow_succ]
    simp only [Nat.one_mul, Nat.add_mul]
    omega
  have hd : digitSum (99-u) = 18-u := by
    rw [digitSum_two_digits (by omega : 99-u < 100)]
    omega
  have hone : digitSum 1 = 1 := digitSum_small (by decide)
  have hnines : digitSum 99 = 18 := by rw [digitSum_two_digits (by decide)]
  rw [heq, digitSum_append100 _ _ (by omega), digitSum_repeat100 _ _ _ (by decide), hone, hnines, hd]
  omega

private theorem hundred_mul_le_pow {q : Nat} (hq : 0 < q) : 100*q ≤ 100^q := by
  cases q with
  | zero => omega
  | succ q =>
    have h := Nat.lt_pow_self (n := q) (a := 100) (by decide)
    rw [Nat.pow_succ, Nat.mul_comm _ 100]
    exact Nat.mul_le_mul_left 100 (by omega)

/-- The block count of the family. For `q ≥ 3` it satisfies `9*M = 11*100^q-38`. -/
def familyBlocks (q : Nat) : Nat := (11*100^q-38)/9

/-- The eleven family, whose members end in 9 for `q ≥ 3`. -/
def elevenFamily (q : Nat) : Nat := 1+18*repeat100 1 (familyBlocks q)

private theorem familyBalance {q : Nat} (hq : 3 ≤ q) :
    9*familyBlocks q+38 = 11*100^q ∧ q < familyBlocks q := by
  have hpow : 100*q ≤ 100^q := hundred_mul_le_pow (by omega)
  have hmod : 100^q%9 = 1 := by rw [Nat.pow_mod]; simp
  unfold familyBlocks
  omega

theorem elevenFamily_product (q : Nat) : 11*elevenFamily q = 2*100^(familyBlocks q)+9 := by
  unfold elevenFamily
  have h := repeat100_nines (familyBlocks q)
  omega

theorem elevenFamily_formula (q : Nat) : elevenFamily q = (2*100^(familyBlocks q)+9)/11 := by
  rw [← elevenFamily_product q, Nat.mul_comm, Nat.mul_div_cancel _ (by decide : 0 < 11)]

theorem elevenFamily_maximal {q : Nat} (hq : 3 ≤ q) : IsMaximal (elevenFamily q) 11 := by
  let n := elevenFamily q
  let m := familyBlocks q
  let t := 100^q
  let P := 100^m
  let R := repeat100 1 m
  have ⟨hbalance, hm⟩ : 9*m+38 = 11*t ∧ q < m := familyBalance hq
  have ht : 1 ≤ t := Nat.pow_pos (by decide)
  have hR : 99*R+1 = P := repeat100_nines m
  have hN : n = 1+18*R := rfl
  have hprod : n*11 = 2*P+9 := by rw [Nat.mul_comm]; exact elevenFamily_product q
  have small (a b : Nat) (hb : b < 100) (hz : m ≠ 0) :
      digitSum (a*P+b) = digitSum a+digitSum b := by
    have hs : m = (m-1)+1 := by omega
    have h₁ : P = 100^(m-1)*100 := by
      change 100^m = _
      conv => lhs; rw [hs, Nat.pow_succ]
    rw [h₁, ← Nat.mul_assoc, digitSum_append100 _ _ hb, digitSum_mul_hundred_pow]
  have good : digitSum (n*11) = 11 := by
    rw [hprod, small _ _ (by decide) (by omega), digitSum_small (by decide : 2 < 10),
      digitSum_small (by decide : 9 < 10)]
  have double : digitSum (n*(2*11)) < 2*11 := by
    have heq : n*(2*11) = 4*P+18 := by
      rw [Nat.mul_comm 2 11, ← Nat.mul_assoc, hprod, Nat.add_mul]
      omega
    rw [heq, small _ _ (by decide) (by omega), digitSum_small (by decide : 4 < 10),
      digitSum_two_digits (by decide : 18 < 100)]
    decide
  have bounds (r : Nat) (hr0 : 1 ≤ r) (hr1 : r ≤ 10) :
      digitSum (n*(11*t+r)) < 11*t+r ∧ 11*t-r < digitSum (n*(11*t-r)) := by
    let u := 2*r/11
    let v := 2*r%11
    let B := 9*v
    let C := 9*(11-v)
    have hu : u ≤ 1 := by dsimp [u]; omega
    have ⟨hvlo, hvhi⟩ : 1 ≤ v ∧ v ≤ 10 := by dsimp [v]; omega
    have hru : r-u < 10 := by dsimp [u]; omega
    have hscalar : 18*r = 99*u+B := by dsimp [u,B,v]; omega
    have hcomp : B+C = 99 := by dsimp [B,C]; omega
    have hsC : digitSum C = 9 := by
      change digitSum (9*(11-v)) = 9
      apply digitSum_multiple_nine <;> omega
    have hsC9 : 9 ≤ digitSum (C+9) := by
      have heq : C+9 = 9*(12-v) := by dsimp [C]; omega
      by_cases hv1 : v = 1
      · rw [heq, hv1, digitSum_two_digits (by decide)]
        decide
      · rw [heq, digitSum_multiple_nine (by omega : 1 ≤ 12-v) (by omega : 12-v ≤ 10)]
        exact Nat.le_refl _
    have hnT : n*(11*t) = (2*t)*P+9*t := by
      rw [← Nat.mul_assoc, hprod, Nat.add_mul, Nat.mul_right_comm 2 P t]
    have hnr : n*r = u*P+B*R+(r-u) := by
      rw [hN, Nat.add_mul, Nat.one_mul, Nat.mul_right_comm 18 R r, hscalar, Nat.add_mul,
        Nat.mul_right_comm 99 u R, Nat.mul_comm (99*R) u, ← hR, Nat.mul_add, Nat.mul_one]
      omega
    constructor
    · rw [Nat.mul_add]
      have hsT : digitSum (n*(11*t)) = 11 := by
        rw [← Nat.mul_assoc, digitSum_mul_hundred_pow, good]
      have hsub := digitSum_subadd (n*(11*t)) (n*r)
      have hsubr := digitSum_subadd (u*P+B*R) (r-u)
      have hrep : repeat100 B m = B*R := repeat100_eq_mul B m
      have hsB : digitSum B = 9 := digitSum_multiple_nine hvlo hvhi
      rw [← hrep, digitSum_repeat100 _ _ _ (by dsimp [B]; omega), hsB,
        digitSum_small (by omega : u < 10), digitSum_small hru] at hsubr
      rw [hrep, ← hnr] at hsubr
      omega
    · let hi := 2*t-u-1
      let delta := r-u-1
      have hhigh : hi*P+u*P+P = (2*t)*P := by
        rw [← Nat.add_mul, ← Nat.succ_mul]
        congr 1
        dsimp [hi]
        omega
      have hchunks : B*R+C*R+1 = P := by rw [← Nat.add_mul, hcomp, hR]
      have hdiff : n*(11*t-r)+n*r = n*(11*t) := by
        rw [← Nat.mul_add, Nat.sub_add_cancel (by omega)]
      have hraw : n*(11*t-r)+delta = hi*P+C*R+9*t := by
        have hd : delta+1 = r-u := by dsimp [delta,u]; omega
        omega
      have hsum := digitSum_subadd (n*(11*t-r)) delta
      have hdelta : delta < 10 := by dsimp [delta]; omega
      have hhi : 18*q ≤ digitSum hi := digitSum_high_part q u (by omega) hu
      have hblock := digitSum_add_block hi C q m hm (by dsimp [C]; omega)
      rw [hraw, ← repeat100_eq_mul C m, hblock, hsC, digitSum_small hdelta] at hsum
      omega
  apply maximal_of_crossings (n := n) (p := 11) (by decide) good double
  intro r hr hrp
  have hlo := (bounds (11-r) (by omega) (by omega)).2
  have hhi := (bounds r hr (by omega)).1
  have heq : 11*t-(11-r) = r+11*(t-1) := by omega
  have heq' : 11*t+r = r+11*(t-1+1) := by omega
  rw [heq] at hlo
  rw [heq'] at hhi
  exact ⟨t-1, hlo, hhi⟩

theorem elevenFamily_last_digit {q : Nat} (hq : 3 ≤ q) : elevenFamily q % 10 = 9 := by
  have hm : 0 < familyBlocks q := Nat.lt_of_le_of_lt (Nat.zero_le _) (familyBalance hq).2
  have hs : familyBlocks q = (familyBlocks q-1)+1 := by omega
  have hr := repeat100_succ 1 (familyBlocks q-1)
  rw [← hs] at hr
  unfold elevenFamily
  rw [hr, Nat.mul_add]
  omega

theorem arbitrarily_large_eleven_ending_nine (b : Nat) :
    ∃ n, b < n ∧ n%10 = 9 ∧ IsMaximal n 11 := by
  let q := b+3
  have hq : 3 ≤ q := by dsimp [q]; omega
  refine ⟨elevenFamily q, ?_, elevenFamily_last_digit hq, elevenFamily_maximal hq⟩
  have hm : q < familyBlocks q := (familyBalance hq).2
  have hp : 100*familyBlocks q ≤ 100^(familyBlocks q) := hundred_mul_le_pow (by omega)
  have hn := elevenFamily_product q
  dsimp [q] at *
  omega

/-! ## An infinite family with unique positive multiplier 9

Take a string of `9*t` eights followed by a nine. Its value is
`n = (8*10^(9*t+1)+1)/9`, and its digit sum is `72*t+9`, so it is
divisible by 9. Every solution `k` is therefore divisible by 9.
The products `9*n` and `18*n` both have digit sum 9. Subadditivity
then bounds the digit sum at each further multiple of 9 strictly
below that multiplier. -/

theorem digitSum_mod_nine (x : Nat) : digitSum x % 9 = x % 9 := by
  by_cases hx : x = 0
  · simp [hx]
  · have ih := digitSum_mod_nine (x/10)
    have hx' := Nat.mod_add_div x 10
    calc
      digitSum x % 9 = (x%10 + digitSum (x/10)) % 9 := by rw [digitSum_step x]
      _ = (x%10%9 + x/10%9) % 9 := by rw [Nat.add_mod, ih]
      _ = (x%10 + 10*(x/10)) % 9 := by
        conv => rhs; rw [Nat.add_mod, Nat.mul_mod]
        simp
      _ = x%9 := by rw [hx']
termination_by x
decreasing_by exact Nat.div_lt_self (Nat.pos_of_ne_zero hx) (by decide)

def nineFamily (t : Nat) : Nat := (8*10^(9*t+1)+1)/9

private theorem nineFamily_arithmetic (t : Nat) :
    nineFamily t*9 = 8*10^(9*t+1)+1 ∧ nineFamily t%9 = 0 ∧ nineFamily t%10 = 9 := by
  have hp : (10^9)^t%81 = 1 := by rw [Nat.pow_mod]; simp
  have hmul : 10^(9*t+1)%81 = 10 := by
    rw [Nat.pow_succ, Nat.pow_mul, Nat.mul_mod, hp]
  have h := Nat.pow_succ 10 (9*t)
  unfold nineFamily
  omega

private theorem digitSum_append_one_digit (a b t : Nat) (hb : b < 10) :
    digitSum (a*10^(t+1)+b) = digitSum a+b := by
  rw [Nat.pow_succ, ← Nat.mul_assoc, digitSum_step (a*10^t*10+b)]
  have hd : (a*10^t*10+b)/10 = a*10^t := by omega
  have hm : (a*10^t*10+b)%10 = b := by omega
  rw [hd, hm, digitSum_mul_ten_pow, Nat.add_comm]

theorem nineFamily_maximal (t : Nat) : IsMaximal (nineFamily t) 9 := by
  obtain ⟨hprod, hdiv, _⟩ := nineFamily_arithmetic t
  have good : digitSum (nineFamily t*9) = 9 := by
    rw [hprod, digitSum_append_one_digit _ _ _ (by decide), digitSum_small (by decide : 8 < 10)]
  have double : digitSum (nineFamily t*18) = 9 := by
    have h : nineFamily t*18 = 16*10^(9*t+1)+2 := by omega
    rw [h, digitSum_append_one_digit _ _ _ (by decide), digitSum_two_digits (by decide : 16 < 100)]
  refine ⟨good, ?_⟩
  intro k hk
  have hmod := digitSum_mod_nine (nineFamily t*k)
  rw [hk, Nat.mul_mod, hdiv, Nat.zero_mul] at hmod
  by_cases hsmall : k ≤ 9
  · exact hsmall
  have heq : k = 18+9*(k/9-2) := by omega
  have hs := successive_multipliers good 18 (k/9-2)
  rw [← heq, hk, double] at hs
  omega

theorem nineFamily_solutions (t k : Nat) :
    digitSum (nineFamily t*k) = k ↔ k = 0 ∨ k = 9 := by
  obtain ⟨hgood, hmax⟩ := nineFamily_maximal t
  constructor
  · intro hk
    have hbound := hmax k hk
    have hmod := digitSum_mod_nine (nineFamily t*k)
    rw [hk, Nat.mul_mod, (nineFamily_arithmetic t).2.1, Nat.zero_mul] at hmod
    omega
  · rintro (rfl | rfl)
    · simp
    · exact hgood

theorem arbitrarily_large_nine_ending_nine (b : Nat) :
    ∃ n, b < n ∧ n%10 = 9 ∧ IsMaximal n 9 := by
  refine ⟨nineFamily b, ?_, (nineFamily_arithmetic b).2.2, nineFamily_maximal b⟩
  have hp : 9*b+1 < 10^(9*b+1) := Nat.lt_pow_self (by decide)
  have h := (nineFamily_arithmetic b).1
  omega

theorem israel_conjecture_false :
    ¬ ∀ n p : Nat, 0 < n → IsMaximal n p → p < 12 → p = 0 ∨ p = 9 := by
  intro h
  have := h elevenWitness 11 (by decide +kernel) elevenWitness_maximal (by decide)
  omega

#print axioms sevenWitness_maximal
#print axioms elevenWitness_maximal
#print axioms sevenWitness_bound
#print axioms elevenWitness_bound
#print axioms arbitrarily_large_maximal
#print axioms elevenFamily_maximal
#print axioms arbitrarily_large_eleven_ending_nine
#print axioms nineFamily_solutions
#print axioms arbitrarily_large_nine_ending_nine
#print axioms israel_conjecture_false

end A277223
