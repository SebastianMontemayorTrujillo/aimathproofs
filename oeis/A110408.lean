import Init

/-!
# Reverse-block prime concatenations

For original input `n` and decimal reversal `r`, A110408 and A110409
consider `r … r n` with a positive number of copies of `r`.
Both sequence values are zero precisely when no candidate is prime.

Every divisor shared by the two blocks divides every candidate. For
admissible inputs the first two candidates have gcd equal to `gcd(n,r)`.
The inputs `2 * 100^(m+1) + 9`, starting with 209 and 20009, end in 9,
have digit sum 11, and differ from their reversals. Both blocks are divisible
by 11 because `100 ≡ 1 (mod 11)`. These give infinitely many counterexamples.

* https://oeis.org/A110408
* https://oeis.org/A110409
* https://oeis.org/A055483
* https://oeis.org/A071249
* https://oeis.org/A018282/a018282.pdf
* https://github.com/lefttosolve2/open-math-agents/pull/15666
  (prior Lean refutation via 143, with 209 also recorded in the write-up)

Check with Lean 4.36.0 using `lean --error=warning A110408.lean`.
-/

namespace A110408

/-- Ordinary decimal digits, units first. Zero is represented by the empty list. -/
def digits10 (n : Nat) : List Nat :=
  if h : n = 0 then [] else n % 10 :: digits10 (n / 10)
termination_by n
decreasing_by exact Nat.div_lt_self (Nat.zero_lt_of_ne_zero h) (by decide)

def eval10 : List Nat → Nat
  | [] => 0
  | digit :: ds => digit + 10 * eval10 ds

theorem eval10_digits10 (n : Nat) : eval10 (digits10 n) = n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h : n = 0
    · subst n
      rw [digits10] <;> rfl
    · rw [digits10, dite_eq_right h, eval10,
        ih _ (Nat.div_lt_self (Nat.zero_lt_of_ne_zero h) (by decide))]
      omega

private theorem digits10_cons (a n : Nat) (ha : a < 10) (h : a + 10 * n ≠ 0) :
    digits10 (a + 10 * n) = a :: digits10 n := by
  rw [digits10, dite_eq_right h, show (a + 10 * n) % 10 = a by omega,
    show (a + 10 * n) / 10 = n by omega]

private theorem eval10_append (xs ys : List Nat) :
    eval10 (xs ++ ys) = eval10 xs + 10 ^ xs.length * eval10 ys := by
  induction xs with
  | nil => simp [eval10]
  | cons a ds ih =>
    simp only [List.cons_append, eval10, ih, List.length_cons, Nat.pow_succ',
      Nat.mul_add, Nat.mul_assoc, Nat.add_assoc]

private theorem eval10_zeros (k : Nat) : eval10 (List.replicate k 0) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [List.replicate_succ, eval10, ih]

private theorem eval10_eq_zero_iff (ds : List Nat) :
    eval10 ds = 0 ↔ ∀ a ∈ ds, a = 0 := by
  induction ds with
  | nil => simp [eval10]
  | cons a ds ih =>
    rw [eval10]
    simp only [List.forall_mem_cons, ← ih]
    omega

private theorem eval10_mod_three (ds : List Nat) : eval10 ds % 3 = ds.sum % 3 := by
  induction ds with
  | nil => rfl
  | cons a ds ih =>
    simp only [eval10, List.sum_cons]
    omega

/-- Primality in its usual proper-divisor form. -/
def Prime (n : Nat) : Prop :=
  2 ≤ n ∧ ∀ d : Nat, 2 ≤ d → d < n → ¬ d ∣ n

def Admissible (n : Nat) : Prop :=
  n % 10 = 1 ∨ n % 10 = 3 ∨ n % 10 = 7 ∨ n % 10 = 9

def reverse (n : Nat) : Nat := eval10 (digits10 n).reverse

def blockBase (n : Nat) : Nat := 10 ^ (digits10 n).length

def reversePrefix (n : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => blockBase n * reversePrefix n k + reverse n

/-- `k` reverse blocks followed by one original input block. -/
def candidate (n k : Nat) : Nat := blockBase n * reversePrefix n k + n

private theorem reversePrefix_eq_eval10 (n k : Nat) :
    reversePrefix n k = eval10 (List.replicate k (digits10 n).reverse).flatten := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp [reversePrefix, ih, List.replicate_succ, eval10_append, reverse, blockBase,
      Nat.add_comm]

theorem candidate_eq_eval10 (n k : Nat) :
    candidate n k = eval10 (digits10 n ++ (List.replicate k (digits10 n).reverse).flatten) := by
  rw [eval10_append, eval10_digits10, ← reversePrefix_eq_eval10]
  exact Nat.add_comm _ _

/-- The zero predicate of both sequences, reindexed by the original input. -/
def IsZero (n : Nat) : Prop := ∀ k : Nat, ¬ Prime (candidate n (k + 1))

def ClaimedZero (n : Nat) : Prop := (Prime n ∧ reverse n = n) ∨ 3 ∣ n

def Conjecture : Prop := ∀ n : Nat, Admissible n → (IsZero n ↔ ClaimedZero n)

theorem dvd_candidate {n d : Nat} (hn : d ∣ n) (hr : d ∣ reverse n) (k : Nat) :
    d ∣ candidate n k := by
  have hprefix (j : Nat) : d ∣ reversePrefix n j := by
    induction j with
    | zero => exact Nat.dvd_zero d
    | succ j ih => exact Nat.dvd_add (Nat.dvd_mul_left_of_dvd ih _) hr
  exact Nat.dvd_add (Nat.dvd_mul_left_of_dvd (hprefix k) _) hn

private theorem coprime_ten {n : Nat} (hn : Admissible n) : n.Coprime 10 := by
  change n.gcd 10 = 1
  rw [Nat.gcd_comm n 10, Nat.gcd_rec 10 n]
  rcases hn with h | h | h | h <;> rw [h] <;> decide

private theorem coprime_blockBase {n : Nat} (hn : Admissible n) : n.Coprime (blockBase n) := by
  have hpow (k : Nat) : n.Coprime (10 ^ k) := by
    induction k with
    | zero => exact Nat.gcd_one_right n
    | succ k ih =>
      rw [Nat.pow_succ]
      exact ih.mul_right (coprime_ten hn)
  exact hpow _

/-- The first two candidates determine the common divisors of the entire family. -/
theorem dvd_first_two_iff {n d : Nat} (hn : Admissible n) :
    (d ∣ candidate n 1 ∧ d ∣ candidate n 2) ↔ (d ∣ n ∧ d ∣ reverse n) := by
  constructor
  · rintro ⟨hfirst, hsecond⟩
    have hfirstBase : (candidate n 1).Coprime (blockBase n) := by
      simpa only [Nat.Coprime, candidate, Nat.gcd_mul_left_add_left] using coprime_blockBase hn
    have hdBase := hfirstBase.coprime_dvd_left hfirst
    have hsecondEq : candidate n 2 =
        blockBase n * (blockBase n * reverse n) + candidate n 1 := by
      simp only [candidate, reversePrefix, Nat.mul_zero, Nat.zero_add, Nat.mul_add, Nat.add_assoc]
    rw [hsecondEq] at hsecond
    have hproduct := (Nat.dvd_add_iff_left hfirst).mpr hsecond
    have hr := hdBase.dvd_of_dvd_mul_left (hdBase.dvd_of_dvd_mul_left hproduct)
    have hfirst' : d ∣ blockBase n * reverse n + n := by
      simpa only [candidate, reversePrefix, Nat.mul_zero, Nat.zero_add] using hfirst
    exact ⟨(Nat.dvd_add_iff_right (Nat.dvd_mul_left_of_dvd hr _)).mpr hfirst', hr⟩
  · rintro ⟨hinput, hreverse⟩
    exact ⟨dvd_candidate hinput hreverse 1, dvd_candidate hinput hreverse 2⟩

theorem gcd_first_two {n : Nat} (hn : Admissible n) :
    (candidate n 1).gcd (candidate n 2) = n.gcd (reverse n) := by
  have hleft := (dvd_first_two_iff hn).mp
    ⟨Nat.gcd_dvd_left (candidate n 1) (candidate n 2), Nat.gcd_dvd_right _ _⟩
  have hright := (dvd_first_two_iff hn).mpr
    ⟨Nat.gcd_dvd_left n (reverse n), Nat.gcd_dvd_right _ _⟩
  exact Nat.dvd_antisymm (Nat.dvd_gcd hleft.1 hleft.2) (Nat.dvd_gcd hright.1 hright.2)

theorem dvd_all_candidates_iff {n d : Nat} (hn : Admissible n) :
    (∀ k : Nat, d ∣ candidate n (k + 1)) ↔ (d ∣ n ∧ d ∣ reverse n) := by
  constructor
  · intro h
    exact (dvd_first_two_iff hn).mp ⟨h 0, h 1⟩
  · rintro ⟨hinput, hreverse⟩ k
    exact dvd_candidate hinput hreverse (k + 1)

private theorem reverse_pos {n : Nat} (hn : 0 < n) : 0 < reverse n := by
  have hr (hz : reverse n = 0) : n = 0 := by
    have hreverse := (eval10_eq_zero_iff (digits10 n).reverse).mp hz
    have h := (eval10_eq_zero_iff (digits10 n)).mpr
      (fun a ha => hreverse a (List.mem_reverse.mpr ha))
    rwa [eval10_digits10] at h
  omega

theorem zero_of_common_divisor {n d : Nat} (hn : 0 < n) (hd : 2 ≤ d)
    (hdiv : d ∣ n) (hrev : d ∣ reverse n) : IsZero n := by
  intro k hp
  have hprefix : 0 < reversePrefix n (k + 1) := by
    have := reverse_pos hn
    simp only [reversePrefix]
    omega
  have hbase : 0 < blockBase n := Nat.pow_pos (by decide)
  have hlt : n < candidate n (k + 1) :=
    Nat.lt_add_of_pos_left (Nat.mul_pos hbase hprefix)
  exact hp.2 d hd (Nat.lt_of_le_of_lt (Nat.le_of_dvd hn hdiv) hlt) (dvd_candidate hdiv hrev _)

theorem zero_of_gcd_gt_one {n : Nat} (hn : 0 < n) (h : 1 < n.gcd (reverse n)) :
    IsZero n :=
  zero_of_common_divisor hn h (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)

private theorem three_dvd_reverse {n : Nat} (h : 3 ∣ n) : 3 ∣ reverse n := by
  rw [Nat.dvd_iff_mod_eq_zero, reverse, eval10_mod_three, List.sum_reverse_nat,
    ← eval10_mod_three, eval10_digits10, ← Nat.dvd_iff_mod_eq_zero]
  exact h

theorem zero_of_claimed_zero {n : Nat} (hn : Admissible n) (h : ClaimedZero n) : IsZero n := by
  have hpos : 0 < n := by
    rcases hn with h | h | h | h <;> omega
  rcases h with ⟨hp, hpal⟩ | hthree
  · exact zero_of_common_divisor hpos hp.1 (Nat.dvd_refl n) (hpal.symm ▸ Nat.dvd_refl n)
  · exact zero_of_common_divisor hpos (by decide) hthree (three_dvd_reverse hthree)

theorem negation_iff :
    ¬ Conjecture ↔ ∃ n : Nat, Admissible n ∧ IsZero n ∧ ¬ ClaimedZero n := by
  constructor
  · intro h
    apply Classical.byContradiction
    intro hw
    apply h
    intro n hn
    refine ⟨?_, zero_of_claimed_zero hn⟩
    intro hz
    exact Classical.byContradiction (fun hc => hw ⟨n, hn, hz, hc⟩)
  · rintro ⟨n, hn, hz, hc⟩ h
    exact hc ((h n hn).mp hz)

def family (m : Nat) : Nat := 2 * 100 ^ (m + 1) + 9

private theorem digits10_padded (a k : Nat) (ha : 0 < a) (ha' : a < 10) :
    digits10 (10 ^ k * a) = List.replicate k 0 ++ [a] := by
  induction k with
  | zero =>
    have hd := digits10_cons a 0 ha' (by omega)
    have hz : digits10 0 = [] := by rw [digits10, dite_eq_left rfl]
    simpa only [Nat.mul_zero, Nat.add_zero, hz, Nat.pow_zero, Nat.one_mul,
      List.replicate_zero, List.nil_append] using hd
  | succ k ih =>
    have hpos : 0 < 10 * (10 ^ k * a) :=
      Nat.mul_pos (by decide) (Nat.mul_pos (Nat.pow_pos (by decide)) ha)
    have hd := digits10_cons 0 (10 ^ k * a) (by decide) (by omega)
    simp only [Nat.zero_add] at hd
    rw [Nat.pow_succ', Nat.mul_assoc, hd, List.replicate_succ, List.cons_append, ih]

private theorem padded_pow (m a : Nat) :
    10 * (10 ^ (2 * m + 1) * a) = a * 100 ^ (m + 1) := by
  rw [← Nat.mul_assoc, ← Nat.pow_succ', show (2 * m + 1).succ = 2 * (m + 1) by omega,
    Nat.pow_mul]
  exact Nat.mul_comm _ _

private theorem family_digits (m : Nat) :
    digits10 (family m) = 9 :: (List.replicate (2 * m + 1) 0 ++ [2]) := by
  rw [family, Nat.add_comm, ← padded_pow, digits10_cons 9 _ (by decide) (by omega),
    digits10_padded 2 _ (by decide) (by decide)]

theorem reverse_family (m : Nat) : reverse (family m) = 9 * 100 ^ (m + 1) + 2 := by
  rw [reverse, family_digits]
  simp only [List.reverse_cons, List.reverse_append, List.reverse_nil, List.nil_append,
    List.reverse_replicate, List.cons_append]
  rw [eval10, eval10_append, eval10_zeros, List.length_replicate, Nat.zero_add]
  change 2 + 10 * (10 ^ (2 * m + 1) * 9) = _
  rw [padded_pow, Nat.add_comm]

theorem family_increasing {a b : Nat} (hab : a < b) : family a < family b := by
  have hp : 100 ^ (a + 1) < 100 ^ (b + 1) :=
    Nat.pow_lt_pow_right (by decide) (Nat.add_lt_add_right hab 1)
  unfold family
  omega

private theorem pow_mod_one {d : Nat} (hd : 1 < d) (h : 100 % d = 1) (k : Nat) :
    100 ^ k % d = 1 := by
  induction k with
  | zero => simpa only [Nat.pow_zero] using Nat.mod_eq_of_lt hd
  | succ k ih => rw [Nat.pow_succ, Nat.mul_mod, ih, h, Nat.mul_one, Nat.mod_eq_of_lt hd]

private theorem linear_mod (a x b d : Nat) :
    (a * x + b) % d = (a * (x % d) + b) % d := by
  calc
    (a * x + b) % d = ((a * x) % d + b) % d := (Nat.mod_add_mod _ _ _).symm
    _ = ((a * (x % d)) % d + b) % d := by rw [Nat.mul_mod_mod]
    _ = (a * (x % d) + b) % d := Nat.mod_add_mod _ _ _

theorem family_counterexamples (m : Nat) :
    Admissible (family m) ∧ IsZero (family m) ∧
      reverse (family m) ≠ family m ∧ ¬ 3 ∣ family m := by
  have h10 : 100 ^ (m + 1) % 10 = 0 := by
    rw [Nat.pow_succ, Nat.mul_mod]
    simp
  have h11 : 100 ^ (m + 1) % 11 = 1 := pow_mod_one (by decide) (by decide) _
  have h3 : 100 ^ (m + 1) % 3 = 1 := pow_mod_one (by decide) (by decide) _
  have hn10 : family m % 10 = 9 := by rw [family, linear_mod, h10]
  have hr10 : reverse (family m) % 10 = 2 := by rw [reverse_family, linear_mod, h10]
  have hn11 : 11 ∣ family m := by rw [Nat.dvd_iff_mod_eq_zero, family, linear_mod, h11]
  have hr11 : 11 ∣ reverse (family m) := by
    rw [Nat.dvd_iff_mod_eq_zero, reverse_family, linear_mod, h11]
  have hn3 : ¬ 3 ∣ family m := by
    rw [Nat.dvd_iff_mod_eq_zero, family, linear_mod, h3]
    decide
  have hnpos : 0 < family m := Nat.lt_of_lt_of_le (by decide : 0 < 9) (Nat.le_add_left _ _)
  exact ⟨Or.inr (Or.inr (Or.inr hn10)), zero_of_common_divisor hnpos (by decide) hn11 hr11,
    fun heq => by rw [heq, hn10] at hr10; contradiction, hn3⟩

theorem witness_209 :
    Admissible 209 ∧ IsZero 209 ∧ reverse 209 ≠ 209 ∧ ¬ 3 ∣ (209 : Nat) :=
  family_counterexamples 0

theorem witness_20009 :
    Admissible 20009 ∧ IsZero 20009 ∧ reverse 20009 ≠ 20009 ∧ ¬ 3 ∣ (20009 : Nat) :=
  family_counterexamples 1

theorem conjecture_false : ¬ Conjecture := by
  obtain ⟨ha, hz, hp, hthree⟩ := witness_20009
  exact negation_iff.mpr ⟨20009, ha, hz, fun h => h.elim (fun h => hp h.2) hthree⟩

end A110408

#print axioms A110408.candidate_eq_eval10
#print axioms A110408.gcd_first_two
#print axioms A110408.dvd_all_candidates_iff
#print axioms A110408.zero_of_gcd_gt_one
#print axioms A110408.negation_iff
#print axioms A110408.family_increasing
#print axioms A110408.family_counterexamples
#print axioms A110408.witness_209
#print axioms A110408.witness_20009
#print axioms A110408.conjecture_false
