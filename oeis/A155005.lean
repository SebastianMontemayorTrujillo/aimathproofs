import Init

/-!
# Wilson's conjecture in OEIS A155005

A155005 asks for the least positive integer with exactly a prescribed number of
distinct positive divisors whose ordinary decimal representations occur as
contiguous substrings. A121041 gives the count. A block beginning with zero
can be skipped because deleting its leading zeros gives a shorter occurrence
of the same positive integer. The all-zero blocks contribute no divisor.

For exponents 1 through 5, the OEIS table places the proposed integers
at indices 10, 15, 19, 23 and 27. The published Lean refutation computes the
count at exponent 3 and uses it to disprove the conjecture. The theorem
`count_1125_mul_pow` below proves the formula for every exponent at least 2.

* https://oeis.org/A155005
* https://oeis.org/A121041
* https://oeis.org/A121042
* https://oeis.org/A239058
* https://oeis.org/A218978
* https://github.com/lefttosolve2/open-math-agents/pull/62155

## Counting appended zeros

Let the positive decimal prefix p end in a nonzero digit. For each distinct
substring value u whose first and last digits are nonzero, let z(u) be the
greatest number of consecutive zeros immediately following an occurrence of u
in p. In p followed by t zeros the maximum is z(u) for a nonsuffix and
max(z(u),t) for a suffix. Every candidate is uniquely u·10^j, where j ranges
from zero to this maximum. The uniqueness follows by stripping the decimal
trailing zeros. Every exponent in the indicated range actually occurs.

For q = 2 or 5 let v_q denote its prime valuation. Let c(u) be u with all
factors of 2 and 5 removed. The chain contributes zero if c(u) does not divide
p. Otherwise set e(u) = max(0, v₂(u)−v₂(p), v₅(u)−v₅(p)). Comparing prime
valuations shows that u·10^j divides p·10^t exactly when j ≤ t−e(u).
Thus the count is the sum over the eligible u of
max(0, 1 + min(t−e(u), maximum after appending t zeros)), in integer
arithmetic. For t ≥ max_u (z(u)+e(u)) the slope is the number of eligible
suffixes.

The prefix 1125 has eligible suffixes 5, 25, 125 and 1125 with e = 0.
The other eligible substrings are 1, 2 and 12 with e = 0, 1 and 2.
The remaining candidates 11 and 112 have coprime parts 11 and 7.
Therefore the count is 4(t+1)+1+[t≥1]+[t≥2], with square brackets denoting
indicators. This yields 10, 15 and then 4t+7 for all t ≥ 2. Every proposed
witness with n ≥ 3 has strictly fewer than 5+5n divisors.

## Smaller integers with the exact count

The following table records the suffix thresholds and the other eligible
substrings (u:e, where an omitted threshold is zero). All listed prefixes
contain only nonzero digits, so z(u) = 0. The table can be checked by
forming every nonempty contiguous block and applying the valuation rule.

  p         eligible suffixes                          other eligible substrings
  721875    5 75 875 1875 21875 721875                  1 2:1 7 8:3 21
  815625    5 25 625 5625 15625:1 815625                1 2:1 6:1 8:3 15
  66515625  5 25 625 5625 15625 515625 66515625          1 2:1 6:1 15 66:1
  4921875   5 75 875 1875 21875 4921875                 1 2:1 4:2 7 8:3 9 18:1 21
  2165625   5 25 625 5625 65625 2165625                 1 2:1 6:1 16:4 21 56:3 165
  1753125   5 25 125 3125 53125 1753125                 1 2:1 3 12:2 17 75
  13584375  5 75 375 4375 84375 13584375                1 3 4:2 7 8:3 35 84:2 135 3584:9

For t at least the largest threshold on a row, add one for each nonsuffix
and t−e+1 for each suffix. In the displayed order, this gives 6t+11, 6t+10,
7t+12, 6t+14, 6t+13, 6t+12 and 6t+15.

At the starting pairs (n,t) = (12,9), (13,10), (14,9), (15,11), (16,12),
(17,13), (20,15) the counts are exactly 5+5n and the integers are strictly
below 1125·10^n. The Lean theorem `smaller_seed_witnesses` checks these
seven instances. On each slope-6 row, increasing n by 6 and t by 5
preserves the exact count relation and strengthens the inequality, since
the two compared integers are multiplied by 10^5 and 10^6 respectively.
The six such rows cover every n ≥ 12 apart from n = 14, which is the
slope-7 seed. In particular a(5+5n) ≤ 10^(5n/6 + O(1)), as n grows.

## Search

Direct enumeration of all 1 ≤ m ≤ 200,000,000 matched all 28 published
minima, including a(20) = 3,124,800 and a(25) = 103,125,000, and reached no
count above 28. A trailing-zero search applied the chain formula to all
prefixes p ≤ 999,999 with 10 ∤ p, then to the prefixes p ≤ 99,999,999
having slope at least six. The latter scan found 720 such prefixes,
including slope-seven examples. A separate scan covered 862,164 prefixes
having up to four nonzero digits and one or two internal zero runs of
length at most six, with arbitrary terminal zeros. Its largest slope
was four. These searches were local experiments.

Lean 4.36.0 command from the oeis directory:
`lean -j 1 --error=warning A155005.lean`.
-/

namespace OEIS.A155005

/-- All nonempty prefixes of a digit word. -/
private def prefixes : List Char → List (List Char)
  | [] => []
  | c :: cs => [c] :: (prefixes cs).map (c :: ·)

/-- All nonempty contiguous digit words, with repetitions. -/
private def substrings : List Char → List (List Char)
  | [] => []
  | c :: cs => prefixes (c :: cs) ++ substrings cs

private def wordValue (word : List Char) : Nat :=
  word.foldl (fun value digit => 10 * value + (digit.toNat - '0'.toNat)) 0

/-- Distinct positive divisors of `m` occurring as canonical decimal
substrings of `m`. Digits are written most significant first. -/
def substringDivisors (m : Nat) : List Nat :=
  ((substrings (Nat.toDigits 10 m)).filterMap fun word =>
    let d := wordValue word
    if word.head? != some '0' && d > 0 && m % d == 0 then some d else none).eraseDups

/-- A121041. -/
def count (m : Nat) : Nat := (substringDivisors m).length

/-- Being the smallest positive integer with exactly `k` substring divisors. -/
def IsTerm (k m : Nat) : Prop :=
  0 < m ∧ count m = k ∧ ∀ x, 0 < x → count x = k → m ≤ x

/-- The conjecture stated in A155005. -/
def WilsonConjecture : Prop :=
  ∀ n : Nat, 0 < n → IsTerm (5 + 5 * n) (1125 * 10 ^ n)

theorem proposed_divisors_at_three :
    substringDivisors (1125 * 10 ^ 3) =
      [1, 1125, 11250, 112500, 1125000, 12, 125, 1250, 12500, 125000,
        2, 25, 250, 2500, 25000, 5, 50, 500, 5000] := by decide +kernel

theorem proposed_count_at_three : count (1125 * 10 ^ 3) = 19 := by decide +kernel

theorem conjecture_false : ¬ WilsonConjecture := by
  intro h
  have h20 : count (1125 * 10 ^ 3) = 20 := (h 3 (by decide)).2.1
  rw [proposed_count_at_three] at h20
  contradiction

theorem index_twenty_witness : count 3124800 = 20 := by decide +kernel

/-- A particular number witnesses a strict upper bound for A155005. -/
def SmallerWitness (n m : Nat) : Prop :=
  0 < m ∧ m < 1125 * 10 ^ n ∧ count m = 5 + 5 * n

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2500000 in
theorem smaller_seed_witnesses :
    SmallerWitness 12 (721875 * 10 ^ 9) ∧
    SmallerWitness 13 (815625 * 10 ^ 10) ∧
    SmallerWitness 14 (66515625 * 10 ^ 9) ∧
    SmallerWitness 15 (4921875 * 10 ^ 11) ∧
    SmallerWitness 16 (2165625 * 10 ^ 12) ∧
    SmallerWitness 17 (1753125 * 10 ^ 13) ∧
    SmallerWitness 20 (13584375 * 10 ^ 15) := by
  unfold SmallerWitness
  decide +kernel

/-! ## Formal count for the prefix 1125 -/

-- Once enough fuel is available, the accumulated suffix passes through unchanged.
private theorem toDigitsCore_append (n fuel other : Nat) (h : n < fuel)
    (ho : n < other) (acc tail : List Char) :
    Nat.toDigitsCore 10 fuel n (acc ++ tail) =
      Nat.toDigitsCore 10 other n acc ++ tail := by
  induction fuel generalizing n other acc with
  | zero => omega
  | succ fuel ih =>
    cases other with
    | zero => omega
    | succ other =>
      simp only [Nat.toDigitsCore]
      split
      · rfl
      · rename_i hdiv
        have hlt : n / 10 < n := Nat.div_lt_self (by omega) (by decide)
        exact ih (n / 10) other (by omega) (by omega) (Nat.digitChar (n % 10) :: acc)

private theorem decimal_mul_ten (n : Nat) (hn : 0 < n) :
    Nat.toDigits 10 (n * 10) = Nat.toDigits 10 n ++ ['0'] := by
  unfold Nat.toDigits
  rw [Nat.toDigitsCore, Nat.mul_div_cancel n (by decide : 0 < 10), Nat.mul_mod_left]
  simp only [Nat.ne_of_gt hn, ite_false]
  exact toDigitsCore_append n (n * 10) (n + 1) (by omega) (by omega) [] ['0']

private theorem digits_1125 (t : Nat) :
    Nat.toDigits 10 (1125 * 10 ^ t) = ['1', '1', '2', '5'] ++ List.replicate t '0' := by
  induction t with
  | zero => decide +kernel
  | succ t ih =>
    rw [Nat.pow_succ, ← Nat.mul_assoc,
      decimal_mul_ten _ (Nat.mul_pos (by decide) (Nat.pow_pos (by decide))), ih,
      List.replicate_succ', List.append_assoc]

private theorem prefixes_append (a b : List Char) :
    prefixes (a ++ b) = prefixes a ++ (prefixes b).map (a ++ ·) := by
  induction a with
  | nil => simp [prefixes]
  | cons c a ih =>
    simp [prefixes, ih, List.map_append, List.map_map, Function.comp_def]

private theorem mem_prefixes {w s : List Char} :
    w ∈ prefixes s ↔ w ≠ [] ∧ w <+: s := by
  induction s generalizing w with
  | nil => simp [prefixes]
  | cons c s ih =>
    cases w with
    | nil => simp [prefixes, ih]
    | cons d w =>
      cases w with
      | nil => simp [prefixes, ih, List.mem_map, eq_comm]
      | cons e w =>
        simp only [prefixes, List.mem_cons, List.cons.injEq, List.cons_ne_nil,
          and_false, false_or, List.mem_map, List.cons_prefix_cons, true_and, ne_eq, not_false_eq_true]
        constructor
        · rintro ⟨u, hu, rfl, rfl⟩
          exact ⟨rfl, (ih.mp hu).2⟩
        · rintro ⟨rfl, hw⟩
          exact ⟨_, ih.mpr ⟨by simp, hw⟩, rfl, rfl⟩

private theorem mem_substrings {w s : List Char} :
    w ∈ substrings s ↔ w ≠ [] ∧ w <:+: s := by
  induction s with
  | nil => simp [substrings]
  | cons c s ih =>
    simp only [substrings, List.mem_append, mem_prefixes, ih, List.infix_cons_iff]
    exact (and_or_left ..).symm

private theorem mem_zero_prefixes {w : List Char} {t : Nat} :
    w ∈ prefixes (List.replicate t '0') ↔
      ∃ j, 0 < j ∧ j ≤ t ∧ w = List.replicate j '0' := by
  rw [mem_prefixes, List.prefix_replicate_iff]
  constructor
  · rintro ⟨hn, hj, hw⟩
    exact ⟨w.length, List.length_pos_iff.mpr hn, hj, hw⟩
  · rintro ⟨j, hj, hle, rfl⟩
    have hn : List.replicate j '0' ≠ [] := by cases j <;> simp_all
    exact ⟨hn, by simpa, by simp⟩

private theorem zero_substring_head {w : List Char} {t : Nat}
    (h : w ∈ substrings (List.replicate t '0')) : w.head? = some '0' := by
  obtain ⟨hn, hi⟩ := mem_substrings.mp h
  obtain ⟨_, hw⟩ := List.infix_replicate_iff.mp hi
  rw [hw]
  cases hj : w.length with
  | zero => exact False.elim (hn (List.length_eq_zero_iff.mp hj))
  | succ j => rfl

private theorem mem_prefixes_zeros {w p : List Char} {c : Char} {t : Nat} :
    w ∈ prefixes (p ++ c :: List.replicate t '0') ↔
      w ∈ prefixes p ∨ ∃ j, j ≤ t ∧ w = p ++ c :: List.replicate j '0' := by
  rw [prefixes_append, List.mem_append]
  constructor
  · rintro (hi | he)
    · exact Or.inl hi
    · obtain ⟨z, hz, rfl⟩ := List.mem_map.mp he
      simp only [prefixes, List.mem_cons, List.mem_map] at hz
      rcases hz with rfl | ⟨u, hu, rfl⟩
      · exact Or.inr ⟨0, Nat.zero_le _, rfl⟩
      · obtain ⟨j, _, hj, rfl⟩ := mem_zero_prefixes.mp hu
        exact Or.inr ⟨j, hj, rfl⟩
  · rintro (hi | ⟨j, hj, rfl⟩)
    · exact Or.inl hi
    · refine Or.inr (List.mem_map.mpr ⟨_, ?_, rfl⟩)
      cases j with
      | zero => exact List.mem_cons_self
      | succ j =>
        exact List.mem_cons_of_mem _ (List.mem_map.mpr
          ⟨_, mem_zero_prefixes.mpr ⟨j+1, by omega, hj, rfl⟩, rfl⟩)

private def shortWords : List (List Char) :=
  [['1'], ['2'], ['1', '1'], ['1', '2'], ['1', '1', '2']]

private def suffixWords : List (List Char) :=
  [['5'], ['2', '5'], ['1', '2', '5'], ['1', '1', '2', '5']]

private theorem mem_1125_words {w : List Char} {t : Nat} :
    (w ∈ substrings (['1', '1', '2', '5'] ++ List.replicate t '0') ∧
      w.head? ≠ some '0') ↔
    w ∈ shortWords ∨ ∃ p ∈ suffixWords, ∃ j, j ≤ t ∧ w = p ++ List.replicate j '0' := by
  change (w ∈ (prefixes (['1', '1', '2'] ++ '5' :: List.replicate t '0') ++
    (prefixes (['1', '2'] ++ '5' :: List.replicate t '0') ++
    (prefixes (['2'] ++ '5' :: List.replicate t '0') ++
    (prefixes ([] ++ '5' :: List.replicate t '0') ++ substrings (List.replicate t '0'))))) ∧
    w.head? ≠ some '0') ↔ _
  conv =>
    lhs
    simp only [List.mem_append, mem_prefixes_zeros, prefixes, List.map_cons, List.map_nil,
      List.mem_cons, List.not_mem_nil, or_false, false_or, or_assoc]
  constructor
  · rintro ⟨h, hh⟩
    rcases h with h | h | h | h | h | h | h | h | h | h | h
    all_goals first
      | apply Or.inl
        solve | simp [shortWords, h]
      | exact False.elim (hh (zero_substring_head h))
      | obtain ⟨j, hj, h⟩ := h
        apply Or.inr
        first
          | exact ⟨['1', '1', '2', '5'], by decide, j, hj, h⟩
          | exact ⟨['1', '2', '5'], by decide, j, hj, h⟩
          | exact ⟨['2', '5'], by decide, j, hj, h⟩
          | exact ⟨['5'], by decide, j, hj, h⟩
  · rintro (h | ⟨p, hp, j, hj, rfl⟩)
    · simp only [shortWords, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl <;> simp
    · simp only [suffixWords, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl
      all_goals
        refine ⟨?_, by simp⟩
        repeat (first | exact Or.inl ⟨j, hj, rfl⟩ | apply Or.inr)

private theorem wordValue_zeros (w : List Char) (j : Nat) :
    wordValue (w ++ List.replicate j '0') = wordValue w * 10 ^ j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [List.replicate_succ', ← List.append_assoc]
    unfold wordValue at *
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil, ih, Nat.pow_succ]
    simp [Nat.mul_comm, Nat.mul_assoc]

private theorem mem_substringDivisors {d m : Nat} :
    d ∈ substringDivisors m ↔
      (∃ w ∈ substrings (Nat.toDigits 10 m), w.head? ≠ some '0' ∧ wordValue w = d) ∧
      0 < d ∧ d ∣ m := by
  simp only [substringDivisors, List.mem_eraseDups, List.mem_filterMap]
  constructor
  · rintro ⟨w, hw, h⟩
    split at h
    · rename_i hgood
      simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq, beq_iff_eq] at hgood
      cases h
      exact ⟨⟨w, hw, hgood.1.1, rfl⟩, hgood.1.2, Nat.dvd_of_mod_eq_zero hgood.2⟩
    · contradiction
  · rintro ⟨⟨w, hw, hh, rfl⟩, hd, hm⟩
    exact ⟨w, hw, by simp [hh, hd, Nat.mod_eq_zero_of_dvd hm]⟩

private def suffixValues : List Nat := [5, 25, 125, 1125]

private theorem candidate_values {d t : Nat} :
    (∃ w ∈ substrings (Nat.toDigits 10 (1125 * 10 ^ t)),
      w.head? ≠ some '0' ∧ wordValue w = d) ↔
    d ∈ ([1, 2, 11, 12, 112] : List Nat) ∨
      ∃ a ∈ suffixValues, ∃ j, j ≤ t ∧ d = a * 10 ^ j := by
  rw [digits_1125]
  have short_eq : shortWords.map wordValue = [1, 2, 11, 12, 112] := by decide +kernel
  have suffix_eq : suffixWords.map wordValue = suffixValues := by decide +kernel
  rw [← short_eq, ← suffix_eq]
  constructor
  · rintro ⟨w, hw, hh, rfl⟩
    rcases mem_1125_words.mp ⟨hw, hh⟩ with h | ⟨p, hp, j, hj, rfl⟩
    · exact Or.inl (List.mem_map_of_mem h)
    · exact Or.inr ⟨_, List.mem_map_of_mem hp, j, hj, wordValue_zeros p j⟩
  · rintro (h | ⟨a, ha, j, hj, rfl⟩)
    · obtain ⟨w, hw, rfl⟩ := List.mem_map.mp h
      have hw' := (mem_1125_words (t := t)).mpr (Or.inl hw)
      exact ⟨w, hw'.1, hw'.2, rfl⟩
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ha
      have hw' := mem_1125_words.mpr (Or.inr ⟨p, hp, j, hj, rfl⟩)
      exact ⟨_, hw'.1, hw'.2, wordValue_zeros p j⟩

private def coreValues : List Nat := [1, 2, 12]

private theorem mem_divisors_1125 {d t : Nat} (ht : 2 ≤ t) :
    d ∈ substringDivisors (1125 * 10 ^ t) ↔
    d ∈ coreValues ∨ ∃ a ∈ suffixValues, ∃ j, j ≤ t ∧ d = a * 10 ^ j := by
  rw [mem_substringDivisors, candidate_values]
  constructor
  · rintro ⟨hd | h, _, hm⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl | rfl | rfl | rfl
      · exact Or.inl (by decide)
      · exact Or.inl (by decide)
      · exact False.elim ((by decide : ¬ (11 ∣ 1125))
          (((by decide : Nat.Coprime 11 10).pow_right t).dvd_of_dvd_mul_right hm))
      · exact Or.inl (by decide)
      · have h7 := Nat.dvd_trans (by decide : 7 ∣ 112) hm
        exact False.elim ((by decide : ¬ (7 ∣ 1125))
          (((by decide : Nat.Coprime 7 10).pow_right t).dvd_of_dvd_mul_right h7))
    · exact Or.inr h
  · rintro (hd | ⟨a, ha, j, hj, rfl⟩)
    · have valid : ∀ x ∈ coreValues, x ∈ ([1, 2, 11, 12, 112] : List Nat) ∧
          0 < x ∧ x ∣ 1125 * 10 ^ 2 := by
        simp only [coreValues, List.mem_cons, List.not_mem_nil, or_false]
        rintro x (rfl | rfl | rfl) <;> decide
      obtain ⟨hmem, hp, hv⟩ := valid d hd
      exact ⟨Or.inl hmem, hp, Nat.dvd_trans hv
        (Nat.mul_dvd_mul (Nat.dvd_refl _) (Nat.pow_dvd_pow _ ht))⟩
    · have valid : ∀ x ∈ suffixValues, 0 < x ∧ x ∣ 1125 := by
        simp only [suffixValues, List.mem_cons, List.not_mem_nil, or_false]
        rintro x (rfl | rfl | rfl | rfl) <;> decide
      obtain ⟨hp, hv⟩ := valid a ha
      exact ⟨Or.inr ⟨a, ha, j, hj, rfl⟩, Nat.mul_pos hp (Nat.pow_pos (by decide)),
        Nat.mul_dvd_mul hv (Nat.pow_dvd_pow _ hj)⟩

private theorem eraseDups_nodup (xs : List Nat) : xs.eraseDups.Nodup :=
  aux xs [] (by simp)
where
  aux (xs acc : List Nat) (h : acc.Nodup) :
      (List.eraseDupsBy.loop (· == ·) xs acc).Nodup := by
    induction xs generalizing acc with
    | nil => simpa [List.eraseDupsBy.loop, List.Nodup, List.pairwise_reverse, ne_comm] using h
    | cons x xs ih =>
      cases hb : acc.any (x == ·) with
      | true => simpa [List.eraseDupsBy.loop, hb] using ih acc h
      | false =>
        have hx : x ∉ acc := by
          intro hx
          exact (List.any_eq_false.mp hb x hx) (by simp)
        simpa [List.eraseDupsBy.loop, hb] using ih (x :: acc) (List.nodup_cons.mpr ⟨hx, h⟩)

private theorem decimal_scale_inj {a b i j : Nat} (ha : a % 10 ≠ 0) (hb : b % 10 ≠ 0)
    (h : a * 10 ^ i = b * 10 ^ j) : a = b ∧ i = j := by
  induction i generalizing j with
  | zero =>
    cases j with
    | zero => exact ⟨by simpa using h, rfl⟩
    | succ j =>
      have hmod := congrArg (· % 10) h
      simp [Nat.pow_succ, ← Nat.mul_assoc] at hmod
      exact False.elim (ha hmod)
  | succ i ih =>
    cases j with
    | zero =>
      have hmod := congrArg (· % 10) h
      simp [Nat.pow_succ, ← Nat.mul_assoc] at hmod
      exact False.elim (hb hmod.symm)
    | succ j =>
      simp only [Nat.pow_succ, ← Nat.mul_assoc] at h
      obtain ⟨hab, hij⟩ := ih (Nat.eq_of_mul_eq_mul_right (by decide : 0 < 10) h)
      exact ⟨hab, congrArg Nat.succ hij⟩

/-- The three internal divisors, then one group for each of the four suffixes. -/
private def divisorGroups (t : Nat) : List Nat :=
  coreValues ++ suffixValues.flatMap fun a => (List.range (t + 1)).map fun j => a * 10 ^ j

private theorem mem_divisorGroups {t d : Nat} :
    d ∈ divisorGroups t ↔
      d ∈ coreValues ∨ ∃ a ∈ suffixValues, ∃ j, j ≤ t ∧ d = a * 10 ^ j := by
  simp [divisorGroups, List.mem_map, Nat.lt_succ_iff, eq_comm]

private theorem divisorGroups_nodup (t : Nat) : (divisorGroups t).Nodup := by
  have hs : ∀ a ∈ suffixValues, a % 10 ≠ 0 := by
    simp only [suffixValues, List.mem_cons, List.not_mem_nil, or_false]
    rintro a (rfl | rfl | rfl | rfl) <;> decide
  have hc : ∀ a ∈ coreValues, a % 10 ≠ 0 ∧ a ∉ suffixValues := by
    simp only [coreValues, List.mem_cons, List.not_mem_nil, or_false]
    rintro a (rfl | rfl | rfl) <;> decide
  rw [divisorGroups, List.nodup_append]
  refine ⟨by decide, List.pairwise_flatMap.mpr ⟨?_, ?_⟩, ?_⟩
  · intro a ha
    rw [List.pairwise_map]
    exact (List.nodup_range (n := t + 1)).imp
      (fun hne he => hne (decimal_scale_inj (hs a ha) (hs a ha) he).2)
  · apply (by decide : suffixValues.Nodup).imp_of_mem
    intro a b ha hb hab x hx y hy hxy
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hy
    exact hab (decimal_scale_inj (hs a ha) (hs b hb) hxy).1
  · intro a ha b hb he
    obtain ⟨p, hp, hi⟩ := List.mem_flatMap.mp hb
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hi
    have he' : a * 10 ^ 0 = p * 10 ^ j := by simpa using he
    have hap := (decimal_scale_inj (hc a ha).1 (hs p hp) he').1
    exact (hc a ha).2 (hap ▸ hp)

/-- The number of substring divisors of `1125` followed by at least two zeros. -/
theorem count_1125_mul_pow (t : Nat) (ht : 2 ≤ t) :
    count (1125 * 10 ^ t) = 4 * t + 7 := by
  unfold count
  have hnd : (substringDivisors (1125 * 10 ^ t)).Nodup := eraseDups_nodup _
  have hperm : (substringDivisors (1125 * 10 ^ t)).Perm (divisorGroups t) := by
    apply List.perm_iff_count.mpr
    intro d
    rw [hnd.count, (divisorGroups_nodup t).count]
    simp only [mem_divisors_1125 ht, mem_divisorGroups]
  rw [hperm.length_eq]
  simp [divisorGroups, coreValues, suffixValues]
  omega

#print axioms count_1125_mul_pow
#print axioms proposed_divisors_at_three
#print axioms proposed_count_at_three
#print axioms conjecture_false
#print axioms index_twenty_witness
#print axioms smaller_seed_witnesses

end OEIS.A155005
