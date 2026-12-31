import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Powerset
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith

/-!
# A275972: strict knapsack partitions

`count_eq_search` proves the bit-mask enumeration correct for every size and total.
`five_through_81` and `a_through_81` verify both tables directly in the kernel.
`through_80` proves the original comparison for 0 ≤ n ≤ 80.

For arbitrary even n, `five_neighbors` assumes the quartic estimate from
@sashaMSU's reduction. The proof of that estimate in A275972/README.md uses
Ehrhart reciprocity and exact Python arithmetic. It is external to Lean.
@Value-DD previously reported both five-part thresholds in note 609438.

* https://oeis.org/A275972
* https://oeis.org/A275972/b275972.txt
* https://lefttosolve.com/p/oeis-a275972.R1.H3.R1.H1
* https://github.com/lefttosolve2/open-math-agents/pull/340357
-/

namespace A275972

def Good (s : Finset ℕ) : Prop :=
  ∀ A ∈ s.powerset, ∀ B ∈ s.powerset, A.sum id = B.sum id → A = B

/-- Bit i marks the presence of a subset of sum i, including the empty subset. -/
def Encodes (s : Finset ℕ) (b : ℕ) : Prop :=
  ∀ i : ℕ, b.testBit i = true ↔ ∃ A ⊆ s, A.sum id = i

theorem good_empty : Good ∅ := by simp [Good]

theorem enc_empty : Encodes ∅ 1 := by
  intro i
  rw [Nat.testBit_one_eq_true_iff_self_eq_zero, eq_comm]
  simp

theorem Good.subset {s t : Finset ℕ} (h : Good s) (ht : t ⊆ s) : Good t := by
  intro A hA B hB
  exact h A (Finset.powerset_mono.mpr ht hA) B (Finset.powerset_mono.mpr ht hB)

theorem Good.width {s : Finset ℕ} (h : Good s) : 2 ^ s.card ≤ s.sum id + 1 := by
  rw [← Finset.card_powerset, ← Finset.card_range (s.sum id + 1)]
  apply Finset.card_le_card_of_injOn (fun A => A.sum id) _ (fun A hA B hB => h A hA B hB)
  intro A hA
  apply Finset.mem_range.mpr
  have he := Finset.sum_sdiff (f := id) (Finset.mem_powerset.mp hA)
  exact Nat.lt_succ_of_le (he ▸ Nat.le_add_left _ _)

private theorem shifted {s : Finset ℕ} {b x i : ℕ} (enc : Encodes s b) :
    (b <<< x).testBit i = true ↔ ∃ A ⊆ s, x + A.sum id = i := by
  rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq, enc]
  constructor
  · rintro ⟨hi, A, hA, ha⟩
    exact ⟨A, hA, by omega⟩
  · rintro ⟨A, hA, rfl⟩
    exact ⟨by omega, A, hA, by omega⟩

theorem enc_insert {s : Finset ℕ} {b x : ℕ} (enc : Encodes s b) (hx : x ∉ s) :
    Encodes (insert x s) (b ||| (b <<< x)) := by
  intro i
  rw [Nat.testBit_or, Bool.or_eq_true, enc, shifted enc]
  constructor
  · rintro (⟨A, hA, ha⟩ | ⟨A, hA, ha⟩)
    · exact ⟨A, hA.trans (Finset.subset_insert _ _), ha⟩
    · exact ⟨insert x A, Finset.insert_subset_insert _ hA, by
        rw [Finset.sum_insert (mt (@hA x) hx)]; exact ha⟩
  · rintro ⟨A, hA, ha⟩
    have h := Finset.mem_powerset.mpr hA
    rw [Finset.powerset_insert, Finset.mem_union, Finset.mem_image] at h
    rcases h with hA | ⟨B, hB, rfl⟩
    · exact Or.inl ⟨A, Finset.mem_powerset.mp hA, ha⟩
    · have hs := Finset.mem_powerset.mp hB
      rw [Finset.sum_insert (mt (@hs x) hx)] at ha
      exact Or.inr ⟨B, hs, ha⟩

/-- A new collision can only be between an old sum and an old sum shifted by x. -/
theorem good_insert {s : Finset ℕ} {b x : ℕ} (enc : Encodes s b) (hx : x ∉ s) :
    Good (insert x s) ↔ Good s ∧ b &&& (b <<< x) = 0 := by
  have fresh {A : Finset ℕ} (ha : A ∈ s.powerset) : x ∉ A :=
    fun h => hx (Finset.mem_powerset.mp ha h)
  constructor
  · intro h
    refine ⟨h.subset (Finset.subset_insert _ _), Nat.eq_of_testBit_eq ?_⟩
    intro i
    rw [Nat.zero_testBit, Bool.eq_false_iff, ne_eq, Nat.testBit_and, Bool.and_eq_true, enc, shifted enc]
    rintro ⟨⟨A, hA, ha⟩, B, hB, hb⟩
    have e := h A (Finset.mem_powerset.mpr (hA.trans (Finset.subset_insert _ _)))
      (insert x B) (Finset.mem_powerset.mpr (Finset.insert_subset_insert _ hB))
      (by rw [Finset.sum_insert (mt (@hB x) hx)]; exact ha.trans hb.symm)
    exact hx (hA (e.symm ▸ Finset.mem_insert_self x B))
  · rintro ⟨h, hz⟩
    have sep {A B : Finset ℕ} (ha : A ∈ s.powerset) (hb : B ∈ s.powerset) :
        A.sum id ≠ (insert x B).sum id := by
      rw [Finset.sum_insert (fresh hb)]
      intro e
      have he := congrArg (fun t : ℕ => t.testBit (A.sum id)) hz
      change (b &&& (b <<< x)).testBit (A.sum id) = Nat.testBit 0 (A.sum id) at he
      rw [Nat.testBit_and, Nat.zero_testBit, Bool.eq_false_iff, ne_eq, Bool.and_eq_true,
        enc, shifted enc] at he
      exact he ⟨⟨A, Finset.mem_powerset.mp ha, rfl⟩, B, Finset.mem_powerset.mp hb, e.symm⟩
    intro A hA B hB he
    rw [Finset.powerset_insert, Finset.mem_union, Finset.mem_image] at hA hB
    rcases hA with hA | ⟨C, hC, rfl⟩ <;> rcases hB with hB | ⟨D, hD, rfl⟩
    · exact h A hA B hB he
    · exact (sep hA hD he).elim
    · exact (sep hB hC he.symm).elim
    · rw [Finset.sum_insert (fresh hC), Finset.sum_insert (fresh hD)] at he
      exact congrArg (insert x) (h C hC D hD (Nat.add_left_cancel he))


open Finset

instance (s : Finset ℕ) : Decidable (Good s) := by unfold Good; infer_instance

def parts (n : ℕ) : Finset (Finset ℕ) :=
  (Icc 1 n).powerset.filter fun s => s.sum id = n ∧ Good s

def a (n : ℕ) := (parts n).card

def D (k n : ℕ) := ((parts n).filter fun s => s.card = k).card

/-- Complete a chosen prefix s by k larger parts, each ≥ lo, with remaining total n. -/
private def ways (s : Finset ℕ) (k n lo : ℕ) : Finset (Finset ℕ) :=
  (Icc lo n).powerset.filter fun t => t.card = k ∧ t.sum id = n ∧ Good (s ∪ t)

private theorem mem_ways {s t : Finset ℕ} {k n lo : ℕ} :
    t ∈ ways s k n lo ↔
    (∀ x ∈ t, lo ≤ x) ∧ t.card = k ∧ t.sum id = n ∧ Good (s ∪ t) := by
  rw [ways, mem_filter, mem_powerset]
  constructor
  · rintro ⟨h, ht⟩
    exact ⟨fun _ hx => (mem_Icc.mp (h hx)).1, ht⟩
  · rintro ⟨h, hk, rfl, hg⟩
    refine ⟨fun x hx => mem_Icc.mpr ⟨h x hx, ?_⟩, hk, rfl, hg⟩
    exact single_le_sum (f := id) (fun y _ => Nat.zero_le y) hx

/-- Split completions according to whether they contain the smallest candidate. -/
private theorem ways_step (s : Finset ℕ) (k n lo : ℕ) (hle : lo ≤ n) :
    (ways s (k+1) n lo).card =
    (ways (insert lo s) k (n-lo) (lo+1)).card + (ways s (k+1) n (lo+1)).card := by
  rw [← card_filter_add_card_filter_not (s := ways s (k+1) n lo) (fun t => lo ∈ t)]
  congr 1
  · apply card_nbij' (fun t => t.erase lo) (insert lo)
    · intro t ht
      obtain ⟨ht', hx⟩ := mem_filter.mp ht
      obtain ⟨hlo, hk, hn, hg⟩ := mem_ways.mp ht'
      rw [mem_coe, mem_ways]
      refine ⟨?_, by rw [card_erase_of_mem hx, hk]; omega, ?_, ?_⟩
      · intro x hx'
        obtain ⟨hne, hm⟩ := mem_erase.mp hx'
        exact lt_of_le_of_ne (hlo x hm) (Ne.symm hne)
      · have := t.sum_erase_add id hx
        change (t.erase lo).sum id + lo = t.sum id at this
        change (t.erase lo).sum id = n - lo
        omega
      · rwa [insert_union, ← union_insert, insert_erase hx]
    · intro t ht
      obtain ⟨hlo, hk, hn, hg⟩ := mem_ways.mp ht
      have hl : lo ∉ t := fun hm => (Nat.lt_irrefl lo) (hlo lo hm)
      refine mem_filter.mpr ⟨mem_ways.mpr ⟨?_, ?_, ?_, ?_⟩, mem_insert_self _ _⟩
      · intro x hx
        rcases mem_insert.mp hx with rfl | hm
        · exact le_rfl
        · exact Nat.le_of_succ_le (hlo x hm)
      · rw [card_insert_of_notMem hl, hk]
      · rw [sum_insert hl, hn, id_eq]; omega
      · rwa [union_insert, ← insert_union]
    · exact fun _ ht => insert_erase (mem_filter.mp ht).2
    · intro t ht
      have hlo := (mem_ways.mp ht).1
      exact erase_insert (fun hm => (Nat.lt_irrefl lo) (hlo lo hm))
  · apply congrArg Finset.card
    ext t
    simp only [mem_filter, mem_ways]
    constructor
    · rintro ⟨⟨hlo, h⟩, hnot⟩
      refine ⟨?_, h⟩
      intro x hx
      exact lt_of_le_of_ne (hlo x hx) (fun he => hnot (he.symm ▸ hx))
    · rintro ⟨hlo, h⟩
      exact ⟨⟨fun x hx => Nat.le_of_succ_le (hlo x hx), h⟩, fun hm => (Nat.lt_irrefl lo) (hlo lo hm)⟩

private theorem ways_large {s : Finset ℕ} {k n lo : ℕ} (h : n < lo * k) :
    ways s k n lo = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro t ht
  obtain ⟨hlo, rfl, rfl, _⟩ := mem_ways.mp ht
  have hh : ∑ _ ∈ t, lo ≤ t.sum id := sum_le_sum hlo
  rw [sum_const_nat (fun _ _ => rfl), Nat.mul_comm] at hh
  exact h.not_ge hh

/-- Sum f on a block of consecutive candidates without constructing a list. -/
def block (f : ℕ → ℕ) (lo : ℕ) : ℕ → ℕ
  | 0 => 0
  | d + 1 => f lo + block f (lo+1) d

/-- Remaining cardinality, remaining sum, minimum next part and occupied sums.
    With one part left, the sum forces the choice. -/
def search : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, n, _, _ => if n = 0 then 1 else 0
  | 1, n, lo, b => if lo ≤ n ∧ b &&& (b <<< n) = 0 then 1 else 0
  | k+2, n, lo, b =>
    block (fun x => if b &&& (b <<< x) = 0 then
      search (k+1) (n-x) (x+1) (b ||| (b <<< x)) else 0) lo (n/(k+2)+1-lo)

private theorem search_eq (k n lo b : ℕ) (s : Finset ℕ)
    (hp : ∀ y ∈ s, y < lo) (hg : Good s) (enc : Encodes s b) :
    search k n lo b = (ways s k n lo).card := by
  induction k generalizing n lo b s with
  | zero =>
    rw [search]
    split
    · rename_i hn
      subst n
      have he : ways s 0 0 lo = {∅} := by
        ext t
        by_cases h : t = ∅
        · simp [mem_ways, h, hg]
        · simp [mem_ways, h]
      rw [he, card_singleton]
    · symm; rw [card_eq_zero]
      apply eq_empty_iff_forall_notMem.mpr
      intro t ht
      obtain ⟨_, hk, hn, _⟩ := mem_ways.mp ht
      rw [card_eq_zero.mp hk, sum_empty] at hn
      omega
  | succ k ih =>
    cases k with
    | zero =>
      rw [search]
      have hs : {n} ∈ ways s 1 n lo ↔ lo ≤ n ∧ b &&& (b <<< n) = 0 := by
        simp only [mem_ways, mem_singleton, forall_eq, card_singleton,
          sum_singleton, id_eq, union_singleton, true_and]
        apply and_congr_right
        intro h
        rw [good_insert enc (fun hm => (hp n hm).not_ge h), and_iff_right hg]
      have hu : ∀ t ∈ ways s 1 n lo, t = {n} := by
        intro t ht
        obtain ⟨_, hk, hn, _⟩ := mem_ways.mp ht
        obtain ⟨x, rfl⟩ := card_eq_one.mp hk
        simp at hn
        rw [hn]
      split
      · rename_i h
        exact (card_eq_one.mpr ⟨{n}, eq_singleton_iff_unique_mem.mpr ⟨hs.mpr h, hu⟩⟩).symm
      · rename_i h
        exact (card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr
          (fun t ht => h (hs.mp (hu t ht ▸ ht))))).symm
    | succ k =>
      rw [search]
      generalize hlen : n / (k+2) + 1 - lo = len
      induction len generalizing lo with
      | zero =>
        have hl : n / (k+2) < lo := by omega
        rw [ways_large ((Nat.div_lt_iff_lt_mul (by omega)).mp hl), card_empty, block]
      | succ d hd =>
        have hlo : lo ≤ n / (k+2) := by omega
        have hx : lo ∉ s := fun h => (Nat.lt_irrefl lo) (hp lo h)
        rw [block, ways_step s (k+1) n lo (hlo.trans (Nat.div_le_self _ _)),
          hd (lo+1) (fun y hy => Nat.lt_succ_of_lt (hp y hy)) (by omega)]
        congr 1
        split
        · rename_i h
          exact ih _ _ _ _ (by simp; exact fun y hy => Nat.lt_succ_of_lt (hp y hy))
            ((good_insert enc hx).mpr ⟨hg, h⟩) (enc_insert enc hx)
        · rename_i h
          symm; rw [card_eq_zero]
          apply eq_empty_iff_forall_notMem.mpr
          intro t ht
          have hi := (mem_ways.mp ht).2.2.2.subset (subset_union_left (s₁ := insert lo s) (s₂ := t))
          exact h ((good_insert enc hx).mp hi).2

/-- The initial bit mask 1 represents the sole subset sum of the empty prefix. -/
theorem count_eq_search (k n : ℕ) : D k n = search k n 1 1 := by
  rw [search_eq k n 1 1 ∅ (by simp) good_empty enc_empty]
  unfold D
  apply congrArg Finset.card
  ext t
  simp only [parts, ways, mem_filter, empty_union]
  exact ⟨fun h => ⟨h.1.1, h.2, h.1.2⟩, fun h => ⟨⟨h.1, h.2.2⟩, h.2.1⟩⟩

/-- The initial segment in Left to Solve R1.H3.R1.H1 plus the next odd total. -/
def initial : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 3, 2, 7, 5, 11, 8, 22, 17, 34, 23, 57, 40, 79,
      57, 118, 87, 165, 114, 227, 166, 292, 210, 375, 299, 499, 367, 617, 474, 765, 580,
      975, 754, 1124, 887, 1386, 1112, 1681, 1292, 1962, 1623, 2305, 1841, 2718, 2234,
      3141, 2542, 3632, 2999, 4257]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem five_through_81 (n : ℕ) (hn : n ≤ 81) : D 5 n = initial.getD n 0 := by
  rw [count_eq_search]
  interval_cases n <;> decide +kernel

/-- The second, infinite branch of Left to Solve oeis-a275972.R1.H3.R1.H1.
    This estimate is an explicit hypothesis in the all-n theorem below. -/
def Estimate (n : ℕ) : Prop :=
  let x := (n : ℤ) - 81
  let p := if n % 2 = 0 then
      2*x^4 + 443*x^3 + 36700*x^2 + 1350000*x + 18600000
    else
      2*x^4 + 478*x^3 + 42400*x^2 + 1660000*x + 24100000
  |5760 * (D 5 n : ℤ) - p| ≤ 400*x^2 + 50000*x + 1800000

private theorem above (bound : ∀ m, 81 ≤ m → Estimate m)
    (n : ℕ) (hn : 82 ≤ n) (he : n % 2 = 0) :
    D 5 n < D 5 (n-1) ∧ D 5 n < D 5 (n+1) := by
  have h₀ := bound n (by omega)
  have h₁ := bound (n-1) (by omega)
  have h₂ := bound (n+1) (by omega)
  have hm : (n-1) % 2 = 1 := by omega
  have hp : (n+1) % 2 = 1 := by omega
  simp only [Estimate, he, hm, hp, ite_true, one_ne_zero, ite_false, abs_le,
    Nat.cast_sub (show 1 ≤ n by omega), Nat.cast_add, Nat.cast_one] at h₀ h₁ h₂
  have hx : (0 : ℤ) ≤ n - 82 := by omega
  have l : (D 5 n : ℤ) < D 5 (n-1) := by
    linarith only [h₁.1, h₀.2, hx, pow_nonneg hx 2, pow_nonneg hx 3]
  have r : (D 5 n : ℤ) < D 5 (n+1) := by
    linarith only [h₂.1, h₀.2, hx, pow_nonneg hx 2, pow_nonneg hx 3]
  omega

/-- Both comparisons and their exact strictness thresholds, assuming the quartic bound. -/
theorem five_neighbors (bound : ∀ m, 81 ≤ m → Estimate m)
    (n : ℕ) (he : Even n) :
    D 5 n ≤ D 5 (n-1) ∧ D 5 n ≤ D 5 (n+1) ∧
    (D 5 n < D 5 (n-1) ↔ 34 ≤ n) ∧ (D 5 n < D 5 (n+1) ↔ 30 ≤ n) := by
  rw [Nat.even_iff] at he
  by_cases hn : n ≤ 80
  · rw [five_through_81 _ (by omega), five_through_81 _ (by omega),
      five_through_81 _ (by omega)]
    have ht : ∀ i : Fin 81, i.val % 2 = 0 →
        let d := fun j => initial.getD j 0
        d i.val ≤ d (i.val-1) ∧ d i.val ≤ d (i.val+1) ∧
        (d i.val < d (i.val-1) ↔ 34 ≤ i.val) ∧
        (d i.val < d (i.val+1) ↔ 30 ≤ i.val) := by decide +kernel
    exact ht ⟨n, by omega⟩ he
  · obtain ⟨hl, hr⟩ := above bound n (by omega) he
    omega

/-- No k-element set can fit if its 2^k subset sums outnumber the integers from 0 to n. -/
theorem parts_by_size (n k : ℕ) (h : n + 1 < 2^k) :
    a n = ∑ j ∈ range k, D j n := by
  apply card_eq_sum_card_fiberwise (s := parts n) (t := range k) (f := Finset.card)
  intro s hs
  obtain ⟨he, hg⟩ := (mem_filter.mp hs).2
  apply mem_range.mpr
  by_contra! hn
  have hp := Nat.pow_le_pow_right (show 0 < 2 by decide) hn
  have hw := hg.width
  omega

private def total (n : ℕ) :=
  search 0 n 1 1 + search 1 n 1 1 + search 2 n 1 1 + search 3 n 1 1 +
  search 4 n 1 1 + initial.getD n 0 + (if n < 63 then 0 else search 6 n 1 1)

private theorem total_eq (n : ℕ) (hn : n ≤ 81) : a n = total n := by
  unfold total
  split
  · rw [parts_by_size n 6 (by omega)]
    simp only [sum_range_succ, sum_range_zero, zero_add, add_zero,
      five_through_81 n hn]
    simp only [count_eq_search]
  · rw [parts_by_size n 7 (by omega)]
    simp only [sum_range_succ, sum_range_zero, zero_add,
      five_through_81 n hn]
    simp only [count_eq_search]

/-- Initial totals, checked by computation from the definition, including the empty set. -/
def totals : List ℕ :=
  [1, 1, 1, 2, 2, 3, 3, 5, 5, 8, 7, 11, 11, 15, 14, 21, 20, 28, 26, 38, 35, 51, 45, 65, 61, 82,
   74, 108, 97, 130, 116, 161, 148, 201, 176, 238, 224, 288, 258, 354, 317, 416, 373, 501, 453,
   596, 525, 705, 638, 833, 727, 993, 876, 1148, 1007, 1336, 1199, 1583, 1366, 1816, 1607, 2096,
   1821, 2457, 2143, 2750, 2417, 3179, 2806, 3660, 3135, 4124, 3676, 4670, 4061, 5320, 4682,
   5965, 5203, 6721, 5915, 7637]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem a_through_81 (n : ℕ) (hn : n ≤ 81) : a n = totals.getD n 0 := by
  rw [total_eq n hn]
  interval_cases n <;> decide +kernel

/-- The original conjecture, with no restriction on the number of parts, up to n = 80. -/
theorem through_80 (n : ℕ) (hn : n ≤ 80) :
    a n < a (n+1) ↔ Even n ∧ 0 < n := by
  rw [a_through_81 _ (by omega), a_through_81 _ (by omega), Nat.even_iff]
  have h : ∀ i : Fin 81, totals.getD i.val 0 < totals.getD (i.val+1) 0 ↔
      i.val % 2 = 0 ∧ 0 < i.val := by decide +kernel
  exact h ⟨n, by omega⟩

#print axioms enc_insert
#print axioms good_insert
#print axioms Good.width
#print axioms count_eq_search
#print axioms five_through_81
#print axioms five_neighbors
#print axioms parts_by_size
#print axioms a_through_81
#print axioms through_80

end A275972
