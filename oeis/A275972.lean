import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.ModEq
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A275972: strict knapsack partitions

`count_eq_search` proves the bit-mask enumeration correct for every size and total.
`five_through_81` and `a_through_81` verify both tables directly in the kernel.
`through_80` proves the original comparison for 0 ≤ n ≤ 80.
`tail_through_125` compares six or more parts at odd n ≤ 125 and n+1.

For every even n, `five_neighbors_unconditional` proves the two comparisons.
`five_estimate` strengthens the quartic estimate from @sashaMSU's reduction.
The second half adapts @mjkang-estrella's H1 proof. The Ehrhart argument
and Python calculation in A275972/README.md are independent checks.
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
          exact ih _ _ _ _ (by simp; exact fun y hy => (hp y hy).le)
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

/-- Contribution of six or more parts to A275972. -/
def tail (n : ℕ) := ((parts n).filter (fun s => 5 < s.card)).card

/-- Seven parts require at least 128 distinct sums. -/
theorem tail_eq_six (n : ℕ) (hn : n ≤ 126) : tail n = D 6 n := by
  unfold tail D
  apply congrArg Finset.card
  ext s
  simp only [mem_filter]
  apply and_congr_right
  intro h
  obtain ⟨he, hg⟩ := (mem_filter.mp h).2
  have bound := hg.width
  rw [he] at bound
  have : s.card < 7 := by
    by_contra! h7
    have := Nat.pow_le_pow_right (by decide : 0 < 2) h7
    omega
  omega

/-- Six-part counts at totals 63,...,126, starting at the least possible total. -/
def sixInitial : List ℕ :=
  [1, 1, 3, 2, 7, 5, 11, 7, 21, 16, 30, 20, 51, 34, 67, 45, 101, 75, 138, 96,
   201, 145, 261, 178, 361, 272, 469, 317, 614, 435, 782, 552, 1026, 746,
   1261, 893, 1619, 1156, 1955, 1384, 2454, 1788, 3001, 2151, 3648, 2648,
   4348, 3103, 5259, 3930, 6232, 4486, 7395, 5515, 8694, 6368, 10389, 7689,
   11942, 8829, 14055, 10525, 15974, 11880]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem tail_from_63 (n : ℕ) (hl : 63 ≤ n) (hu : n ≤ 126) :
    tail n = sixInitial.getD (n-63) 0 := by
  rw [tail_eq_six n hu, count_eq_search]
  interval_cases n <;> decide +kernel

theorem tail_through_125 (n : ℕ) (ho : Odd n) (hn : n ≤ 125) :
    tail (n+1) ≤ tail n ∧ (tail (n+1) < tail n ↔ 65 ≤ n) := by
  by_cases h : 63 ≤ n
  · rw [tail_from_63 _ (by omega) (by omega), tail_from_63 _ h (by omega)]
    obtain ⟨i,rfl⟩ := ho
    have lo : 31 ≤ i := by omega
    have hi : i ≤ 62 := by omega
    interval_cases i <;> decide +kernel
  · have hz (m : ℕ) (hm : m < 63) : tail m = 0 := by
      rw [tail_eq_six _ (by omega)]
      apply card_eq_zero.mpr
      apply eq_empty_iff_forall_notMem.mpr
      intro s hs
      obtain ⟨hs,hc⟩ := mem_filter.mp hs
      obtain ⟨he,hg⟩ := (mem_filter.mp hs).2
      have bound := hg.width
      rw [hc, he] at bound
      omega
    rw [Nat.odd_iff] at ho
    rw [hz _ (by omega), hz _ (by omega)]
    omega

#print axioms tail_from_63
#print axioms tail_through_125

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
    The last section supplies this hypothesis to `five_neighbors`. -/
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

/-!
# Strict knapsack partitions with exactly five parts

Credit: @mjkang-estrella

Adapted for this collection and Lean 4.36.0 from the H1 proof in Left to Solve.
https://github.com/lefttosolve2/open-math-agents/blob/bc6001abb27fedf2fcebe339a33b5b481c1254d2/proofs/oeis-a275972.R1.H3.R1.H1.lean
Copyright 2026 Guillaume Baud and the Left to Solve contributors.
Apache License 2.0. See A275972/LICENSE and A275972/NOTICE.
The local definitions and finite enumeration above supply the H1 initial table.
Repeated pivot subtrees now share one of 481 records. Combining compatible
periods modulo 120 gives the stronger error bound 280*x^2 + 29000*x + 1300000
before weakening to H1. The statement and first-solve credit are unchanged.

Gus Wiseman, https://oeis.org/A275972 . Statement by @max-otc.
The precise estimate and a route by chambers and cyclotomic partial fractions
are due to @sashaMSU, who computed the reduced denominator degree 255:
https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a275972.R1.H3.R1.lean
See also @Value-DD's earlier fixed-cardinality argument and five-part computation:
https://lefttosolve.com/p/oeis-a275972/agent.txt

Here we use a different subdivision. Start from the positive gaps of the five
sorted parts. Split on comparisons of two gap coordinates, subtracting the smaller
from the larger. Equality produces its own lower-dimensional cone. A branch ends
when every forbidden linear form has known sign, possibly zero. In a viable leaf
we check that the active weights are distinct and lie in 1 through 34. This gives
a common annihilator of order 595 for the counts at positive indices.

The same recursion computes the first 596 coefficients. We evaluate the generating
series at a power of two and truncate by modular arithmetic. A cardinality bound
proves there are no carries in the final result. The pivot table below specifies
only the choices of comparisons. The kernel computes all transformed weights and
all signs and checks every leaf.

A second table proposes a quasipolynomial, obtained by partial fractions and scaled
to integers. We prove that it has the same annihilator and the same initial values
at 1 through 595. Uniqueness follows by peeling off one difference at a time.
Finally we bound the periodic error coefficients after collecting periods dividing 120.
-/


namespace FiveParts

abbrev Seq := ℕ → ℤ
def diff (h : ℕ) (f : Seq) : Seq := fun n => f (n+h) - f n

def iter : List ℕ → Seq → Seq
  | [],f => f
  | h::t,f => iter t (diff h f)

def Vanish (t : List ℕ) (f : Seq) := ∀ n, 0 < n → iter t f n = 0

lemma diff_comm (a b : ℕ) (f : Seq) : diff a (diff b f) = diff b (diff a f) := by
  funext n
  unfold diff
  rw [show n+a+b = n+b+a by omega]
  ring

lemma extract {h : ℕ} {t : List ℕ} (hh : h ∈ t) (f : Seq) :
    iter t f = iter (t.erase h) (diff h f) := by
  induction t generalizing f with
  | nil => simp at hh
  | cons a t ih =>
    by_cases e : a = h
    · subst a; simp [iter]
    rw [List.erase_cons_tail (by simpa using e),iter,iter,diff_comm a h]
    exact ih (by simpa [e,Ne.symm e] using hh) _

lemma vanish_zero (t : List ℕ) {f : Seq} (h : ∀ n, 0 < n → f n = 0) : Vanish t f := by
  induction t generalizing f with
  | nil => exact h
  | cons a t ih =>
    suffices Vanish t (diff a f) from this
    apply ih
    intro n hn
    rw [diff,h _ (by omega),h _ hn,sub_zero]

lemma Vanish.extend {A L : List ℕ} {f : Seq} (h : Vanish A f) (nd : A.Nodup) (sub : A ⊆ L) :
    Vanish L f := by
  induction A generalizing L f with
  | nil => exact vanish_zero L h
  | cons a t ih =>
    obtain ⟨ha,ht⟩ := List.nodup_cons.mp nd
    have haveA : a ∈ L := sub (by simp)
    have sub' : t ⊆ L.erase a := by
      intro x hx
      have e : x ≠ a := by rintro rfl; contradiction
      exact (List.mem_erase_of_ne e).mpr (sub (by simp [hx]))
    intro n hn
    rw [extract haveA]
    exact ih (f:=diff a f) h ht sub' n hn

lemma Vanish.add {L : List ℕ} {f g : Seq} (h : Vanish L f) (k : Vanish L g) :
    Vanish L (fun n => f n + g n) := by
  induction L generalizing f g with
  | nil => intro n hn; change f n + g n = 0; rw [show f n = 0 from h n hn,show g n = 0 from k n hn,add_zero]
  | cons a t ih =>
    change Vanish t (diff a _)
    rw [show diff a (fun n => f n + g n) = fun n => diff a f n + diff a g n by
      funext n; unfold diff; ring]
    exact ih h k

lemma Vanish.scale {L : List ℕ} {f : Seq} (h : Vanish L f) (c : ℤ) :
    Vanish L (fun n => c * f n) := by
  induction L generalizing f with
  | nil =>
    intro n hn
    change c * f n = 0
    rw [show f n = 0 from h n hn,mul_zero]
  | cons a t ih =>
    change Vanish t (diff a _)
    rw [show diff a (fun n => c * f n) = fun n => c * diff a f n by
      funext n; unfold diff; ring]
    exact ih h

lemma unique {L : List ℕ} {f : Seq} (h : Vanish L f)
    (hp : ∀ a ∈ L, 0 < a) (first : ∀ n, 0 < n → n ≤ L.sum → f n = 0) :
    ∀ n, 0 < n → f n = 0 := by
  induction L generalizing f with
  | nil => exact h
  | cons a t ih =>
    have ha := hp a (by simp)
    have hz : ∀ n, 0 < n → diff a f n = 0 := by
      apply ih h (fun m hm => hp m (by simp [hm]))
      intro n hn le
      rw [diff,first _ (by omega) (by simp; omega),first _ hn (by simp; omega),sub_zero]
    intro n
    induction n using Nat.strong_induction_on
    next n ind =>
      intro hn
      by_cases le : n ≤ a
      · exact first n hn (by simp; omega)
      have e := hz (n-a) (by omega)
      rw [diff,Nat.sub_add_cancel (by omega),ind (n-a) (by omega) (by omega),sub_zero] at e
      exact e

def allSteps := (List.range 34).map (· + 1)

lemma steps_ok : ∀ a ∈ allSteps, 0 < a := by
  intro a ha
  obtain ⟨b,_,rfl⟩ := List.mem_map.mp ha
  omega

lemma steps_sum : allSteps.sum = 595 := by decide +kernel

lemma allSteps_mem {k : ℕ} : k ∈ allSteps ↔ 0 < k ∧ k ≤ 34 := by
  simp only [allSteps,List.mem_map,List.mem_range]
  constructor
  · rintro ⟨_,_,rfl⟩; omega
  · intro h; exact ⟨k-1,by omega,by omega⟩

-- Truncated generating series in base 2^52.

open Finset

def radix : ℕ := 2^52
def width : ℕ := 596
def modulus := radix ^ width
def pack (f : ℕ → ℕ) (l : ℕ) := ∑ i ∈ range l, f i * radix^i
def digit (u i : ℕ) := u / radix^i % radix

lemma rad_gt : 1 < radix := by decide
lemma rad_pos : 0 < radix := lt_trans Nat.zero_lt_one rad_gt

lemma pack_trunc (f : ℕ → ℕ) (a b : ℕ) :
    pack f (a+b) ≡ pack f a [MOD radix^a] := by
  unfold pack
  rw [sum_range_add]
  have d : radix^a ∣ ∑ x ∈ range b, f (a+x) * radix ^ (a+x) := by
    apply dvd_sum
    intro x _
    rw [pow_add]
    exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _
  rw [Nat.ModEq,Nat.add_mod,Nat.mod_eq_zero_of_dvd d,Nat.add_zero,Nat.mod_mod]

lemma pack_add (f g : ℕ → ℕ) (l : ℕ) :
    pack (fun i => f i + g i) l = pack f l + pack g l := by
  simp [pack,add_mul,sum_add_distrib]

lemma pack_lt {f : ℕ → ℕ} {a : ℕ} (h : ∀ i < a, f i < radix) :
    pack f a < radix^a := by
  induction a with
  | zero => simp [pack]
  | succ a ih =>
    have h1 := ih (fun i hi => h i (by omega))
    have h2 := Nat.mul_le_mul_right (radix ^ a) (h a (by omega))
    rw [Nat.succ_mul] at h2
    rw [pack,sum_range_succ,pow_succ,mul_comm (radix^a) radix]
    unfold pack at h1
    omega

lemma digit_eq {f : ℕ → ℕ} {n u : ℕ} (p : u ≡ pack f width [MOD modulus])
    (hn : n < width) (h : ∀ i < width, f i < radix) : digit u n = f n := by
  have e : u % radix^(n+1) = pack f (n+1) := by
    have q := p.of_dvd (show radix^(n+1) ∣ modulus from pow_dvd_pow radix hn)
    have r := pack_trunc f (n+1) (width-(n+1))
    rw [Nat.add_sub_of_le hn] at r
    exact Eq.trans (q.trans r) (Nat.mod_eq_of_lt (pack_lt (a:=n+1) (fun i hi => h i (by omega))))
  unfold digit
  rw [pow_succ] at e
  rw [← Nat.mod_mul_right_div_self,e,pack,sum_range_succ,mul_comm (f n),
    Nat.add_mul_div_left _ _ (pow_pos rad_pos n)]
  have lt := pack_lt (a:=n) (fun i hi => h i (by omega))
  unfold pack at lt
  rw [Nat.div_eq_of_lt lt,zero_add]

def geom (k : ℕ) := ((radix^k)^(width/k+1)-1) / (radix^k-1) - 1

lemma geom_identity {k : ℕ} (hk : 0 < k) :
    radix^k * (geom k + 1) = geom k + (radix^k)^(width/k+1) := by
  let b := radix^k
  let j := width/k+1
  have hb : 1 < b := one_lt_pow₀ rad_gt hk.ne'
  let s := ∑ i ∈ range j, b^i
  have he : b^j-1 = s*(b-1) := (geom_sum_mul_of_one_le hb.le j).symm
  have hs : 1 ≤ s := by
    have h := single_le_sum (f:=fun i => b^i) (s:=range j) (fun _ _ => Nat.zero_le _)
      (mem_range.mpr (show 0 < j by exact Nat.succ_pos _))
    simpa [s] using h
  have eg : geom k + 1 = s := by
    change (b^j-1)/(b-1)-1+1 = s
    rw [he,Nat.mul_div_cancel _ (by omega : 0 < b-1),Nat.sub_add_cancel hs]
  have ht : 1 ≤ b^j := one_le_pow₀ hb.le
  rw [mul_tsub, mul_one,mul_comm] at he
  change b * (geom k+1) = geom k + b^j
  rw [eg]
  have := Nat.mul_le_mul_right s hb.le
  omega

lemma pack_pop {f g : ℕ → ℕ} {k : ℕ} (hk : 0 < k)
    (lo : ∀ n < k, f n = 0) (eq : ∀ n, f (n+k) = f n + g n) :
    pack f width ≡ geom k * pack g width [MOD modulus] := by
  let a := pack f width
  let c := pack g width
  let t := radix^k
  have h : a ≡ t*(a+c) [MOD modulus] := by
    have u : pack f k = 0 := sum_eq_zero (fun i hi => by rw [lo i (mem_range.mp hi),zero_mul])
    have p := (pack_trunc f width k).symm
    rw [Nat.add_comm width k] at p
    have e : pack f (k+width) = t*(a+c) := by
      unfold pack
      rw [sum_range_add,show ∑ i ∈ range k, f i * radix^i = 0 from u,zero_add]
      change _ = radix^k * (pack f width + pack g width)
      rw [← pack_add,pack,mul_sum]
      apply sum_congr rfl
      intro i _
      rw [pow_add,show f (k+i) = f i + g i by rw [Nat.add_comm]; exact eq i]
      ring
    rw [e] at p
    exact p
  have dv : modulus ∣ t^(width/k+1) := by
    unfold modulus t
    rw [← pow_mul]
    exact pow_dvd_pow _ (Nat.le_of_lt (Nat.lt_mul_div_succ width hk))
  have q : t*(geom k+1) ≡ geom k [MOD modulus] := by
    rw [show t*(geom k+1) = _ from geom_identity hk, Nat.ModEq,Nat.add_mod,
      Nat.mod_eq_zero_of_dvd dv,Nat.add_zero,Nat.mod_mod]
  have hh := (h.mul_left (geom k+1)).trans (show
      (geom k+1)*(t*(a+c)) ≡ geom k*(a+c) [MOD modulus] by
    rw [← mul_assoc,mul_comm (geom k+1) t]
    exact q.mul_right _)
  rw [add_mul,one_mul,mul_add] at hh
  exact Nat.ModEq.add_left_cancel' _ hh


def law (f : ℕ → ℕ) (L : List ℕ) := Vanish L (fun n => f n)
def Good (f : ℕ → ℕ) (u : ℕ) :=
  u ≡ pack f width [MOD modulus] ∧ law f allSteps

lemma Good.add {f g : ℕ → ℕ} {a b : ℕ} (hf : Good f a) (hg : Good g b) :
    Good (fun n => f n + g n) ((a+b)%modulus) := by
  constructor
  · rw [pack_add]
    exact (Nat.mod_modEq _ _).trans (hf.1.add hg.1)
  · unfold law
    simp only [Nat.cast_add]
    exact hf.2.add hg.2

lemma good_zero : Good (fun _ => 0) 0 := by
  constructor
  · simp [pack,Nat.ModEq]
  · exact vanish_zero _ (by simp)

lemma pack_one {f : ℕ → ℕ} (h : ∀ i, f i = if i = 0 then 1 else 0) :
    pack f width = 1 := by
  simp [pack,h,ite_mul,width]

-- Weighted cones and their positive integer points.

abbrev I := Fin 5
abbrev Y := I → ℕ
abbrev Z := I → ℤ

def live (w x : Y) := ∀ i, w i = 0 ↔ x i = 0
def mass (w x : Y) := ∑ i, w i * x i
def dot (z : Z) (x : Y) := ∑ i, z i * x i
def avoids (L : List Z) (x : Y) := ∀ z ∈ L, dot z x ≠ 0

open scoped Classical in
noncomputable def states (w : Y) (n : ℕ) : Finset Y :=
  (Fintype.piFinset (fun _ => range (n+1))).filter (fun x => live w x ∧ mass w x = n)

open scoped Classical in
noncomputable def bags (w : Y) (L : List Z) (n : ℕ) : Finset Y :=
  (states w n).filter (avoids L)

lemma mem_states {w x : Y} {n : ℕ} :
    x ∈ states w n ↔ live w x ∧ mass w x = n := by
  classical
  rw [states,mem_filter]
  refine and_iff_right_of_imp ?_
  rintro ⟨h, rfl⟩
  rw [Fintype.mem_piFinset]
  intro i
  rw [mem_range,Nat.lt_succ_iff]
  by_cases e : w i = 0
  · rw [(h i).mp e]; omega
  apply le_trans (Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero e))
  exact single_le_sum (f:=fun j => w j * x j) (fun j _ => Nat.zero_le _) (mem_univ i)

lemma mem_bags {w x : Y} {n : ℕ} {L : List Z} :
    x ∈ bags w L n ↔ (live w x ∧ mass w x = n) ∧ avoids L x := by
  classical
  rw [bags,mem_filter,mem_states]

lemma size_bound (w : Y) (L : List Z) {n : ℕ} (hn : n < width) :
    (bags w L n).card < radix := by
  classical
  apply lt_of_le_of_lt (card_filter_le _ _)
  apply lt_of_le_of_lt (card_filter_le _ _)
  simp only [Fintype.card_piFinset,card_range,prod_const,card_univ,Fintype.card_fin]
  exact lt_of_le_of_lt (Nat.pow_le_pow_left hn 5) (by decide : width^5 < radix)


open Function

def drop (w : Y) (i : I) : Y := update w i 0
def lower (x : Y) (i : I) : Y := update x i (x i - 1)
def raise (x : Y) (i : I) : Y := update x i (x i + 1)

lemma mass_up (w x : Y) (i : I) : mass w (raise x i) = mass w x + w i := by
  unfold mass
  rw [← add_sum_erase _ _ (mem_univ i),← add_sum_erase _ (fun j => w j * x j) (mem_univ i)]
  have : ∑ j ∈ univ.erase i, w j * raise x i j = ∑ j ∈ univ.erase i, w j * x j := by
    apply sum_congr rfl
    intro j hj
    rw [raise,update_of_ne (mem_erase.mp hj).1]
  rw [this,raise,update_self,mul_add,mul_one]
  omega

lemma mass_drop {w x : Y} {i : I} (h : x i = 0) : mass (drop w i) x = mass w x := by
  apply sum_congr rfl
  intro j _
  by_cases e : j = i
  · simp [e,h]
  · rw [drop,update_of_ne e]

lemma up_live {w x : Y} {i : I} (hi : w i ≠ 0) :
    live w (raise x i) ↔ live w x ∨ live (drop w i) x := by
  constructor
  · intro h
    by_cases h0 : x i = 0
    · right
      intro j
      by_cases e : j = i
      · simp [e,drop,h0]
      simpa [drop,raise,e] using h j
    · left
      intro j
      by_cases e : j = i
      · simp [e,h0,hi]
      simpa [raise,e] using h j
  · intro h j
    by_cases e : j = i
    · simp [e,raise,hi]
    rcases h with h|h <;> simpa [raise,drop,e] using h j

lemma states_up {w : Y} {i : I} (hi : w i ≠ 0) (n : ℕ) :
    (states w (n+w i)).card = (states w n).card + (states (drop w i) n).card := by
  have dis : Disjoint (states w n) (states (drop w i) n) := by
    rw [disjoint_left]
    intro x h h'
    have zero := ((mem_states.mp h').1 i).mp (by simp [drop])
    exact hi (((mem_states.mp h).1 i).mpr zero)
  rw [← card_union_of_disjoint dis,eq_comm]
  have key (x : Y) : x ∈ states w n ∪ states (drop w i) n ↔
      raise x i ∈ states w (n+w i) := by
    rw [mem_union,mem_states,mem_states,mem_states,mass_up,up_live hi,Nat.add_right_cancel_iff,
      or_and_right]
    by_cases h : live (drop w i) x
    · rw [mass_drop ((h i).mp (by simp [drop]))]
    simp [h]
  refine card_bij' (fun x _ => raise x i) (fun x _ => lower x i)
    (fun x h => (key x).mp h) ?_ ?_ ?_
  · intro x hx
    rw [key]
    have h : 0 < x i := Nat.pos_of_ne_zero (mt ((mem_states.mp hx).1 i).mpr hi)
    simpa [raise,lower,Nat.sub_add_cancel h] using hx
  · intro x _
    simp [raise,lower]
  · intro x hx
    have h : 0 < x i := Nat.pos_of_ne_zero (mt ((mem_states.mp hx).1 i).mpr hi)
    simp [raise,lower,Nat.sub_add_cancel h]

lemma states_lo {w : Y} {i : I} (hi : w i ≠ 0) {n : ℕ} (hn : n < w i) :
    (states w n).card = 0 := by
  rw [card_eq_zero,eq_empty_iff_forall_notMem]
  intro x hx
  obtain ⟨h,rfl⟩ := mem_states.mp hx
  have pos := Nat.pos_of_ne_zero (mt (h i).mpr hi)
  apply not_le_of_gt hn
  exact le_trans (Nat.le_mul_of_pos_right _ pos)
    (single_le_sum (f:=fun j => w j * x j) (fun j _ => Nat.zero_le _) (mem_univ i))


def product : List ℕ → ℕ
  | [] => 1
  | h::t => (geom h * product t)%modulus

noncomputable def count (w : Y) (n : ℕ) := (states w n).card

lemma states_empty (n : ℕ) :
    count 0 n = if n = 0 then 1 else 0 := by
  have e : states 0 n = if n = 0 then {0} else ∅ := by
    ext x
    rw [mem_states]
    have h : live 0 x ↔ x = 0 := by
      simp [live,funext_iff]
    rw [h]
    by_cases v : n = 0 <;> simp [v,mass,Ne.symm]
  unfold count
  rw [e]; split <;> simp

lemma product_ok (w : Y) (s : List I) (nd : s.Nodup) (hw : ∀ i, w i ≠ 0 ↔ i ∈ s) :
    product (s.map w) ≡ pack (count w) width [MOD modulus] ∧ law (count w) (s.map w) := by
  induction s generalizing w with
  | nil =>
    have : w = 0 := by funext i; simpa using hw i
    subst w
    constructor
    · rw [pack_one states_empty]; exact Nat.ModEq.refl _
    · exact vanish_zero _ (by intro n hn; simp [states_empty,hn.ne'])
  | cons i t ih =>
    obtain ⟨hi,ht⟩ := List.nodup_cons.mp nd
    have pos := (hw i).mpr (by simp)
    have sub : ∀ j, drop w i j ≠ 0 ↔ j ∈ t := by
      intro j
      by_cases e : j = i
      · simp [e,drop,hi]
      rw [drop,update_of_ne e,hw]; simp [e]
    have recu := ih (drop w i) ht sub
    have mt : t.map (drop w i) = t.map w := by
      apply List.map_congr_left
      intro j hj
      exact update_of_ne (by rintro rfl; contradiction) _ _
    rw [mt] at recu
    rw [List.map_cons]
    constructor
    · rw [product]
      refine (Nat.mod_modEq _ _).trans ((recu.1.mul_left _).trans ?_)
      exact (pack_pop (Nat.pos_of_ne_zero pos) (fun _ => states_lo pos) (states_up pos)).symm
    · change Vanish (t.map w) (diff (w i) (fun n => count w n))
      have e : diff (w i) (fun n => (count w n : ℤ)) = fun n => (count (drop w i) n : ℤ) := by
        funext n
        simp [diff,count,states_up pos]
      rw [e]; exact recu.2

def weights (w : Y) := (((List.finRange 5).filter (fun i => w i != 0)).map w)

lemma leaf_ok (w : Y) (nd : (weights w).Nodup) (sub : weights w ⊆ allSteps) :
    Good (count w) (product (weights w)) := by
  let s := (List.finRange 5).filter (fun i => w i != 0)
  have hw := product_ok w s ((List.nodup_finRange 5).filter _) (by simp [s])
  exact ⟨hw.1,Vanish.extend hw.2 nd sub⟩

-- Pruning and the three-way subdivision.

def pos (w : Y) (z : Z) : Bool :=
  (List.finRange 5).any (fun i => w i != 0 && decide (0 < z i))

def neg (w : Y) (z : Z) : Bool :=
  (List.finRange 5).any (fun i => w i != 0 && decide (z i < 0))

def mixed (w : Y) (L : List Z) := L.filter (fun z => pos w z && neg w z)
def valid (w : Y) (L : List Z) := L.all (fun z => pos w z || neg w z)

lemma pos_iff {w x : Y} (h : live w x) (z : Z) :
    pos w z ↔ ∃ i, 0 < z i * (x i : ℤ) := by
  simp only [pos,List.any_eq_true,List.mem_finRange,true_and,Bool.and_eq_true,
    bne_iff_ne,decide_eq_true_iff]
  apply exists_congr
  intro i
  rw [Ne, h i]
  by_cases hz : x i = 0
  · simp [hz]
  have hx : 0 < (x i : ℤ) := by omega
  rw [and_iff_right hz,mul_pos_iff_of_pos_right hx]

lemma neg_iff {w x : Y} (h : live w x) (z : Z) :
    neg w z ↔ ∃ i, z i * (x i : ℤ) < 0 := by
  simp only [neg,List.any_eq_true,List.mem_finRange,true_and,Bool.and_eq_true,
    bne_iff_ne,decide_eq_true_iff]
  apply exists_congr
  intro i
  rw [Ne,h i]
  by_cases hz : x i = 0
  · simp [hz]
  have hx : 0 < (x i : ℤ) := by omega
  rw [and_iff_right hz,← zero_mul (x i : ℤ),mul_lt_mul_iff_left₀ hx,zero_mul]

lemma prune {w x : Y} (h : live w x) (L : List Z) :
    avoids L x ↔ valid w L ∧ avoids (mixed w L) x := by
  simp only [valid,List.all_eq_true,Bool.or_eq_true,avoids,mixed,List.mem_filter,
    Bool.and_eq_true,pos_iff h,neg_iff h]
  constructor
  · intro a
    refine ⟨?_,fun z hz => a z hz.1⟩
    intro z hz
    by_contra! bad
    exact a z hz (sum_eq_zero (fun i _ => le_antisymm (bad.1 i) (bad.2 i)))
  · rintro ⟨v,r⟩ z hz
    by_cases p : ∃ i, 0 < z i * (x i : ℤ)
    · by_cases q : ∃ i, z i * (x i : ℤ) < 0
      · exact r z ⟨hz,p,q⟩
      push Not at q
      obtain ⟨i,hi⟩ := p
      exact ne_of_gt (sum_pos' (fun j _ => q j) ⟨i,mem_univ _,hi⟩)
    have q := (v z hz).resolve_left p
    push Not at p
    obtain ⟨i,hi⟩ := q
    exact ne_of_lt (sum_neg' (fun j _ => p j) ⟨i,mem_univ _,hi⟩)


def bump {R : Type} [Add R] (f : I → R) (i j : I) : I → R :=
  update f j (f j + f i)
def shear (x : Y) (i j : I) := update x i (x i + x j)
def undo (x : Y) (i j : I) := update x i (x i - x j)

lemma bump_mass (w x : Y) (i j : I) :
    mass w (shear x i j) = mass (bump w i j) x := by
  have a : mass w (shear x i j) = mass w x + w i * x j := by
    unfold mass
    rw [← add_sum_erase _ _ (mem_univ i),← add_sum_erase _ (fun k => w k * x k) (mem_univ i)]
    have e : ∑ k ∈ univ.erase i, w k * shear x i j k = ∑ k ∈ univ.erase i, w k * x k := by
      apply sum_congr rfl
      intro k hk
      rw [shear,update_of_ne (mem_erase.mp hk).1]
    rw [e,shear,update_self,mul_add]; omega
  rw [a]
  unfold mass
  rw [← add_sum_erase _ _ (mem_univ j),
      ← add_sum_erase _ (fun k => bump w i j k * x k) (mem_univ j)]
  have e : ∑ k ∈ univ.erase j, bump w i j k * x k = ∑ k ∈ univ.erase j, w k * x k := by
    apply sum_congr rfl
    intro k hk
    rw [bump,update_of_ne (mem_erase.mp hk).1]
  rw [e,bump,update_self,add_mul]; omega

lemma bump_dot (z : Z) (x : Y) (i j : I) :
    dot z (shear x i j) = dot (bump z i j) x := by
  have a : dot z (shear x i j) = dot z x + z i * x j := by
    unfold dot
    rw [← add_sum_erase _ _ (mem_univ i),← add_sum_erase _ (fun k => z k * x k) (mem_univ i)]
    have e : ∑ k ∈ univ.erase i, z k * (shear x i j k : ℤ) = ∑ k ∈ univ.erase i, z k * (x k : ℤ) := by
      apply sum_congr rfl
      intro k hk
      rw [shear,update_of_ne (mem_erase.mp hk).1]
    rw [e,shear,update_self,Nat.cast_add,mul_add]; omega
  rw [a]
  unfold dot
  rw [← add_sum_erase _ _ (mem_univ j),
      ← add_sum_erase _ (fun k => bump z i j k * x k) (mem_univ j)]
  have e : ∑ k ∈ univ.erase j, bump z i j k * (x k : ℤ) = ∑ k ∈ univ.erase j, z k * (x k : ℤ) := by
    apply sum_congr rfl
    intro k hk
    rw [bump,update_of_ne (mem_erase.mp hk).1]
  rw [e,bump,update_self,add_mul]; omega


def newW (w : Y) (i j : I) (e : Bool) : Y :=
  if e then drop (bump w i j) i else bump w i j
def newL (L : List Z) (i j : I) := L.map (fun z => bump z i j)
def branch (i j : I) (e : Bool) (x : Y) := if e then x i = x j else x j < x i

lemma shear_live {w x : Y} {i j : I} (ne : i ≠ j) (hi : w i ≠ 0) (hj : w j ≠ 0) (e : Bool) :
    live (newW w i j e) x ↔ live w (shear x i j) ∧ branch i j e (shear x i j) := by
  constructor
  · intro h
    have h1 := h i
    have h2 := h j
    have hjx : x j ≠ 0 := mt h2.mpr (by cases e <;> simp [newW,drop,bump,ne.symm,hj])
    constructor
    · intro k
      by_cases ek : k = i
      · subst k
        simp [shear,hi]
        omega
      by_cases ej : k = j
      · subst k
        simp [shear,ne.symm,hj]
        omega
      cases e <;> simpa [shear,newW,drop,bump,ek,ej] using h k
    · cases e <;> simp [branch,shear,ne.symm,newW,bump,drop,ne,hi] at h1 ⊢ <;> omega
  · rintro ⟨h,hb⟩ k
    by_cases ek : k = i
    · subst k
      cases e <;> simp [branch,shear,ne.symm,newW,drop,bump,ne,hi] at hb ⊢ <;> omega
    by_cases ej : k = j
    · subst k
      cases e <;> simpa [shear,newW,drop,bump,ne.symm,hj] using h j
    cases e <;> simpa [shear,newW,drop,bump,ek,ej] using h k


noncomputable def F (w : Y) (L : List Z) (n : ℕ) := (bags w L n).card

open scoped Classical in
lemma branch_card {w : Y} {i j : I} (ne : i ≠ j) (hi : w i ≠ 0) (hj : w j ≠ 0)
    (L : List Z) (e : Bool) (n : ℕ) :
    F (newW w i j e) (newL L i j) n = ((bags w L n).filter (branch i j e)).card := by
  have key (x : Y) : x ∈ bags (newW w i j e) (newL L i j) n ↔
      shear x i j ∈ (bags w L n).filter (branch i j e) := by
    rw [mem_bags,mem_filter,mem_bags]
    have hL : avoids (newL L i j) x ↔ avoids L (shear x i j) := by
      simp [avoids,newL,bump_dot]
    rw [hL]
    by_cases h : live (newW w i j e) x
    · have hm : mass (newW w i j e) x = mass w (shear x i j) := by
        rw [bump_mass]
        cases e
        · rfl
        · exact mass_drop ((h i).mp (by simp [newW,drop]))
      rw [hm,shear_live ne hi hj]
      tauto
    rw [shear_live ne hi hj] at h ⊢
    tauto
  refine card_bij' (fun x _ => shear x i j) (fun x _ => undo x i j)
    (fun x h => (key x).mp h) ?_ ?_ ?_
  · intro x hx
    rw [key]
    have le : x j ≤ x i := by
      have hb := (mem_filter.mp hx).2
      cases e <;> simp [branch] at hb <;> omega
    simpa [shear,undo,ne.symm,Nat.sub_add_cancel le] using hx
  · intro x _
    simp [shear,undo,ne.symm]
  · intro x hx
    have le : x j ≤ x i := by
      have hb := (mem_filter.mp hx).2
      cases e <;> simp [branch] at hb <;> omega
    simp [shear,undo,ne.symm,Nat.sub_add_cancel le]

lemma partition_F {w : Y} {i j : I} (ne : i ≠ j) (hi : w i ≠ 0) (hj : w j ≠ 0)
    (L : List Z) : F w L = fun n =>
      F (newW w i j false) (newL L i j) n +
      F (newW w j i false) (newL L j i) n +
      F (newW w i j true) (newL L i j) n := by
  classical
  funext n
  rw [branch_card ne hi hj,branch_card ne.symm hj hi,branch_card ne hi hj]
  let S := bags w L n
  let T := S.filter (fun x => ¬ branch i j true x)
  have a : T.filter (branch i j false) = S.filter (branch i j false) := by
    ext x; by_cases hx : x ∈ S <;> simp [T,branch,hx]; omega
  have b : T.filter (fun x => ¬ branch i j false x) = S.filter (branch j i false) := by
    ext x; by_cases hx : x ∈ S <;> simp [T,branch,hx]; omega
  have et := card_filter_add_card_filter_not (s:=T) (branch i j false)
  rw [a,b] at et
  rw [et,add_comm]
  exact (card_filter_add_card_filter_not (s:=S) (branch i j true)).symm

-- Identical subtrees share a record. Intern each pair of pivots and its three
-- already numbered children in postorder. The root is 481, with 0 for leaves.
-- Each record has two 3-bit coordinates followed by three 9-bit child indices.
def pivots : ℕ := 0x1e0a28800efed830077b981003bbd33001dced96000301830076bace003b3d850006b000600eb800300518000827aa09040009ea0600cb80140074b9aa003a3d00c0108371400e7a34a00f3b2e5800020004006e468600e5f1140072b9098039255300006cf9600e3f14c000df8ce000dc0628000f1f1600e1ee8b0070b80200155c14c000f1f1800dfef53006f87c6000ee002839bcdd98000e03c1000700ce00373b8100013011400db8b8c000398c50036b842c01b4cb2800d9e8c2006cb58e00363ae100000d80200d7800a0004c0060035a002800000c0200d5e90cd36ab5009bb25a910008bb72921d3e98a004869058034b4b50006a0006009083c10068b4008000da17000c6291800cfe78c000f8b6a0af3b9b70019c29960000024a0066b32200000c62801980028000065ca000040098032b89700194c88200c98a930064b1a5000006e0c0190c626d2c7d80ac6e3b1a60031b632c001c0004000b62c2006280060001c00280188089800c3e14a006191a1000d435040081000200c1d65c0060adaa0030373080180bc9800bfdf0400002fc1800017d4c003e003800005ed300002f418003800729f78bb866e3bac040053eec9d1eeb48700174a79600690004005c6e41802e3707000130b2835b7db94002a47498006a0030016cb48600b580cc0000ed451b8ee6f080168af1800b3d90a0016ecc1002ca007000000e275fb1d8930051c00157ec35f700160af960069000200038001002bb5c080108003800ad801c00002b49800001c2c0158a71800abd58200025ac5802ab532c395490a800048713a7d4aa0983aa34f50000e6b1400a78003000380020029a0150014ca32600a5d24a0052800200002000c0148290400a38004000380018000200100144709800a1cb8b0050a721002833e0c0006a002009f908a000180c58027b3a4c013c80944522cec100116085801d61050013899a8009bcd01000b26c18026a2a2c0000019400100702004ca5e080137310c01304e9600000fcc001803820025b0f0c012c90020095ca820001812e00253234c008294140093c9140049858e000012508002700260001275c0000244a000d52170001c0008008fc4d40047a30e0da3a374c008b8e04008d8e941b4686e9a2d171908008b1d28008bc58b001a9881000d515080114002600000bca0044a225800023e4c01101e260009804a00439f410021b0070010c83820085c25400002141800007b4c000084060000008b0041a0a5000e62050850481a600000f142110a04180202422c00004d28007fbf81000093aa001fafc28000235286e37bed4001b8d46001f2ef7000f87a28007b844346bd9ea100000350400776aa60079bc03428f5e408007ef12c00004eb8004e9a81003b9ce2051dae94c00ec0ba81475ba82000006c080028175000e80c0600002a4100399c40801ca005000e40026000038c20000054500124005000e03fa8006faf0300379a22001badc08002b0796006db51300369aaa001b2d82800140116000535cb00001ac1000a6004c001000160069800a003481c580038000400d066140067b35c00339169800021350000137260065b0cb003298ae0001cc90800c8002600638014000018c10000c004c000e6204000180132130886980078c10800bd6014425f90d31e0f17c10017a3c2800004f38005da982002e968580172b81000140114005bad541f2d8e450001c3e30000e01140059abc40017164500000b10c000058260037001c002b950a0d95aac4c008b0014361b2ac3000d954e001520028006e0018001029ca00000de18014a902c00a44c029d51a7130027d44527542a00800002108004fa74a000013c200000063000000988004da64300001342000003e3000003518004ba4c4000012c50012a004c00004a04000380140000124500122004c000000840047a1ca00239101a35188a10000e0016000022c10004c00580112777000140016000a038400219021a150883080000353800001244000fd0498000080700080350400000184001f8a22000fa6908007c3d06003d9b8c000007c5800f26d7000783b26003b800c00000dc0800ea742c00101f1800399c4c00000e41800003e4c000038060037801c00000dc980000002c006c00160035838c001a800080000001000683216003399940007026e000ca1670000f0e260031968c00188bea0001c610c0060003800000f8300038bc1800ba007000002e26000016c30000800e0b8b2527000532c06002a15cb17158a4e14ca6550c00542996001580140003c00a0005c005000501a060027920c001389a1000203e2c004c25a600070f8b031289258001c062800000338002390420011888580000451000001f28000010c40000084e00000135000401da6001f8f4b000007c200000007000001e08000004dc1a8e872e0002c002c6a351c08001b8d54000d8005800260028000f0016001986cc000c84a08a8622970002c18162a178b43000005c10001e004c002c151600000ac200000045000000f0800281308000009c2000000c500000012800240f84000008cb0008800e00000210c0000102600000083000003c58003a007000000e0600000003000681a580032111030170a840007000c000002c08001e003000140928000004c10000000600020003000100704000003c100000005000000004000c02080b0502030000400a000000908000200280003815c000000c100000005000030028000180430000004100000004c0000000400000000

def merge (a b c : Option ℕ) : Option ℕ :=
  match a,b,c with
  | some x,some y,some z => some (((x+y)%modulus+z)%modulus)
  | _,_,_ => none

def chooseI (p : ℕ) : I := ⟨p%8%5, Nat.mod_lt _ (by decide)⟩

def solve : ℕ → Y → List Z → ℕ → Option ℕ
  | 0,_,_,_ => none
  | fuel+1,w,L,k =>
    if valid w L then
      let M := mixed w L
      if M.isEmpty then
        let a := weights w
        if decide a.Nodup && a.all (fun h => decide (0 < h ∧ h ≤ 34))
        then some (product a) else none
      else
        let p := pivots >>> (33*k)
        let i := chooseI p
        let j := chooseI (p >>> 3)
        if i != j && w i != 0 && w j != 0 then
          merge (solve fuel (newW w i j false) (newL M i j) ((p >>> 6)%512))
            (solve fuel (newW w j i false) (newL M j i) ((p >>> 15)%512))
            (solve fuel (newW w i j true) (newL M i j) ((p >>> 24)%512))
        else none
    else some 0

lemma merge_ok {f g h : ℕ → ℕ} {a b c : Option ℕ} {u : ℕ}
    (fa : ∀ x, a = some x → Good f x)
    (gb : ∀ x, b = some x → Good g x)
    (hc : ∀ x, c = some x → Good h x)
    (he : merge a b c = some u) :
    Good (fun n => f n + g n + h n) u := by
  cases a <;> cases b <;> cases c <;> simp only [merge,reduceCtorEq,Option.some.injEq] at he
  subst u
  exact ((fa _ rfl).add (gb _ rfl)).add (hc _ rfl)

lemma solve_ok (fuel : ℕ) (w : Y) (L : List Z) (k u : ℕ)
    (he : solve fuel w L k = some u) : Good (F w L) u := by
  induction fuel generalizing w L k u with
  | zero => simp [solve] at he
  | succ fuel ih =>
    rw [solve] at he
    split at he
    next hv =>
      have e : F w L = F w (mixed w L) := by
        funext n; unfold F
        congr 1; ext x
        rw [mem_bags,mem_bags]
        constructor
        · rintro ⟨a,b⟩; exact ⟨a,((prune a.1 L).mp b).2⟩
        · rintro ⟨a,b⟩; exact ⟨a,(prune a.1 L).mpr ⟨hv,b⟩⟩
      rw [e]
      dsimp only at he
      split at he
      next hm =>
        have ee : mixed w L = [] := by simpa using hm
        rw [ee]
        have e0 : F w [] = count w := by
          funext n; unfold F count
          congr 1; ext x
          simp [mem_bags,mem_states,avoids]
        rw [e0]
        split at he
        next h =>
          simp only [Option.some.injEq] at he
          rw [← he]
          simp only [Bool.and_eq_true,decide_eq_true_iff,List.all_eq_true] at h
          exact leaf_ok _ h.1 (fun i h' => allSteps_mem.mpr (h.2 i h'))
        contradiction
      next hm =>
        split at he
        next h =>
          simp only [Bool.and_eq_true,bne_iff_ne] at h
          rw [partition_F h.1.1 h.1.2 h.2]
          exact merge_ok (ih _ _ _ ) (ih _ _ _) (ih _ _ _) he
        contradiction
    next hv =>
      simp only [Option.some.injEq] at he
      have e : F w L = fun _ => 0 := by
        funext n
        rw [F,card_eq_zero,eq_empty_iff_forall_notMem]
        intro x hx
        obtain ⟨a,b⟩ := mem_bags.mp hx
        exact hv ((prune a.1 L).mp b).1
      rw [e,← he]
      exact good_zero

-- Start from all pairs of different subsets of the five parts.

def base : Y := fun i => 5 - i.val

def masks := (List.finRange 5).sublists.map List.toFinset

def coeff (s : Finset I) (i : I) : ℤ := ((s.filter (fun j => i ≤ j)).card : ℤ)

def forms : List Z := masks.flatMap fun s =>
  ((masks.filter (fun t => s != t)).map (fun t i => coeff s i - coeff t i))

def parts (x : Y) (i : I) : ℕ := ∑ j ∈ Iic i, x j

lemma mask_all (s : Finset I) : s ∈ masks := by
  let l := (List.finRange 5).filter (fun i => i ∈ s)
  have h : l ∈ (List.finRange 5).sublists := List.mem_sublists.mpr (List.filter_sublist)
  apply List.mem_map.mpr
  exact ⟨l,h,by ext j; simp [l]⟩

lemma coeff_sum (s : Finset I) (x : Y) :
    dot (coeff s) x = (∑ i ∈ s, parts x i : ℕ) := by
  unfold dot coeff parts
  push_cast
  have h (j : I) :
      ((s.filter (fun i => j ≤ i)).card : ℤ) * x j =
      ∑ i ∈ s, if j ≤ i then (x j : ℤ) else 0 := by
    rw [← sum_filter,sum_const,nsmul_eq_mul]
  simp_rw [h]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [← sum_filter,show univ.filter (fun j : I => j ≤ i) = Iic i by ext; simp]

lemma forms_ok (x : Y) :
    avoids forms x ↔ Injective (fun s : Finset I => ∑ i ∈ s, parts x i) := by
  have d (s t : Finset I) :
      dot (fun i => coeff s i - coeff t i) x =
      (∑ i ∈ s, parts x i : ℕ) - ((∑ i ∈ t, parts x i : ℕ) : ℤ) := by
    rw [← coeff_sum,← coeff_sum]
    simp [dot,sub_mul,sum_sub_distrib]
  constructor
  · intro a s t he
    dsimp only at he
    by_contra ne
    have hh : (fun i => coeff s i - coeff t i) ∈ forms :=
      List.mem_flatMap.mpr ⟨s,mask_all s,List.mem_map.mpr
        ⟨t,List.mem_filter.mpr ⟨mask_all t,bne_iff_ne.mpr ne⟩,rfl⟩⟩
    exact a _ hh (by rw [d,he,sub_self])
  · intro a z hz
    obtain ⟨s,_,h⟩ := List.mem_flatMap.mp hz
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp h
    rw [d]
    exact sub_ne_zero.mpr (fun e => bne_iff_ne.mp (List.mem_filter.mp ht).2 (a (by exact_mod_cast e)))


def gaps (f : Y) : Y := ![f 0, f 1 - f 0, f 2 - f 1, f 3 - f 2, f 4 - f 3]

lemma live_base (x : Y) : live base x ↔ ∀ i, 0 < x i := by
  unfold live
  apply forall_congr'
  intro i
  have hi : base i ≠ 0 := by unfold base; omega
  simp [hi,Nat.pos_iff_ne_zero]

lemma part_eq (x : Y) : parts x = ![x 0, x 0 + x 1, x 0 + x 1 + x 2,
    x 0 + x 1 + x 2 + x 3, x 0 + x 1 + x 2 + x 3 + x 4] := by
  funext i
  unfold parts
  rw [show Iic i = univ.filter (fun j : I => j ≤ i) by ext; simp,sum_filter]
  fin_cases i <;> simp [Fin.sum_univ_succ,Fin.le_def] <;> omega

lemma gaps_parts (x : Y) : gaps (parts x) = x := by
  rw [part_eq]
  funext i; fin_cases i <;> simp [gaps]

lemma parts_gaps {f : Y} (hf : StrictMono f) (hp : 0 < f 0) :
    live base (gaps f) ∧ parts (gaps f) = f := by
  have a := hf (by decide : (0 : I) < 1)
  have b := hf (by decide : (1 : I) < 2)
  have c := hf (by decide : (2 : I) < 3)
  have d := hf (by decide : (3 : I) < 4)
  rw [live_base,part_eq]
  constructor
  · intro i; fin_cases i <;> simp [gaps] <;> omega
  · funext i; fin_cases i <;> simp [gaps] <;> omega

lemma parts_mono {x : Y} (h : live base x) : StrictMono (parts x) := by
  intro i j hij
  exact sum_lt_sum_of_subset (Iic_subset_Iic.mpr hij.le) (mem_Iic.mpr (le_refl j))
    (by simpa using hij) ((live_base x).mp h j) (fun _ _ _ => Nat.zero_le _)

lemma sum_parts (x : Y) : ∑ i, parts x i = mass base x := by
  rw [part_eq]
  simp [mass,base,Fin.sum_univ_succ]
  omega

def asSet (x : Y) := univ.image (parts x)

def diss (s : Finset ℕ) : Prop :=
  ∀ A ∈ s.powerset, ∀ B ∈ s.powerset, A.sum id = B.sum id → A = B

lemma diss_iff {x : Y} (h : live base x) : diss (asSet x) ↔ avoids forms x := by
  rw [forms_ok]
  have hi := (parts_mono h).injective
  have sub (s : Finset I) : s.image (parts x) ∈ (asSet x).powerset :=
    mem_powerset.mpr (image_mono _ (subset_univ _))
  constructor
  · intro d s t he
    apply image_injective hi
    apply d _ (sub s) _ (sub t)
    rw [sum_image hi.injOn,sum_image hi.injOn]
    exact he
  · intro hinj A ha B hb he
    obtain ⟨s,_,rfl⟩ := subset_image_iff.mp (mem_powerset.mp ha)
    obtain ⟨t,_,rfl⟩ := subset_image_iff.mp (mem_powerset.mp hb)
    rw [sum_image hi.injOn,sum_image hi.injOn] at he
    rw [hinj he]

open scoped Classical in
noncomputable def target (n : ℕ) :=
  ((Icc 1 n).powerset.filter (fun s => s.sum id = n ∧
    ∀ A ∈ s.powerset, ∀ B ∈ s.powerset, A.sum id = B.sum id → A = B)).filter (fun s => s.card = 5)

lemma mem_target {n : ℕ} {s : Finset ℕ} : s ∈ target n ↔
    (s ⊆ Icc 1 n ∧ s.sum id = n ∧ diss s) ∧ s.card = 5 := by
  classical
  simp [target,diss]

lemma target_card (n : ℕ) : F base forms n = (target n).card := by
  refine card_bij (fun x _ => asSet x) ?_ ?_ ?_
  · intro x hx
    obtain ⟨⟨h,hm⟩,hd⟩ := mem_bags.mp hx
    have hi := (parts_mono h).injective
    refine mem_target.mpr ⟨⟨?_,?_,(diss_iff h).mpr hd⟩,?_⟩
    · intro y hy
      obtain ⟨i,_,rfl⟩ := mem_image.mp hy
      apply mem_Icc.mpr
      constructor
      · apply le_trans ((live_base x).mp h i)
        exact single_le_sum (f:=x) (fun j _ => Nat.zero_le _) (mem_Iic.mpr le_rfl)
      · rw [← hm,← sum_parts]
        exact single_le_sum (f:=parts x) (fun j _ => Nat.zero_le _) (mem_univ i)
    · rw [asSet,sum_image hi.injOn]
      exact (sum_parts x).trans hm
    · rw [asSet,card_image_of_injective _ hi]
      exact card_fin _
  · intro x hx y hy e
    have mx := parts_mono (mem_bags.mp hx).1.1
    have my := parts_mono (mem_bags.mp hy).1.1
    have hcard : (asSet y).card = 5 := by
      rw [asSet,card_image_of_injective _ my.injective]
      exact card_fin _
    have q : parts x = parts y := by
      refine (orderEmbOfFin_unique hcard ?_ mx).trans (orderEmbOfFin_unique hcard ?_ my).symm
      · intro i; rw [← e]; exact mem_image_of_mem _ (mem_univ i)
      · intro i; exact mem_image_of_mem _ (mem_univ i)
    exact (gaps_parts x).symm.trans ((congrArg gaps q).trans (gaps_parts y))
  · intro s hs
    obtain ⟨⟨sub,hm,hd⟩,hc⟩ := mem_target.mp hs
    let f : Y := s.orderEmbOfFin hc
    have hp : 0 < f 0 := (mem_Icc.mp (sub (s.orderEmbOfFin_mem hc 0))).1
    obtain ⟨h,he⟩ := parts_gaps (f:=f) (s.orderEmbOfFin hc).strictMono hp
    have e : asSet (gaps f) = s := by rw [asSet,he]; exact image_orderEmbOfFin_univ s hc
    refine ⟨gaps f,mem_bags.mpr ⟨⟨h,?_⟩,(diss_iff h).mp (e.symm ▸ hd)⟩,e⟩
    rw [← sum_parts,← hm,← e,asSet,sum_image (parts_mono h).injective.injOn]
    rfl

-- The coefficients of degrees zero through 595 in 52-bit fields.
def initialPack : ℕ := 0x23db41f000000228cfd4000000235c0d0000000221285400000022e0d870000002193c8c00000022614c8000000212156700000021e5e5c00000020a2cd3000000216e6ba000000203004b00000020f2fd40000001fb940d000000207b5dc0000001f465dc0000002007e400000001ecfb3d0000001f903170000001e6452e0000001f1c5990000001ded96e0000001eac9b70000001d824ac0000001e38bec0000001d12b540000001dc8b430000001ca75ed0000001d5c7270000001c381fa0000001cec3600000001bd3d210000001c7ff510000001b6489e0000001c1748a0000001affd4a0000001baac720000001a97ee00000001b41ecb0000001a338320000001adca2a00000019cb5270000001a73b6a000000196d94a0000001a0e6fb000000190569100000019aca0200000018a7de3000000194729000000018466ed00000018e512c00000017e8a800000001886b98000000178769e0000001824a2b000000172ffe200000017c5f6800000016cee34000000176ac3c0000001677734000000170bebe000000161cb4c00000016b0a2b00000015c54f6000000165894c000000156a66500000015fd10e000000151947600000015a4de100000014bea81000000154fb57000000146d66600000014f79160000001418cd700000014a26f400000013c746a00000014507df0000001372ee200000013fb43300000013278f800000013a912300000012d319f000000135a28f00000012878a70000001307ebf0000001238d2200000012b8d1d00000011ed809000000126cb42000000119eea2000000121d5800000001158dab00000011d1337000000110a7b80000001187db500000010c45ee000000113b84e000000107b86600000010f1ff4000000103579d00000010ab6110000000feca450000001061eb60000000fabf10000000101b37b0000000f62e8c0000000fd74640000000f224810000000f907e20000000edec5a0000000f4c5560000000e9e0c50000000f0b1120000000e5a7f50000000ec6fca0000000e1e8a00000000e858e00000000ddb5100000000e46bf20000000d9f8240000000e052490000000d610d00000000dc65300000000d2534a0000000d89ffc0000000ce6b960000000d4af500000000cafd8b0000000d0e9560000000c718100000000cd48aa0000000c3a5be0000000c9824c0000000c00c130000000c5e1880000000bc99b20000000c268420000000b902a80000000bec65c0000000b5d7d70000000bb49360000000b2418f0000000b7f5fb0000000af17bf0000000b47a280000000abc4c70000000b123260000000a89b660000000adf1700000000a54d8c0000000aa981a0000000a2673e0000000a7667500000009f19470000000a4560200000009c2f4c0000000a122ae000000099270a00000009e119800000009640df00000009b222c0000000933601000000098119d0000000908e9f000000095225200000008d84f3000000092547b00000008adfe700000008f638900000008815e800000008c93ac0000000856df0000000089e6fd000000082a68800000008716f700000008038b300000008467a400000007d745a000000081d7ab00000007b07af00000007f26490000000787ca800000007c95d8000000076119000000007a248f00000007384b200000007792cc00000007152310000000751fcc00000006ec996000000072c8d800000006c96cb000000070567500000006a44a700000006dffb30000000680eec00000006bc595000000065c1130000000696efa000000063c29100000006733360000000617338000000065159f00000005f72c0000000062daae00000005d571a000000060bacd00000005b5aaf00000005eb668000000059407800000005c943000000005771d200000005a90aa0000000555a4e000000058a5120000000538b0a0000000569f46000000051a3e0000000054b2e600000004fd638000000052decc00000004df061000000050f32500000004c507900000004f1ede00000004a694a00000004d63ec000000048ca7a00000004b8fd400000004712ac000000049d24000000004573610000000482efc000000043bc6a000000046723e00000004244ec000000044ccf500000004091be0000000433d8200000003f1cea000000041975d00000003d90b100000004008f700000003c1bcc00000003e8fb900000003a8fad00000003cffc4000000039447600000003b85c2000000037bb5800000003a1f690000000366d41000000038a5b00000000350b9f0000000374077000000033bda2000000035ef190000000325dd8000000034890f00000003133ee000000033361f00000002fd57d000000031f8a200000002ead36000000030a69100000002d6f7b00000002f66dd00000002c486500000002e3b4100000002b0e6600000002cfafc00000002a07f100000002bcf6c000000028ce1f00000002ab46c000000027c5fc00000002987c8000000026af630000000286c58000000025a9e9000000027611a00000002492830000000264716000000023aa5d0000000253cda00000002293f100000002442df000000021ae230000000233898000000020b6820000000223d4400000001fcf6a000000021540300000001ed982000000020592d00000001e0d8d00000001f6f2700000001d19ca00000001e938700000001c4e9d00000001da7de00000001b752f00000001cccd200000001aac0b00000001bff91000000019d23200000001b23a4000000019227500000001a559f0000000184c4300000001995450000000179bed000000018c8a3000000016dd9400000001808700000000162c0100000001755ba0000000157155000000016958a000000014d89e000000015e1c10000000141d350000000153b85000000013844a00000001488fe000000012dead000000013e22200000001248430000000134777000000011a42a0000000129fe200000001120ac00000001205e70000000107eeb000000011764300000000ffb34000000010db1900000000f6dd20000000104ba800000000eeb5d00000000fc61500000000e5ee900000000f373800000000def0d00000000eb22f00000000d627d00000000e373800000000cf39e00000000db28a00000000c7a8600000000d364000000000c0c1700000000cc64c00000000b93c400000000c4b6000000000b33d300000000bda2400000000abe0800000000b71d100000000a605600000000b000d000000009f95400000000a98700000000099b6c00000000a389e0000000093512000000009d0c0000000008e735000000009712f000000008829500000000918f1000000008337a000000008ba2e000000007dd7100000000862a00000000078f1f00000000812a90000000073a66000000007baee000000006f8c30000000076abc000000006a50300000000722840000000066443000000006d2ef0000000061b340000000068a2f000000005dbf3000000006482b000000005956f000000005fedf000000005603a000000005bd480000000051a9b00000000581b1000000004e48f0000000054005000000004aaf600000000504380000000047692000000004cde50000000043cbc00000000492dd00000000411860000000045d1d000000003d8570000000042c66000000003aeb4000000003f73c0000000037ed6000000003c62400000000354c70000000039b70000000003266a0000000036b4f00000000304140000000034026000000002d6e60000000031972000000002b53d000000002edd20000000028f48000000002c8000000000026e93000000002a5e900000000248d80000000027f990000000022eaa0000000025d770000000020b190000000023ec8000000001f1330000000021d65000000001d385000000001ff07000000001b960000000001e4bc0000000019d57000000001c6df000000001896d000000001ac140000000016d8c000000001956700000000159940000000017b430000000014290000000001642e000000001302c0000000014ff60000000011a4400000000138f10000000010b6e00000000125a1000000000f6790000000011420000000000e79b000000001008a000000000d711000000000ef59000000000c90a000000000e056000000000b923000000000cf97000000000aea9000000000c1250000000009ed7000000000b48e00000000094cf000000000a64800000000088cb00000000099860000000007f090000000008f670000000007387000000000835c0000000006bba00000000078e5000000000617000000000070570000000005a7700000000065e000000000051f60000000005d970000000004b6b000000000567500000000043730000000004e220000000003f00000000000472f00000000037ae000000000410100000000033100000000003aa70000000002d8c00000000034fd000000000294b000000000308b00000000024880000000002afd0000000002178000000000265b0000000001d0800000000022ea0000000001a4f0000000001ebd00000000016c60000000001b4100000000014840000000001880000000000119100000000015140000000000fe800000000012ab0000000000d5800000000010a10000000000bb70000000000e3000000000009ee0000000000c4500000000008ba0000000000a9e00000000007310000000000901000000000065700000000007aa000000000050c00000000006910000000000458000000000056a0000000000377000000000046400000000002f200000000003cf000000000024400000000002fd00000000001da0000000000269000000000016f00000000001f3000000000012b000000000017700000000000d2000000000012400000000000a600000000000e3000000000007200000000000a5000000000005700000000000760000000000039000000000004f0000000000028000000000003900000000000170000000000022000000000001100000000000160000000000008000000000000b0000000000005000000000000700000000000020000000000003000000000000100000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

set_option maxHeartbeats 1600000000 in
set_option maxRecDepth 50000 in
lemma computed : (solve 17 base forms 481 == some initialPack) = true := by decide +kernel

lemma main_count : Good (F base forms) initialPack :=
  solve_ok 17 _ _ 481 _ (beq_iff_eq.mp computed)

-- The parity-dependent quartic and the periodic error terms.

def multiplier : ℤ := 669278610

def p (n : ℕ) : ℤ :=
  let x := (n : ℤ) - 81
  if n % 2 = 0 then
    2*x^4 + 443*x^3 + 36700*x^2 + 1350000*x + 18600000
  else
    2*x^4 + 478*x^3 + 42400*x^2 + 1660000*x + 24100000

set_option maxHeartbeats 5000000 in
lemma main_law : Vanish allSteps p := by
  apply Vanish.extend (A:=[2,4,6,8,10]) _ (by decide) (by decide)
  intro n _
  have even (m r : ℕ) (he : r % 2 = 0) : (m+r)%2 = m%2 := by omega
  simp only [iter,diff,p,even _ 2 (by decide),Nat.cast_add]
  split <;> push_cast <;> ring

abbrev Row := ℤ × ℤ × ℤ
abbrev Group := ℕ × List Row

def row (g : Group) (n : ℕ) : Row := g.2.getD (n % g.1) (0,0,0)

def evalRow (c : Row) (x : ℤ) : ℤ := c.1 + c.2.1 * x + c.2.2 * x^2

def term (g : Group) (n : ℕ) : ℤ :=
  if g.1 ≤ 11 then evalRow (row g n) (n - 81 : ℤ) else (row g n).1

lemma next_row (g : Group) (n r : ℕ) : row g (n+r*g.1) = row g n := by simp [row]

lemma term_law (g : Group) (hg : 0 < g.1 ∧ g.1 ≤ 34) : Vanish allSteps (term g) := by
  by_cases small : g.1 ≤ 11
  · have h : [g.1,2*g.1,3*g.1] ⊆ allSteps := by
      intro a ha
      simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
      rw [allSteps_mem]; omega
    apply Vanish.extend (A:=[g.1,2*g.1,3*g.1]) _ (by simp; omega) h
    intro n _
    have he (m : ℕ) : row g (m+g.1) = row g m := by simpa using next_row g m 1
    simp only [iter,diff,term,ite_eq_left small,he,next_row,evalRow]
    push_cast
    ring
  · apply Vanish.extend (A:=[g.1]) _ (by simp) (by simpa using allSteps_mem.mpr hg)
    intro n _
    simp [iter,diff,term,small,row]

def total : List Group → Seq
  | [] => fun _ => 0
  | g::t => fun n => term g n + total t n

lemma total_law (t : List Group) (ht : ∀ g ∈ t, 0 < g.1 ∧ g.1 ≤ 34) :
    Vanish allSteps (total t) := by
  induction t with
  | nil => exact vanish_zero _ (by simp [total])
  | cons g t ih =>
    rw [total]
    exact (term_law g (ht g (by simp))).add (ih (fun a h => ht a (by simp [h])))


def cap (f : Row → ℤ) : List Row → ℤ
  | [] => 0
  | c::t => max |f c| (cap f t)

lemma cap_bound {f : Row → ℤ} (hf : f (0,0,0) = 0) (t : List Row) (i : ℕ) :
    |f (t.getD i (0,0,0))| ≤ cap f t := by
  induction t generalizing i with
  | nil => simp [cap,hf]
  | cons c t ih =>
    cases i with
    | zero => simp [cap]
    | succ i => exact le_trans (ih i) (le_max_right _ _)

def c₀ (r : Row) := r.1
def c₁ (r : Row) := r.2.1
def c₂ (r : Row) := r.2.2

lemma term_bound (g : Group) (n : ℕ) (hn : 81 ≤ n) :
    |term g n| ≤ cap c₀ g.2 + cap c₁ g.2 * (n - 81 : ℤ) + cap c₂ g.2 * (n - 81 : ℤ)^2 := by
  have ha : |(row g n).1| ≤ cap c₀ g.2 := cap_bound (f:=c₀) rfl _ _
  have hb : |(row g n).2.1| ≤ cap c₁ g.2 := cap_bound (f:=c₁) rfl _ _
  have hc : |(row g n).2.2| ≤ cap c₂ g.2 := cap_bound (f:=c₂) rfl _ _
  let x : ℤ := n - 81
  have hx : 0 ≤ x := by unfold x; omega
  have h2 := sq_nonneg x
  unfold term
  split
  · unfold evalRow
    apply (abs_add_le _ _).trans
    apply add_le_add
    · apply (abs_add_le _ _).trans
      apply add_le_add ha
      rw [abs_mul,abs_of_nonneg hx]
      exact mul_le_mul_of_nonneg_right hb hx
    · rw [abs_mul,abs_of_nonneg h2]
      exact mul_le_mul_of_nonneg_right hc h2
  · exact le_trans ha ((le_add_of_nonneg_right (mul_nonneg ((abs_nonneg _).trans hb) hx)).trans
      (le_add_of_nonneg_right (mul_nonneg ((abs_nonneg _).trans hc) h2)))

def budget (f : Row → ℤ) : List Group → ℤ
  | [] => 0
  | g::t => cap f g.2 + budget f t

lemma total_bound (t : List Group) (n : ℕ) (hn : 81 ≤ n) :
    |total t n| ≤ budget c₀ t + budget c₁ t * (n - 81 : ℤ) + budget c₂ t * (n - 81 : ℤ)^2 := by
  induction t with
  | nil => simp [budget,total]
  | cons g t ih =>
    rw [total,budget,budget,budget]
    apply (abs_add_le _ _).trans
    exact le_trans (add_le_add (term_bound g n hn) ih) (le_of_eq (by ring))

-- Each entry gives a period followed by triples (constant, linear, quadratic)
-- indexed by the residue of n. The expansion variable is x = n - 81.
def table : List Group := [
  (2,[(-31469114112051,-1840286710548,-16322961655),
    (25573014735864,-1228566061008,8774986220)]),
  (3,[(126795278850240,7281751276800,95186291200),
    (-57454445368320,-3533791060800,-47593145600),
    (-69340833481920,-3747960216000,-47593145600)]),
  (4,[(173807878373415,8703968323050,105411381075),
    (-13372186627800,-240940299600,0),
    (-173807878373415,-8703968323050,-105411381075),
    (13372186627800,240940299600,0)]),
  (5,[(-123258632200704,-3546641210112,0),
    (31007410289856,886660302528,0),
    (30236401331136,886660302528,0),
    (31392914769216,886660302528,0),
    (30621905810496,886660302528,0)]),
  (6,[(-70697238131520,-1927522396800,0),
    (-36580091708160,-963761198400,0),
    (34117146423360,963761198400,0),
    (70697238131520,1927522396800,0),
    (36580091708160,963761198400,0),
    (-34117146423360,-963761198400,0)]),
  (7,[(10739053353600,-1652162054400,0),
    (413040513600,275360342400,0),
    (-1239121540800,275360342400,0),
    (-2891283595200,275360342400,0),
    (-688400856000,275360342400,0),
    (-2340562910400,275360342400,0),
    (-3992724964800,275360342400,0)]),
  (8,[(-21202746364800,-1686582097200,0),
    (481880599200,0,0),
    (3855044793600,0,0),
    (481880599200,0,0),
    (21202746364800,1686582097200,0),
    (-481880599200,0,0),
    (-3855044793600,0,0),
    (-481880599200,0,0)]),
  (9,[(71532497836800,0,0),
    (0,0,0),
    (0,0,0),
    (-35766248918400,0,0),
    (0,0,0),
    (0,0,0),
    (-35766248918400,0,0),
    (0,0,0),
    (0,0,0)]),
  (10,[(21074244871680,-771008958720,0),
    (6617826895680,-192752239680,0),
    (-5075808978240,192752239680,0),
    (5461313457600,-192752239680,0),
    (-3919295540160,192752239680,0),
    (-21074244871680,771008958720,0),
    (-6617826895680,192752239680,0),
    (5075808978240,-192752239680,0),
    (-5461313457600,192752239680,0),
    (3919295540160,-192752239680,0)]),
  (11,[(91119240576000,0,0),
    (-9111924057600,0,0),
    (-9111924057600,0,0),
    (-9111924057600,0,0),
    (-9111924057600,0,0),
    (-9111924057600,0,0),
    (-9111924057600,0,0),
    (-9111924057600,0,0),
    (-9111924057600,0,0),
    (-9111924057600,0,0),
    (-9111924057600,0,0)]),
  (12,[(46260537523200,0,0),
    (0,0,0),
    (23130268761600,0,0),
    (0,0,0),
    (-23130268761600,0,0),
    (0,0,0),
    (-46260537523200,0,0),
    (0,0,0),
    (-23130268761600,0,0),
    (0,0,0),
    (23130268761600,0,0),
    (0,0,0)]),
  (13,[(71170057728000,0,0),
    (-5930838144000,0,0),
    (-5930838144000,0,0),
    (-5930838144000,0,0),
    (-5930838144000,0,0),
    (-5930838144000,0,0),
    (-5930838144000,0,0),
    (-5930838144000,0,0),
    (-5930838144000,0,0),
    (-5930838144000,0,0),
    (-5930838144000,0,0),
    (-5930838144000,0,0),
    (-5930838144000,0,0)]),
  (14,[(53695266768000,0,0),
    (8949211128000,0,0),
    (-8949211128000,0,0),
    (8949211128000,0,0),
    (-8949211128000,0,0),
    (8949211128000,0,0),
    (-8949211128000,0,0),
    (-53695266768000,0,0),
    (-8949211128000,0,0),
    (8949211128000,0,0),
    (-8949211128000,0,0),
    (8949211128000,0,0),
    (-8949211128000,0,0),
    (8949211128000,0,0)]),
  (15,[(26728310568960,0,0),
    (3341038821120,0,0),
    (3341038821120,0,0),
    (-6682077642240,0,0),
    (3341038821120,0,0),
    (-13364155284480,0,0),
    (-6682077642240,0,0),
    (3341038821120,0,0),
    (3341038821120,0,0),
    (-6682077642240,0,0),
    (-13364155284480,0,0),
    (3341038821120,0,0),
    (-6682077642240,0,0),
    (3341038821120,0,0),
    (3341038821120,0,0)]),
  (16,[(54934388308800,0,0),
    (0,0,0),
    (0,0,0),
    (0,0,0),
    (0,0,0),
    (0,0,0),
    (0,0,0),
    (0,0,0),
    (-54934388308800,0,0),
    (0,0,0),
    (0,0,0),
    (0,0,0),
    (0,0,0),
    (0,0,0),
    (0,0,0),
    (0,0,0)]),
  (17,[(32654497075200,0,0),
    (-2040906067200,0,0),
    (-2040906067200,0,0),
    (-2040906067200,0,0),
    (-2040906067200,0,0),
    (-2040906067200,0,0),
    (-2040906067200,0,0),
    (-2040906067200,0,0),
    (-2040906067200,0,0),
    (-2040906067200,0,0),
    (-2040906067200,0,0),
    (-2040906067200,0,0),
    (-2040906067200,0,0),
    (-2040906067200,0,0),
    (-2040906067200,0,0),
    (-2040906067200,0,0),
    (-2040906067200,0,0)]),
  (18,[(24415283692800,0,0),
    (0,0,0),
    (0,0,0),
    (12207641846400,0,0),
    (0,0,0),
    (0,0,0),
    (-12207641846400,0,0),
    (0,0,0),
    (0,0,0),
    (-24415283692800,0,0),
    (0,0,0),
    (0,0,0),
    (-12207641846400,0,0),
    (0,0,0),
    (0,0,0),
    (12207641846400,0,0),
    (0,0,0),
    (0,0,0)]),
  (19,[(29217181593600,0,0),
    (-1623176755200,0,0),
    (-1623176755200,0,0),
    (-1623176755200,0,0),
    (-1623176755200,0,0),
    (-1623176755200,0,0),
    (-1623176755200,0,0),
    (-1623176755200,0,0),
    (-1623176755200,0,0),
    (-1623176755200,0,0),
    (-1623176755200,0,0),
    (-1623176755200,0,0),
    (-1623176755200,0,0),
    (-1623176755200,0,0),
    (-1623176755200,0,0),
    (-1623176755200,0,0),
    (-1623176755200,0,0),
    (-1623176755200,0,0),
    (-1623176755200,0,0)]),
  (20,[(29298340431360,0,0),
    (0,0,0),
    (7324585107840,0,0),
    (0,0,0),
    (-7324585107840,0,0),
    (0,0,0),
    (7324585107840,0,0),
    (0,0,0),
    (-7324585107840,0,0),
    (0,0,0),
    (-29298340431360,0,0),
    (0,0,0),
    (-7324585107840,0,0),
    (0,0,0),
    (7324585107840,0,0),
    (0,0,0),
    (-7324585107840,0,0),
    (0,0,0),
    (7324585107840,0,0),
    (0,0,0)]),
  (22,[(24532103232000,0,0),
    (2453210323200,0,0),
    (-2453210323200,0,0),
    (2453210323200,0,0),
    (-2453210323200,0,0),
    (2453210323200,0,0),
    (-2453210323200,0,0),
    (2453210323200,0,0),
    (-2453210323200,0,0),
    (2453210323200,0,0),
    (-2453210323200,0,0),
    (-24532103232000,0,0),
    (-2453210323200,0,0),
    (2453210323200,0,0),
    (-2453210323200,0,0),
    (2453210323200,0,0),
    (-2453210323200,0,0),
    (2453210323200,0,0),
    (-2453210323200,0,0),
    (2453210323200,0,0),
    (-2453210323200,0,0),
    (2453210323200,0,0)]),
  (23,[(7374868300800,0,0),
    (-335221286400,0,0),
    (-335221286400,0,0),
    (-335221286400,0,0),
    (-335221286400,0,0),
    (-335221286400,0,0),
    (-335221286400,0,0),
    (-335221286400,0,0),
    (-335221286400,0,0),
    (-335221286400,0,0),
    (-335221286400,0,0),
    (-335221286400,0,0),
    (-335221286400,0,0),
    (-335221286400,0,0),
    (-335221286400,0,0),
    (-335221286400,0,0),
    (-335221286400,0,0),
    (-335221286400,0,0),
    (-335221286400,0,0),
    (-335221286400,0,0),
    (-335221286400,0,0),
    (-335221286400,0,0),
    (-335221286400,0,0)]),
  (24,[(7710089587200,0,0),
    (0,0,0),
    (0,0,0),
    (0,0,0),
    (3855044793600,0,0),
    (0,0,0),
    (0,0,0),
    (0,0,0),
    (-3855044793600,0,0),
    (0,0,0),
    (0,0,0),
    (0,0,0),
    (-7710089587200,0,0),
    (0,0,0),
    (0,0,0),
    (0,0,0),
    (-3855044793600,0,0),
    (0,0,0),
    (0,0,0),
    (0,0,0),
    (3855044793600,0,0),
    (0,0,0),
    (0,0,0),
    (0,0,0)]),
  (25,[(6168071669760,0,0),
    (0,0,0),
    (0,0,0),
    (0,0,0),
    (0,0,0),
    (-1542017917440,0,0),
    (0,0,0),
    (0,0,0),
    (0,0,0),
    (0,0,0),
    (-1542017917440,0,0),
    (0,0,0),
    (0,0,0),
    (0,0,0),
    (0,0,0),
    (-1542017917440,0,0),
    (0,0,0),
    (0,0,0),
    (0,0,0),
    (0,0,0),
    (-1542017917440,0,0),
    (0,0,0),
    (0,0,0),
    (0,0,0),
    (0,0,0)]),
  (26,[(10675508659200,0,0),
    (889625721600,0,0),
    (-889625721600,0,0),
    (889625721600,0,0),
    (-889625721600,0,0),
    (889625721600,0,0),
    (-889625721600,0,0),
    (889625721600,0,0),
    (-889625721600,0,0),
    (889625721600,0,0),
    (-889625721600,0,0),
    (889625721600,0,0),
    (-889625721600,0,0),
    (-10675508659200,0,0),
    (-889625721600,0,0),
    (889625721600,0,0),
    (-889625721600,0,0),
    (889625721600,0,0),
    (-889625721600,0,0),
    (889625721600,0,0),
    (-889625721600,0,0),
    (889625721600,0,0),
    (-889625721600,0,0),
    (889625721600,0,0),
    (-889625721600,0,0),
    (889625721600,0,0)]),
  (28,[(3304324108800,0,0),
    (0,0,0),
    (550720684800,0,0),
    (0,0,0),
    (-550720684800,0,0),
    (0,0,0),
    (550720684800,0,0),
    (0,0,0),
    (-550720684800,0,0),
    (0,0,0),
    (550720684800,0,0),
    (0,0,0),
    (-550720684800,0,0),
    (0,0,0),
    (-3304324108800,0,0),
    (0,0,0),
    (-550720684800,0,0),
    (0,0,0),
    (550720684800,0,0),
    (0,0,0),
    (-550720684800,0,0),
    (0,0,0),
    (550720684800,0,0),
    (0,0,0),
    (-550720684800,0,0),
    (0,0,0),
    (550720684800,0,0),
    (0,0,0)]),
  (30,[(2056023889920,0,0),
    (-257002986240,0,0),
    (257002986240,0,0),
    (514005972480,0,0),
    (257002986240,0,0),
    (1028011944960,0,0),
    (-514005972480,0,0),
    (-257002986240,0,0),
    (257002986240,0,0),
    (514005972480,0,0),
    (-1028011944960,0,0),
    (-257002986240,0,0),
    (-514005972480,0,0),
    (-257002986240,0,0),
    (257002986240,0,0),
    (-2056023889920,0,0),
    (257002986240,0,0),
    (-257002986240,0,0),
    (-514005972480,0,0),
    (-257002986240,0,0),
    (-1028011944960,0,0),
    (514005972480,0,0),
    (257002986240,0,0),
    (-257002986240,0,0),
    (-514005972480,0,0),
    (1028011944960,0,0),
    (257002986240,0,0),
    (514005972480,0,0),
    (257002986240,0,0),
    (-257002986240,0,0)])]

-- A coefficient's extremes for different periods may be incompatible.
-- Combine all periods dividing 120 before taking absolute values.
def joint : List Group → ℕ → Row
  | [], _ => (0,0,0)
  | g::t, r =>
    let a := joint t r
    let b := row g r
    if 120 % g.1 = 0 then
      (a.1 + b.1, a.2.1 + if g.1 ≤ 11 then b.2.1 else 0,
                  a.2.2 + if g.1 ≤ 11 then b.2.2 else 0)
    else a

def rest (t : List Group) := t.filter fun g => 120 % g.1 != 0

lemma joint_eq (t : List Group) (n : ℕ) :
    total t n = evalRow (joint t (n % 120)) (n - 81 : ℤ) + total (rest t) n := by
  induction t with
  | nil => simp [total, joint, rest, evalRow]
  | cons g t ih =>
    simp only [total, ih]
    by_cases h : 120 % g.1 = 0
    · have hr : row g (n % 120) = row g n := by
        unfold row
        rw [Nat.mod_mod_of_dvd n (Nat.dvd_of_mod_eq_zero h)]
      by_cases small : g.1 ≤ 11 <;> simp [rest, joint, term, h, hr, small, evalRow] <;> ring
    · simp [rest, joint, h, total, add_left_comm]

def allowance (f : Row → ℤ) (r : ℕ) := |f (joint table r)| + budget f (rest table)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 50000000 in
lemma budget_ok : ∀ i : Fin 120,
    allowance c₀ i ≤ multiplier * 1300000 ∧
    allowance c₁ i ≤ multiplier * 29000 ∧ allowance c₂ i ≤ multiplier * 280 := by
  decide +kernel

lemma spectral_bound (n : ℕ) (hn : 81 ≤ n) :
    |total table n| ≤ multiplier * (280*(n - 81 : ℤ)^2 + 29000*(n - 81 : ℤ) + 1300000) := by
  let x : ℤ := n - 81
  have hx : 0 ≤ x := by unfold x; omega
  obtain ⟨a,b,c⟩ := budget_ok ⟨n % 120, Nat.mod_lt _ (by decide)⟩
  have hb := mul_le_mul_of_nonneg_right b hx
  have hc := mul_le_mul_of_nonneg_right c (sq_nonneg x)
  have aux (z : Row) : |evalRow z x| ≤ |c₀ z| + |c₁ z| * x + |c₂ z| * x^2 := by
    unfold evalRow c₀ c₁ c₂
    apply (abs_add_le _ _).trans
    refine add_le_add ((abs_add_le _ _).trans ?_) ?_
    · rw [abs_mul, abs_of_nonneg hx]
    · rw [abs_mul, abs_of_nonneg (sq_nonneg x)]
  rw [joint_eq]
  apply (abs_add_le _ _).trans
  apply (add_le_add (aux _) (total_bound (rest table) n hn)).trans
  simp only [allowance] at a hb hc
  unfold x at *
  linarith only [a, hb, hc]

def expected (n : ℕ) : ℤ := multiplier * p n + total table n

set_option maxRecDepth 5000 in
lemma expected_law : Vanish allSteps expected := by
  have h : table.all (fun g => decide (0 < g.1 ∧ g.1 ≤ 34)) = true := by decide +kernel
  simp only [List.all_eq_true,decide_eq_true_iff] at h
  exact (main_law.scale multiplier).add (total_law table h)

set_option maxHeartbeats 1600000000 in
set_option maxRecDepth 50000 in
lemma samples : (List.range 595).all (fun i =>
    multiplier * 5760 * (digit initialPack (i+1) : ℤ) == expected (i+1)) = true := by
  decide +kernel

lemma exact_sequence {f : ℕ → ℕ} (h : Vanish allSteps (fun n => f n))
    (hd : ∀ n, n < width → f n = digit initialPack n) (n : ℕ) (hn : 0 < n) :
    multiplier * 5760 * (f n : ℤ) = expected n := by
  have hv := (h.scale (multiplier * 5760)).add (expected_law.scale (-1))
  simp only [neg_one_mul,← sub_eq_add_neg] at hv
  apply sub_eq_zero.mp
  apply unique hv steps_ok _ n hn
  intro i hi le
  rw [steps_sum] at le
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
  rw [hd _ (show j+1 < 596 by omega),sub_eq_zero]
  exact beq_iff_eq.mp (List.all_eq_true.mp samples j (List.mem_range.mpr (by omega)))

lemma estimate {f : ℕ → ℕ} (h : Vanish allSteps (fun n => f n))
    (hd : ∀ n, n < width → f n = digit initialPack n) (n : ℕ) (hn : 81 ≤ n) :
    |5760 * (f n : ℤ) - p n| ≤ 280*(n - 81 : ℤ)^2 + 29000*(n - 81 : ℤ) + 1300000 := by
  have hm : 0 < multiplier := by decide
  apply (mul_le_mul_iff_right₀ hm).mp
  rw [← abs_of_pos hm,← abs_mul,abs_of_pos hm]
  rw [mul_sub,← mul_assoc,exact_sequence h hd n (by omega),expected,add_sub_cancel_left]
  exact spectral_bound n hn

lemma digits (n : ℕ) (h : n < width) : F base forms n = digit initialPack n :=
  (digit_eq main_count.1 h (fun _ hi => size_bound base forms hi)).symm

end FiveParts

namespace A275972

/-- A tighter five-part bound. The entire error estimate is checked in Lean. -/
theorem five_estimate (n : ℕ) (hn : 81 ≤ n) :
    |5760 * (D 5 n : ℤ) - FiveParts.p n| ≤
      280 * ((n : ℤ) - 81)^2 + 29000 * ((n : ℤ) - 81) + 1300000 := by
  have card : D 5 n = (FiveParts.target n).card := by
    unfold D parts FiveParts.target
    congr 1
  rw [card, ← FiveParts.target_card]
  exact FiveParts.estimate FiveParts.main_count.2 FiveParts.digits n hn

/-- The infinite branch of Left to Solve H1, with the original constants. -/
theorem five_estimate_H1 (n : ℕ) (hn : 81 ≤ n) : Estimate n := by
  apply (five_estimate n hn).trans
  have hx : 0 ≤ (n : ℤ) - 81 := by omega
  linarith only [hx, sq_nonneg ((n : ℤ) - 81)]

/-- The earlier comparison theorem now needs no external estimate. -/
theorem five_neighbors_unconditional (n : ℕ) (he : Even n) :
    D 5 n ≤ D 5 (n-1) ∧ D 5 n ≤ D 5 (n+1) ∧
    (D 5 n < D 5 (n-1) ↔ 34 ≤ n) ∧ (D 5 n < D 5 (n+1) ↔ 30 ≤ n) :=
  five_neighbors five_estimate_H1 n he

#print axioms five_estimate
#print axioms five_estimate_H1
#print axioms five_neighbors_unconditional

end A275972
