import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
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
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs

/-!
# The odd predecessor for six or more strict parts

Source: https://oeis.org/A275972
The dominant-largest cancellation and the two-subset deficit criterion
are due to @sunidhiashtekar (Left to Solve board, note 1669574).
The lemmas extension and rooted_card are from @a458312's R2 reduction.
Source: https://github.com/lefttosolve2/open-math-agents/blob/37cf5ad9188bc02b91c8c31ffb3a2188c1ba3963/reductions/oeis-a275972.R2.lean
Apache License 2.0, copyright 2026 Guillaume Baud and the Left to Solve contributors.

For total 2m or 2m−1 delete the largest part. A core c of sum m+d
with d nonnegative contributes differently only when exactly one of
2d and 2d+1 is a sum of two subset sums of c, allowing overlap.
boundary_identity cancels all other cores. In particular, the smaller
the deficit, the fewer core elements can enter the two tests.

We prove H1, a uniform classification near the minimum for at least
seven parts. A possible exceptional even set is paid for by one explicit
odd core with d = 0. H2 concerns exactly six parts. H3 compares the
remaining boundary counts above the uniform range. No comparison at
each separate d is assumed.
-/

namespace SixParts
open Finset

lemma extension (G : Finset ℕ → Prop) (hg : ∀ s, G s ↔ ∀ A ∈ s.powerset, ∀ B ∈ s.powerset, A.sum id = B.sum id → A = B)
    (c : Finset ℕ) {y : ℕ} (hy : y ∉ c) :
    G (insert y c) ↔ G c ∧
      ∀ A ∈ c.powerset, ∀ B ∈ c.powerset, A.sum id + B.sum id ≠ y + c.sum id := by
  have hp := powerset_mono.mpr (subset_insert y c)
  have hc (A) (ha : A ∈ c.powerset) :
      c \ A ∈ c.powerset ∧ (c \ A).sum id + A.sum id = c.sum id :=
    ⟨mem_powerset.mpr sdiff_subset, sum_sdiff (mem_powerset.mp ha)⟩
  have hx (A) (ha : A ∈ c.powerset) :
      (insert y A).sum id = y + A.sum id :=
    sum_insert (show y ∉ A from fun h => hy (mem_powerset.mp ha h))
  constructor
  · intro h
    have hu := (hg _).mp h
    refine ⟨(hg c).mpr (fun A hA B hB => hu A (hp hA) B (hp hB)),?_⟩
    intro A hA B hB he
    obtain ⟨ha,hs⟩ := hc A hA
    have hi : insert y (c \ A) ∈ (insert y c).powerset :=
      mem_powerset.mpr (insert_subset_insert y (mem_powerset.mp ha))
    have ht := hu _ hi _ (hp hB) (by rw [hx _ ha]; omega)
    exact hy (mem_powerset.mp hB (ht ▸ mem_insert_self _ _))
  rintro ⟨h,hf⟩
  have hu := (hg _).mp h
  have hm (A) (ha : A ∈ c.powerset) (B) (hb : B ∈ c.powerset) :
      (insert y A).sum id ≠ B.sum id := by
    obtain ⟨hh,hs⟩ := hc A ha
    intro he
    rw [hx A ha] at he
    exact hf _ hh _ hb (by omega)
  apply (hg _).mpr
  intro A hA B hB he
  rw [powerset_insert, mem_union,mem_image] at hA hB
  rcases hA with ha|⟨A,ha,rfl⟩ <;> rcases hB with hb|⟨B,hb,rfl⟩
  · exact hu _ ha _ hb he
  · exact (hm _ hb _ ha he.symm).elim
  · exact (hm _ ha _ hb he).elim
  rw [hx _ ha,hx _ hb] at he
  rw [hu _ ha _ hb (by omega)]

lemma rooted_card (G : Finset ℕ → Prop) [DecidablePred G] (hg : ∀ s, G s ↔ ∀ A ∈ s.powerset, ∀ B ∈ s.powerset, A.sum id = B.sum id → A = B)
    (k n w : ℕ) (hw : w ≤ n+1) :
    (((Icc 1 w).powerset.filter fun s => s.sum id = w ∧ G s).filter
      fun s => s.card = k+1).card = ((Icc 1 (n+1)).powerset.filter fun c => c.card = k ∧ G c ∧
      c.sum id < w ∧ (∀ z ∈ c, z + c.sum id < w) ∧
      (∀ A ∈ c.powerset, ∀ B ∈ c.powerset, A.sum id + B.sum id ≠ w)).card := by
  symm
  let f (c : Finset ℕ) := insert (w - c.sum id) c
  apply card_bij (fun c _ => f c)
  · intro c hc
    obtain ⟨hc,hk,hg0,hs,hm,hf⟩ := mem_filter.mp hc
    have hy : w - c.sum id ∉ c := by intro h; have := hm _ h; omega
    simp only [mem_filter,mem_powerset,f]
    refine ⟨⟨insert_subset (mem_Icc.mpr (by omega)) ?_,?_,?_⟩,?_⟩
    · intro z hz
      have := hm z hz
      exact mem_Icc.mpr ⟨(mem_Icc.mp (mem_powerset.mp hc hz)).1, by omega⟩
    · rw [sum_insert hy,id_eq]; exact Nat.sub_add_cancel hs.le
    · rw [extension G hg c hy,Nat.sub_add_cancel hs.le]
      exact ⟨hg0,hf⟩
    rw [card_insert_of_notMem hy,hk]
  · intro c hc d hd he
    obtain ⟨_,_,_,hc',hcm,_⟩ := mem_filter.mp hc
    obtain ⟨_,_,_,hd',hdm,_⟩ := mem_filter.mp hd
    change f c = f d at he
    have hy : w - c.sum id = w - d.sum id := by
      by_contra hn
      have h₁ : w - c.sum id ∈ d := (mem_insert.mp
        (show w - c.sum id ∈ f d by rw [← he]; exact mem_insert_self _ _)).resolve_left hn
      have h₂ : w - d.sum id ∈ c := (mem_insert.mp
        (show w - d.sum id ∈ f c by rw [he]; exact mem_insert_self _ _)).resolve_left (Ne.symm hn)
      have := hcm _ h₂
      have := hdm _ h₁
      omega
    have h₁ : w - c.sum id ∉ c := by intro h;have := hcm _ h;omega
    have h₂ : w - d.sum id ∉ d := by intro h;have := hdm _ h;omega
    have ht := congrArg (fun s : Finset ℕ => s.erase (w - c.sum id)) he
    change (insert _ c).erase _ = (insert _ d).erase _ at ht
    rw [erase_insert h₁,hy,erase_insert h₂] at ht
    exact ht
  intro s hs
  obtain ⟨⟨hi,he,hg0⟩,hk⟩ := mem_filter.mp hs |>.imp_left mem_filter.mp
  have h0 := card_pos.mp (by omega : 0 < s.card)
  let y := s.max' h0
  let c := s.erase y
  have hy : y ∈ s := max'_mem s _
  have hx : y ∉ c := notMem_erase _ _
  have hys : insert y c = s := insert_erase hy
  have hu : y + c.sum id = w := by simpa [sum_insert hx] using (hys.symm ▸ he : (insert y c).sum id = w)
  have hp := (mem_Icc.mp (mem_powerset.mp hi hy)).1
  have hg1 : G (insert y c) := by rwa [hys]
  obtain ⟨hh,hf⟩ := (extension G hg c hx).mp hg1
  rw [hu] at hf
  have hcs : c ⊆ s := erase_subset _ _
  refine ⟨c,mem_filter.mpr ⟨mem_powerset.mpr ?_,?_,hh,by omega,?_,hf⟩,?_⟩
  · intro z hz
    obtain ⟨h₁,h₂⟩ := mem_Icc.mp (mem_powerset.mp hi (hcs hz))
    exact mem_Icc.mpr ⟨h₁,le_trans h₂ hw⟩
  · rw [show c = s.erase y from rfl,card_erase_of_mem hy,hk,Nat.add_sub_cancel]
  · intro z hz
    have h₁ : z ≤ y := le_max' s _ (hcs hz)
    have h₂ : z ≠ y := (mem_erase.mp hz).1
    omega
  unfold f
  rw [show w - c.sum id = y by omega,hys]

lemma reflect (c : Finset ℕ) (u v : ℕ) (h : u+v = 2*c.sum id) :
    (∀ A ∈ c.powerset, ∀ B ∈ c.powerset, A.sum id + B.sum id ≠ u) ↔
    (∀ A ∈ c.powerset, ∀ B ∈ c.powerset, A.sum id + B.sum id ≠ v) := by
  have aux (x y : ℕ) (he : x+y = 2*c.sum id)
      (hx : ∀ A ∈ c.powerset, ∀ B ∈ c.powerset, A.sum id + B.sum id ≠ x)
      (A) (ha : A ∈ c.powerset) (B) (hb : B ∈ c.powerset) : A.sum id + B.sum id ≠ y := by
    have ha' : (c \ A).sum id + A.sum id = c.sum id := sum_sdiff (mem_powerset.mp ha)
    have hb' : (c \ B).sum id + B.sum id = c.sum id := sum_sdiff (mem_powerset.mp hb)
    have h' := hx (c \ A) (mem_powerset.mpr sdiff_subset) (c \ B) (mem_powerset.mpr sdiff_subset)
    omega
  exact ⟨aux u v h, aux v u (by omega)⟩

/-- Delete the largest part. Both totals can use a single pool, since a
    would-be repeated largest part is already a collision. -/
lemma shared_pool (G : Finset ℕ → Prop) [DecidablePred G]
    (hg : ∀ s, G s ↔ ∀ A ∈ s.powerset, ∀ B ∈ s.powerset, A.sum id = B.sum id → A = B)
    (k m w : ℕ) (hw : w ≤ 2*m) (hw' : 2*m ≤ w+1) :
    let B := (Icc 1 (2*m+1)).powerset.filter fun c => c.card = k ∧ G c ∧
      c.sum id < 2*m ∧ (∀ z ∈ c, z + c.sum id < 2*m)
    (((Icc 1 w).powerset.filter fun s => s.sum id = w ∧ G s).filter
      fun s => s.card = k+1).card =
    (B.filter fun c => ∀ A ∈ c.powerset, ∀ D ∈ c.powerset, A.sum id + D.sum id ≠ w).card := by
  intro B
  rw [rooted_card G hg k (2*m) w (by omega)]
  apply congrArg Finset.card
  ext c
  simp only [B, mem_filter]
  constructor
  · rintro ⟨hc,hk,hg',hs,hm,hf⟩
    exact ⟨⟨hc,hk,hg',by omega,fun z hz => (hm z hz).trans_le hw⟩,hf⟩
  · rintro ⟨⟨hc,hk,hg',hs,hm⟩,hf⟩
    have hfull : c ∈ c.powerset := mem_powerset.mpr (Subset.refl _)
    have ht := hf ∅ (mem_powerset.mpr (empty_subset _)) c hfull
    rw [sum_empty,zero_add] at ht
    refine ⟨hc,hk,hg',by omega,?_,hf⟩
    intro z hz
    have h := hf {z} (mem_powerset.mpr (singleton_subset_iff.mpr hz)) c hfull
    rw [sum_singleton,id_eq] at h
    have := hm z hz
    omega

/-- Cancel the cores which work for both totals. Reflect the two remaining
    tests about the sum of the core, bringing them down to consecutive deficits. -/
theorem boundary_identity (G : Finset ℕ → Prop) [DecidablePred G]
    (hg : ∀ s, G s ↔ ∀ A ∈ s.powerset, ∀ B ∈ s.powerset, A.sum id = B.sum id → A = B)
    (k m : ℕ) (hm : 0 < m) :
    let D := fun w => (((Icc 1 w).powerset.filter fun s => s.sum id = w ∧ G s).filter
      fun s => s.card = k+1).card
    let C := (Icc 1 (2*m+1)).powerset.filter fun c => c.card = k ∧ G c ∧
      c.sum id < 2*m ∧ (∀ z ∈ c, z + c.sum id < 2*m) ∧ m ≤ c.sum id
    let miss := fun (c : Finset ℕ) i => ∀ A ∈ c.powerset, ∀ B ∈ c.powerset,
      A.sum id + B.sum id ≠ 2*(c.sum id-m)+i
    D (2*m) + (C.filter fun c => miss c 1 ∧ ¬miss c 0).card =
    D (2*m-1) + (C.filter fun c => miss c 0 ∧ ¬miss c 1).card := by
  intro D C miss
  let B := (Icc 1 (2*m+1)).powerset.filter fun c => c.card = k ∧ G c ∧
    c.sum id < 2*m ∧ (∀ z ∈ c, z + c.sum id < 2*m)
  let ok := fun w (c : Finset ℕ) => ∀ A ∈ c.powerset, ∀ U ∈ c.powerset, A.sum id + U.sum id ≠ w
  let both := B.filter fun c => ok (2*m) c ∧ ok (2*m-1) c
  have split_count (i : ℕ) (hi : i ≤ 1) :
      D (2*m-i) = both.card + (C.filter fun c => miss c i ∧ ¬miss c (1-i)).card := by
    rw [show D (2*m-i) = (B.filter (ok (2*m-i))).card from
      shared_pool G hg k m _ (by omega) (by omega)]
    let S := B.filter (ok (2*m-i))
    have common : S.filter (ok (2*m-(1-i))) = both := by
      ext c
      simp only [S,both,mem_filter]
      rcases (by omega : i = 0 ∨ i = 1) with rfl|rfl <;> simp [and_assoc,and_comm,and_left_comm]
    have only_one : (S.filter fun c => ¬ok (2*m-(1-i)) c) =
        (C.filter fun c => miss c i ∧ ¬miss c (1-i)) := by
      ext c
      simp only [S,B,C,mem_filter]
      by_cases h : m ≤ c.sum id
      · have swap (j : ℕ) (hj : j ≤ 1) : ok (2*m-j) c ↔ miss c j :=
          reflect c _ _ (by omega)
        rw [swap i hi,swap (1-i) (by omega)]
        simp only [h,and_true,and_assoc]
      · have he : ok (2*m-(1-i)) c := by
          intro A ha U hu
          have h₁ : A.sum id ≤ c.sum id := sum_le_sum_of_subset (mem_powerset.mp ha)
          have h₂ : U.sum id ≤ c.sum id := sum_le_sum_of_subset (mem_powerset.mp hu)
          omega
        simp only [he,h,not_true_eq_false,and_false,false_and]
    have ht := card_filter_add_card_filter_not (s:=S) (ok (2*m-(1-i)))
    rw [common,only_one] at ht
    exact ht.symm
  have he := split_count 0 (by decide)
  simp only [Nat.sub_zero] at he
  have ho := split_count 1 (by decide)
  rw [he,ho,Nat.sub_self, add_assoc, add_assoc, add_comm (_ : ℕ) (C.filter fun c => miss c 1 ∧ ¬miss c 0).card]

/-- At most one even set with no dominant part near the minimum.
    A possible exception occurs at excess nine. -/
def H1 : Prop :=
  ∀ k m : ℕ, 6 ≤ k → m ≤ 2^k+5 →
    let E := fun (s : Finset ℕ) => s.card = k+1 ∧ s.sum id = 2*m ∧
      (∀ A ∈ s.powerset, ∀ B ∈ s.powerset, A.sum id = B.sum id → A = B) ∧
      (∀ z ∈ s, z ≤ m)
    ∀ s t : Finset ℕ, E s → E t → m = 2^k+4 ∧ s = t

/-- Five-part cores, governing exactly six parts. -/
def H2 : Prop :=
  let G := fun (s : Finset ℕ) => ∀ A ∈ s.powerset, ∀ B ∈ s.powerset,
      A.sum id = B.sum id → A = B
  ∀ m : ℕ, 0 < m →
    let k := 5
    let C := (Icc 1 (2*m+1)).powerset.filter fun c => c.card = k ∧ G c ∧
      c.sum id < 2*m ∧ (∀ z ∈ c, z + c.sum id < 2*m) ∧ m ≤ c.sum id
    let miss := fun (c : Finset ℕ) i => ∀ A ∈ c.powerset, ∀ B ∈ c.powerset,
      A.sum id + B.sum id ≠ 2*(c.sum id-m)+i
    (C.filter fun c => miss c 0 ∧ ¬miss c 1).card ≤
    (C.filter fun c => miss c 1 ∧ ¬miss c 0).card

/-- Larger cores beyond the near-minimum range. -/
def H3 : Prop :=
  let G := fun (s : Finset ℕ) => ∀ A ∈ s.powerset, ∀ B ∈ s.powerset,
      A.sum id = B.sum id → A = B
  ∀ k m : ℕ, 6 ≤ k → 2^k+6 ≤ m →
    let C := (Icc 1 (2*m+1)).powerset.filter fun c => c.card = k ∧ G c ∧
      c.sum id < 2*m ∧ (∀ z ∈ c, z + c.sum id < 2*m) ∧ m ≤ c.sum id
    let miss := fun (c : Finset ℕ) i => ∀ A ∈ c.powerset, ∀ B ∈ c.powerset,
      A.sum id + B.sum id ≠ 2*(c.sum id-m)+i
    (C.filter fun c => miss c 0 ∧ ¬miss c 1).card ≤
    (C.filter fun c => miss c 1 ∧ ¬miss c 0).card

-- If 1 is absent, no subset misses the whole sum by exactly 1.
lemma insert_near_total {c : Finset ℕ} {x : ℕ} (hx : x ∉ c)
    (hc : ∀ z ∈ c, 1 < z)
    (hs : ∀ A ∈ c.powerset, ∀ B ∈ c.powerset, A.sum id = B.sum id → A = B)
    (h : c.sum id = x + 1 ∨ c.sum id < x) :
    ∀ A ∈ (insert x c).powerset, ∀ B ∈ (insert x c).powerset, A.sum id = B.sum id → A = B := by
  have gap (A : Finset ℕ) (ha : A ⊆ c) : A.sum id ≠ 1 := by
    rcases eq_empty_or_nonempty A with rfl | ⟨a,ha'⟩
    · simp
    have h₁ : a ≤ A.sum id := single_le_sum (f := id) (fun _ _ => Nat.zero_le _) ha'
    exact (lt_of_lt_of_le (hc a (ha ha')) h₁).ne'
  have plus (A) (ha : A ∈ c.powerset) : (insert x A).sum id = x + A.sum id :=
    sum_insert (show x ∉ A from fun h => hx (mem_powerset.mp ha h))
  have sep (A) (ha : A ∈ c.powerset) (B) (hb : B ∈ c.powerset) :
      (insert x A).sum id ≠ B.sum id := by
    rw [plus A ha]
    have h₁ := gap A (mem_powerset.mp ha)
    have h₂ := gap (c \ B) sdiff_subset
    have h₃ : (c \ B).sum id + B.sum id = c.sum id := sum_sdiff (mem_powerset.mp hb)
    omega
  intro A hA B hB he
  rw [powerset_insert, mem_union, mem_image] at hA hB
  rcases hA with ha|⟨A,ha,rfl⟩ <;> rcases hB with hb|⟨B,hb,rfl⟩
  · exact hs _ ha _ hb he
  · exact (sep _ hb _ ha he.symm).elim
  · exact (sep _ ha _ hb he).elim
  rw [plus _ ha, plus _ hb] at he
  rw [hs _ ha _ hb (Nat.add_left_cancel he)]

-- Starting from {2,3}, append the powers of two from 4 through 2^(k-1).
lemma odd_base (k : ℕ) (hk : 2 ≤ k) :
    ∃ c : Finset ℕ, c.card = k ∧ c.sum id = 2^k + 1 ∧
      (∀ A ∈ c.powerset, ∀ B ∈ c.powerset, A.sum id = B.sum id → A = B) ∧
      (∀ z ∈ c, 1 < z ∧ z < 2^k) := by
  induction k, hk using Nat.le_induction with
  | base => exact ⟨{2,3}, by decide +kernel⟩
  | succ k hk ih =>
    obtain ⟨c, hc, ht, hs, hr⟩ := ih
    have hx : 2^k ∉ c := fun h => (hr _ h).2.false
    have hp : 2^2 ≤ (2:ℕ)^k := Nat.pow_le_pow_right (by decide) hk
    refine ⟨insert (2^k) c, ?_, ?_, insert_near_total hx (fun z hz => (hr z hz).1) hs (.inl ht), ?_⟩
    · rw [card_insert_of_notMem hx, hc]
    · rw [sum_insert hx, id_eq, ht, pow_succ]
      omega
    · intro z hz
      rw [pow_succ]
      rcases mem_insert.mp hz with rfl | h
      · omega
      · have := hr z h
        omega

theorem odd_witness (k : ℕ) (hk : 6 ≤ k) :
    ∃ c : Finset ℕ, c.card = k ∧ c.sum id = 2^k + 4 ∧
      (∀ A ∈ c.powerset, ∀ B ∈ c.powerset, A.sum id = B.sum id → A = B) ∧
      (∀ z ∈ c, 1 < z ∧ z < 2^k+3) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  obtain ⟨c, hc, ht, hs, hr⟩ := odd_base k (by omega)
  have hx : 2^k+3 ∉ c := by intro h; have := (hr _ h).2; omega
  have hp : 0 < (2:ℕ)^k := Nat.pow_pos (by decide)
  refine ⟨insert (2^k+3) c, ?_, ?_, insert_near_total hx (fun z hz => (hr z hz).1) hs (.inr (by omega)), ?_⟩
  · rw [card_insert_of_notMem hx, hc]
  · rw [sum_insert hx, id_eq, ht, pow_succ]
    omega
  · intro z hz
    rw [pow_succ]
    rcases mem_insert.mp hz with rfl | h
    · omega
    · have := hr z h
      omega

lemma small_boundary (h1 : H1) (k m : ℕ) (hk : 6 ≤ k) (hm : m ≤ 2^k+5) :
    let G := fun (s : Finset ℕ) => ∀ A ∈ s.powerset, ∀ B ∈ s.powerset,
      A.sum id = B.sum id → A = B
    let C := (Icc 1 (2*m+1)).powerset.filter fun c => c.card = k ∧ G c ∧
      c.sum id < 2*m ∧ (∀ z ∈ c, z + c.sum id < 2*m) ∧ m ≤ c.sum id
    let miss := fun (c : Finset ℕ) i => ∀ A ∈ c.powerset, ∀ B ∈ c.powerset,
      A.sum id + B.sum id ≠ 2*(c.sum id-m)+i
    (C.filter fun c => miss c 0 ∧ ¬miss c 1).card ≤
    (C.filter fun c => miss c 1 ∧ ¬miss c 0).card := by
  intro G C miss
  let L := C.filter fun c => miss c 0 ∧ ¬miss c 1
  let R := C.filter fun c => miss c 1 ∧ ¬miss c 0
  let y := fun c : Finset ℕ => 2*m - c.sum id
  let f := fun c : Finset ℕ => insert (y c) c
  have aux (c : Finset ℕ) (hc : c ∈ L) :
      ((f c).card = k+1 ∧ (f c).sum id = 2*m ∧ G (f c) ∧ (∀ z ∈ f c, z ≤ m)) ∧
      y c ∉ c ∧ ∀ z ∈ c, z < y c := by
    obtain ⟨hC,he,_⟩ := mem_filter.mp hc
    obtain ⟨_,hc',hg,hs,hz,hl⟩ := mem_filter.mp hC
    have hh (z) (ha : z ∈ c) : z < y c := by have := hz z ha; unfold y; omega
    have hy : y c ∉ c := fun h => (hh _ h).false
    have hsum : y c + c.sum id = 2*m := Nat.sub_add_cancel hs.le
    refine ⟨⟨?_,?_,?_,?_⟩,hy,hh⟩
    · rw [show f c = insert (y c) c from rfl, card_insert_of_notMem hy,hc']
    · unfold f; rw [sum_insert hy]; exact hsum
    · unfold f
      rw [extension G (fun _ => Iff.rfl) c hy, hsum]
      exact ⟨hg, (reflect c (2*m) (2*(c.sum id-m)+0) (by omega)).mpr he⟩
    · intro z hz'
      rcases mem_insert.mp hz' with rfl | ha
      · omega
      · have := hh _ ha; omega
  have uniq (c : Finset ℕ) (hc : c ∈ L) (d : Finset ℕ) (hd : d ∈ L) :
      m = 2^k+4 ∧ c = d := by
    obtain ⟨fc,cy,cm⟩ := aux c hc
    obtain ⟨fd,dy,dm⟩ := aux d hd
    obtain ⟨he,eq⟩ := h1 k m hk hm (f c) (f d) fc fd
    have ey : y c = y d := by
      by_contra ne
      have h : y c ∈ f d := eq ▸ mem_insert_self _ _
      have h' : y d ∈ f c := eq.symm ▸ mem_insert_self _ _
      exact (cm _ ((mem_insert.mp h').resolve_left (Ne.symm ne))).not_ge
        (dm _ ((mem_insert.mp h).resolve_left ne)).le
    have e := congrArg (fun s => s.erase (y c)) eq
    change (insert (y c) c).erase (y c) = (insert (y d) d).erase (y c) at e
    rw [erase_insert cy,ey,erase_insert dy] at e
    exact ⟨he,e⟩
  change L.card ≤ R.card
  rcases eq_empty_or_nonempty L with he | ⟨b,hb⟩
  · simp [he]
  have hq : m = 2^k+4 := (uniq b hb b hb).1
  have hu : L.card ≤ 1 := card_le_one.mpr (fun c hc d hd => (uniq c hc d hd).2)
  apply hu.trans
  apply card_pos.mpr
  obtain ⟨c,hc,hs,hg,hz⟩ := odd_witness k hk
  have hC : c ∈ C := by
    refine mem_filter.mpr ⟨mem_powerset.mpr ?_,hc,hg,?_,?_,?_⟩
    · intro z ha
      have := hz z ha
      exact mem_Icc.mpr (by omega)
    · rw [hs,hq,two_mul]
      exact Nat.lt_add_of_pos_right (Nat.succ_pos _)
    · intro z ha
      have := hz z ha
      omega
    · rw [hs,hq]
  refine ⟨c,mem_filter.mpr ⟨hC,?_,?_⟩⟩
  · have gap (A) (ha : A ∈ c.powerset) : A.sum id = 0 ∨ 1 < A.sum id := by
      rcases eq_empty_or_nonempty A with rfl | ⟨a,ha'⟩
      · simp
      exact Or.inr ((hz a (mem_powerset.mp ha ha')).1.trans_le
        (single_le_sum (f := id) (fun _ _ => Nat.zero_le _) ha'))
    intro A ha B hb'
    have := gap A ha
    have := gap B hb'
    omega
  · intro h
    exact h ∅ (mem_powerset.mpr (empty_subset _)) ∅ (mem_powerset.mpr (empty_subset _))
      (by rw [sum_empty]; omega)

end SixParts

/-!
# Classification of the even sets without a dominant part

The lemmas through above_half adapt @a458312's proof through 2^j + 6.
Source: https://github.com/lefttosolve2/open-math-agents/blob/37cf5ad9188bc02b91c8c31ffb3a2188c1ba3963/proofs/oeis-a275972.R2.H3.R1.H2.lean
Apache License 2.0, copyright 2026 Guillaume Baud and the Left to Solve contributors.

For j ≥ 7 we extend the range by two even totals. At 2^j + 8 the
subset sums of the core uniquely determine it. At 2^j + 10 the
remaining patterns of missing sums lead to collisions.
-/

/-! An integral form of the second moment bound with the forbidden central value removed. -/
namespace BagEnergy
open Finset
noncomputable section
open scoped Classical
variable {s : Finset ℕ} {m q n k : ℕ}

def total (s : Finset ℕ) := s.sum id
def hit (s : Finset ℕ) := s.powerset.image total
def strict (s : Finset ℕ) := ∀ A ∈ s.powerset, ∀ B ∈ s.powerset, total A = total B → A = B

theorem hit_card (h : strict s) : (hit s).card = 2^s.card := by
  rw [hit,card_image_of_injOn,card_powerset]
  exact fun A ha B hb => h A ha B hb

theorem sum_mono {A B : Finset ℕ} (h : A ⊆ B) : total A ≤ total B :=
  sum_le_sum_of_subset h

theorem hit_le {x : ℕ} (h : x ∈ hit s) : x ≤ total s := by
  obtain ⟨A,ha,rfl⟩ := mem_image.mp h
  exact sum_mono (mem_powerset.mp ha)

theorem no_middle (h : strict s) (hs : s.Nonempty) (he : total s = 2*m) :
    m ∉ hit s := by
  intro hm
  obtain ⟨A,hA,hv⟩ := mem_image.mp hm
  have ha := mem_powerset.mp hA
  have hb : s \ A ∈ s.powerset := mem_powerset.mpr sdiff_subset
  have ht : total (s \ A) + total A = total s := sum_sdiff ha
  have hu := h (s \ A) hb A hA (by omega)
  obtain ⟨a,ha⟩ := hs
  have := Finset.ext_iff.mp hu a
  simp [ha] at this

theorem squares (s : Finset ℕ) :
    ∑ A ∈ s.powerset, (2*(total A:ℤ) - total s)^2 =
      (2:ℤ)^s.card * (∑ i ∈ s, (i:ℤ)^2) := by
  induction s using Finset.induction_on with
  | empty => simp [total]
  | @insert a s ha ih =>
    rw [sum_powerset_insert ha,← sum_add_distrib,card_insert_of_notMem ha,sum_insert ha]
    have hm : total (insert a s) = a + total s := sum_insert ha
    calc
      _ = ∑ A ∈ s.powerset,
          (2*((2*(total A:ℤ) - total s)^2) + 2*(a:ℤ)^2) := by
        apply sum_congr rfl
        intro A hA
        have hn : a ∉ A := fun h => ha (mem_powerset.mp hA h)
        have hh : total (insert a A) = a + total A := sum_insert hn
        rw [hm,hh]
        push_cast
        ring
      _ = _ := by
        rw [sum_add_distrib,← mul_sum,ih,sum_const,card_powerset,nsmul_eq_mul]
        push_cast
        ring

theorem square_sum (q : ℕ) :
    6 * (∑ i ∈ range q, ((i:ℤ)+1)^2) = q*(q+1:ℤ)*(2*q+1:ℤ) := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [sum_range_succ]
    push_cast
    linarith

theorem compare_sums (S T : Finset ℕ) (f : ℕ → ℤ) (c : ℤ)
    (hc : S.card = T.card) (hu : ∀ i ∈ S, f i ≤ c) (hl : ∀ i ∈ T, i ∉ S → c ≤ f i) :
    ∑ i ∈ S, f i ≤ ∑ i ∈ T, f i := by
  have hcard : (S \ T).card = (T \ S).card := by rw [card_sdiff,card_sdiff,hc,inter_comm]
  have h1 : (∑ i ∈ S \ T, f i) ≤ (∑ i ∈ T \ S, f i) := by
    calc
      _ ≤ ∑ _i ∈ S \ T, c := sum_le_sum fun i hi => hu i (mem_sdiff.mp hi).1
      _ = ∑ _i ∈ T \ S, c := by simp only [sum_const,hcard]
      _ ≤ _ := sum_le_sum fun i hi => hl i (mem_sdiff.mp hi).1 (mem_sdiff.mp hi).2
  have h2 : (∑ i ∈ S \ T, f i) + (∑ i ∈ S ∩ T, f i) = ∑ i ∈ S, f i := by
    simpa using sum_sdiff (f := f) (inter_subset_left (s₁ := S) (s₂ := T))
  have h3 : (∑ i ∈ T \ S, f i) + (∑ i ∈ S ∩ T, f i) = ∑ i ∈ T, f i := by
    simpa using sum_sdiff (f := f) (inter_subset_right (s₁ := S) (s₂ := T))
  linarith only [h1,h2,h3]

theorem near_center (T : Finset ℕ) (hm : q ≤ m) (hc : T.card = 2*q) (h0 : m ∉ T) :
    (2*q:ℤ) * (2*q+1:ℤ) * (2*q+2:ℤ) ≤
      3 * ∑ i ∈ T, (2*(i:ℤ) - ↑(2*m:ℕ))^2 := by
  let f (t : ℕ) : ℤ := (2*(t:ℤ) - ↑(2*m:ℕ))^2
  let l (i : ℕ) := m-1-i
  let r (i : ℕ) := m+1+i
  let L := (range q).image l
  let R := (range q).image r
  have hl : Set.InjOn l ↑(range q) := by
    intro a ha b hb he
    have := mem_range.mp ha
    have := mem_range.mp hb
    unfold l at he
    omega
  have hr : Set.InjOn r ↑(range q) := by
    intro a _ b _ he
    unfold r at he
    omega
  have hd : Disjoint L R := by
    rw [disjoint_left]
    intro t ht ht'
    obtain ⟨a,ha,rfl⟩ := mem_image.mp ht
    obtain ⟨b,hb,hb'⟩ := mem_image.mp ht'
    unfold l r at hb'
    omega
  have hcard : (L ∪ R).card = T.card := by
    rw [card_union_of_disjoint hd, hc, show L.card = q by unfold L; rw [card_image_of_injOn hl,card_range],
      show R.card = q by unfold R; rw [card_image_of_injOn hr,card_range],two_mul]
  have fl (i : ℕ) (hi : i ∈ range q) : f (l i) = 4*((i:ℤ)+1)^2 := by
    have h : (l i : ℤ) = m-1-(i:ℤ) := by have := mem_range.mp hi; unfold l; omega
    unfold f
    rw [h]; push_cast; ring
  have fr (i : ℕ) (hi : i ∈ range q) : f (r i) = 4*((i:ℤ)+1)^2 := by
    unfold f r; push_cast; ring
  have hmin : ∑ i ∈ L ∪ R, f i ≤ ∑ i ∈ T, f i := by
    apply compare_sums _ _ _ (4*(q:ℤ)^2) hcard
    · intro t ht
      rcases mem_union.mp ht with hh|hh
      · obtain ⟨i,hi,rfl⟩ := mem_image.mp hh
        rw [fl i hi]
        have := mem_range.mp hi
        gcongr; omega
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hh
      rw [fr i hi]
      have := mem_range.mp hi
      gcongr; omega
    intro t ht hh
    have htm : t ≠ m := fun e => h0 (e ▸ ht)
    have hu : (2*(q:ℤ)) ≤ |2*(t:ℤ) - ↑(2*m:ℕ)| := by
      by_contra! hbad
      obtain ⟨h₁,h₂⟩ := abs_lt.mp hbad
      apply hh
      by_cases he : t < m
      · exact mem_union_left _ (mem_image.mpr ⟨m-1-t,mem_range.mpr (by omega),
          by unfold l; omega⟩)
      exact mem_union_right _ (mem_image.mpr ⟨t-(m+1),mem_range.mpr (by omega),
        by unfold r; omega⟩)
    have hh2 := pow_le_pow_left₀ (by positivity) hu 2
    rw [sq_abs] at hh2
    unfold f
    linarith only [hh2]
  rw [sum_union hd,show L = (range q).image l from rfl,show R = (range q).image r from rfl,
    sum_image hl,sum_image hr,sum_congr rfl fl,sum_congr rfl fr,← mul_sum] at hmin
  change _ ≤ 3 * ∑ i ∈ T, f i
  linarith only [hmin,square_sum q]

end
end BagEnergy

namespace BagEnergy
open Finset
noncomputable section
open scoped Classical
variable {s : Finset ℕ} {m q n k : ℕ}

theorem variance (h : strict s) (hs : s.Nonempty) (he : total s = 2*m) :
    (2^s.card + 1)*(2^s.card + 2) ≤ 3 * ∑ i ∈ s, i^2 := by
  let q := 2^(s.card-1)
  have heq : 2^s.card = 2*q := by
    have hc := card_pos.mpr hs
    dsimp [q]
    rw [← pow_succ',Nat.sub_add_cancel hc]
  have hc : (hit s).card = 2*q := (hit_card h).trans heq
  have hm : q ≤ m := by
    have hu : hit s ⊆ range (2*m+1) :=
      fun x hx => mem_range.mpr (Nat.lt_succ_of_le ((hit_le hx).trans he.le))
    have ht := card_le_card hu
    rw [hc,card_range] at ht
    omega
  have hu := near_center _ hm hc (no_middle h hs he)
  have hp : Set.InjOn total ↑s.powerset := fun A ha B hb => h A ha B hb
  rw [← he,hit,sum_image hp,squares] at hu
  have hd : (2*(q:ℤ)) = (2:ℤ)^s.card := by exact_mod_cast heq.symm
  rw [hd,mul_assoc, mul_left_comm (3:ℤ)] at hu
  have hu' := le_of_mul_le_mul_left hu (by positivity)
  exact_mod_cast hu'

theorem split_hit (h : strict s) {a : ℕ} (ha : a ∈ s) :
    (hit (s.erase a)).card = 2^(s.card-1) ∧
    (∀ x ∈ hit (s.erase a), x ∈ hit s ∧ x+a ∈ hit s ∧ x+a ∉ hit (s.erase a)) := by
  have hu : (s.erase a).powerset ⊆ s.powerset := powerset_mono.mpr (erase_subset _ _)
  have hf : strict (s.erase a) := fun A hA B hB => h A (hu hA) B (hu hB)
  refine ⟨by rw [hit_card hf, card_erase_of_mem ha],?_⟩
  intro x hx
  obtain ⟨A,hA,rfl⟩ := mem_image.mp hx
  obtain ⟨hAs,hAn⟩ := subset_erase.mp (mem_powerset.mp hA)
  have hB : insert a A ∈ s.powerset := mem_powerset.mpr (insert_subset ha hAs)
  have he : total (insert a A) = total A + a := by
    unfold total
    rw [sum_insert hAn, id_eq,add_comm]
  refine ⟨mem_image.mpr ⟨A,hu hA,rfl⟩,mem_image.mpr ⟨insert a A,hB,he⟩,?_⟩
  intro hy
  obtain ⟨B,hB',hT⟩ := mem_image.mp hy
  have hh := h (insert a A) hB B (hu hB') (he.trans hT.symm)
  exact (subset_erase.mp (mem_powerset.mp hB')).2 (hh ▸ mem_insert_self _ _)

theorem fold_hit (h : strict s) (he : total s = 2*m) {a : ℕ} (ha : a ∈ s)
    (ham : a ≤ m) :
    2^(s.card-1) < a ∨ 2^(s.card-1) + 2*a ≤ 2*m+1 := by
  obtain ⟨hc,hh⟩ := split_hit h ha
  let T := hit (s.erase a)
  let L := T.filter (fun x => x < 2*a)
  let U := T.filter (fun x => ¬ x < 2*a)
  let f (x : ℕ) := if x < a then x else x-a
  have hT (x) (hx : x ∈ T) : x+a ≤ 2*m := (hit_le (hh x hx).2.1).trans he.le
  have hL : Set.MapsTo f ↑L ↑(range a) := by
    intro x hx
    apply mem_range.mpr
    have ht := (mem_filter.mp hx).2
    unfold f
    split <;> omega
  have hf : Set.InjOn f ↑L := by
    intro x hx y hy heq
    have hn := (hh x (mem_filter.mp hx).1).2.2
    have hn' := (hh y (mem_filter.mp hy).1).2.2
    have hx' := (mem_filter.mp hx).1
    have hy' := (mem_filter.mp hy).1
    have hxne : x+a ≠ y := by rintro ht; exact hn (ht.symm ▸ hy')
    have hyne : y+a ≠ x := by rintro ht; exact hn' (ht.symm ▸ hx')
    unfold f at heq
    split_ifs at heq <;> omega
  have hsize : L.card + U.card = 2^(s.card-1) :=
    (card_filter_add_card_filter_not _).trans hc
  by_cases hsmall : 2*m < 3*a
  · left
    have hu : U = ∅ := by
      apply eq_empty_of_forall_notMem
      intro x hx
      obtain ⟨hx,hx'⟩ := mem_filter.mp hx
      have := hT x hx
      omega
    have hmiss := no_middle h ⟨a,ha⟩ he
    have hL' : Set.MapsTo f ↑L ↑((range a).erase (m-a)) := by
      intro x hx
      refine mem_erase.mpr ⟨?_,hL hx⟩
      intro ht
      obtain ⟨hx,_⟩ := mem_filter.mp hx
      unfold f at ht
      split at ht
      · exact hmiss (by rw [show m = x+a by omega]; exact (hh x hx).2.1)
      exact hmiss (by rw [show m = x by omega]; exact (hh x hx).1)
    have hbound := card_le_card_of_injOn f hL' hf
    rw [card_erase_of_mem (mem_range.mpr (by omega : m-a < a)),card_range] at hbound
    rw [hu,card_empty] at hsize
    omega
  right
  have hbound := card_le_card_of_injOn f hL hf
  rw [card_range] at hbound
  have hu : U ⊆ Icc (2*a) (2*m-a) := by
    intro x hx
    obtain ⟨hx,hx'⟩ := mem_filter.mp hx
    have := hT x hx
    exact mem_Icc.mpr (by omega)
  have ht := card_le_card hu
  rw [Nat.card_Icc] at ht
  omega

end
end BagEnergy

namespace BagEnergy
open Finset
variable {s : Finset ℕ} {m q n k : ℕ}

lemma part_le {a : ℕ} (h : a ∈ s) : a ≤ total s :=
  single_le_sum (f := id) (fun _ _ => Nat.zero_le _) h

lemma hit_part {a : ℕ} (h : a ∈ s) : a ∈ hit s :=
  mem_image.mpr ⟨{a},mem_powerset.mpr (singleton_subset_iff.mpr h),by simp [total]⟩

lemma smaller (h : strict s) {t : Finset ℕ} (ht : t ⊆ s) : strict t :=
  fun A ha B hb => h A (powerset_mono.mpr ht ha) B (powerset_mono.mpr ht hb)

/-- A finite certificate of an impossible initial pattern of missing sums.
Each predicted part is indecomposable inside b. A collision, possibly
above the cutoff, proves that this prefix cannot be extended. -/
def certificate (b holes : Finset ℕ) (u : ℕ) : Prop :=
  (∀ a ∈ b, a ≤ u ∧ a ∉ holes ∧ a ∉ hit (b.erase a)) ∧
  (∀ a ∈ range (u+1), a ∉ holes → a ∈ hit b) ∧ (hit b).card < 2^b.card

theorem impossible (h : strict s) (b holes : Finset ℕ) (u : ℕ)
    (hcert : certificate b holes u)
    (hp : ∀ a ≤ u, a ∈ hit s ↔ a ∉ holes) : False := by
  obtain ⟨hc,ha,hb⟩ := hcert
  have he (a : ℕ) (hu : a ≤ u) : a ∈ s ↔ a ∈ b := by
    induction a using Nat.strong_induction_on
    next a ih =>
      constructor
      · intro has
        by_contra han
        have ht := ha a (mem_range.mpr (by omega)) ((hp a hu).mp (hit_part has))
        obtain ⟨A,hA,hv⟩ := mem_image.mp ht
        have hAs : A ⊆ s := by
          intro z hz
          have hzb := mem_powerset.mp hA hz
          have hlt : z < a := lt_of_le_of_ne ((part_le hz).trans hv.le)
            (fun he => han (he ▸ hzb))
          exact (ih z hlt (by omega)).mpr hzb
        have he := h A (mem_powerset.mpr hAs) {a}
          (mem_powerset.mpr (singleton_subset_iff.mpr has)) (by simpa [total] using hv)
        exact han (mem_powerset.mp hA (by rw [he]; simp))
      intro hab
      by_contra han
      obtain ⟨A,hA,hv⟩ := mem_image.mp ((hp a hu).mpr (hc a hab).2.1)
      apply (hc a hab).2.2
      refine mem_image.mpr ⟨A,mem_powerset.mpr ?_,hv⟩
      intro z hz
      have hzs := mem_powerset.mp hA hz
      have hlt : z < a := lt_of_le_of_ne ((part_le hz).trans hv.le)
        (fun he => han (he ▸ hzs))
      exact mem_erase.mpr ⟨hlt.ne,(ih z hlt (by omega)).mp hzs⟩
  have hbs : b ⊆ s := fun a ha => (he a (hc a ha).1).mpr ha
  exact hb.ne (hit_card (smaller h hbs))

set_option maxHeartbeats 1500000 in
theorem ban12 (h : strict s) (hp : ∀ a ≤ 6, a ∈ hit s ↔ a ∉ ({1,2} : Finset ℕ)) : False :=
  impossible h {3,4,5,6} _ _ (by unfold certificate; decide) hp

set_option maxHeartbeats 1500000 in
theorem ban126 (h : strict s) (hp : ∀ a ≤ 11, a ∈ hit s ↔ a ∉ ({1,2,6} : Finset ℕ)) : False :=
  impossible h {3,4,5,10,11} _ _ (by unfold certificate; decide) hp

set_option maxHeartbeats 1500000 in
theorem ban234 (h : strict s) (hp : ∀ a ≤ 11, a ∈ hit s ↔ a ∉ ({2,3,4} : Finset ℕ)) : False :=
  impossible h {1,5,7,9,11} _ _ (by unfold certificate; decide) hp

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2500000 in
theorem ban124 (h : strict s) (hp : ∀ a ≤ 19, a ∈ hit s ↔ a ∉ ({1,2,4} : Finset ℕ)) : False :=
  impossible h {3,5,6,7,17,19} _ _ (by unfold certificate; decide) hp

end BagEnergy

namespace BagEnergy
open Finset
variable {s : Finset ℕ} {m q n k r : ℕ}

def low (s : Finset ℕ) (m : ℕ) := range m \ hit s

lemma mem_low {x : ℕ} : x ∈ low s m ↔ x < m ∧ x ∉ hit s := by
  simp [low]

lemma mirror {x : ℕ} (ht : x ∈ hit s) : total s - x ∈ hit s := by
  obtain ⟨A,hA,rfl⟩ := mem_image.mp ht
  have he : total (s \ A) + total A = total s := sum_sdiff (mem_powerset.mp hA)
  exact mem_image.mpr ⟨s \ A,mem_powerset.mpr sdiff_subset,by omega⟩

lemma high {x : ℕ} (he : total s = 2*m) (hx : x ∈ low s m) :
    m < 2*m-x ∧ 2*m-x ≤ 2*m ∧ 2*m-x ∉ hit s := by
  obtain ⟨h1,h2⟩ := mem_low.mp hx
  refine ⟨by omega,by omega,fun h => h2 ?_⟩
  have := mirror h
  rwa [he,show 2*m-(2*m-x) = x by omega] at this

theorem few (h : strict s) (hs : s.Nonempty) (he : total s = 2*m)
    (hq : 2^s.card = 2*q) (hm : m = q+r) : (low s m).card ≤ r := by
  let L := low s m
  let U := L.image (2*m-·)
  have hc : U.card = L.card := card_image_of_injOn (by
    intro x hx y hy hxy
    have := (mem_low.mp hx).1
    have := (mem_low.mp hy).1
    dsimp at hxy
    omega)
  have hl : Disjoint L U := by
    refine disjoint_left.mpr ?_
    intro x hx hu
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hu
    exact (high he hy).1.not_ge (mem_low.mp hx).1.le
  have hm0 : m ∉ L ∪ U := by
    intro ht
    rcases mem_union.mp ht with hh|hh
    · exact lt_irrefl _ (mem_low.mp hh).1
    obtain ⟨y,hy,hy'⟩ := mem_image.mp hh
    exact (high he hy).1.ne hy'.symm
  have hd : insert m (L ∪ U) ⊆ range (2*m+1) \ hit s := by
    intro x hx
    apply mem_sdiff.mpr
    rw [mem_range]
    rcases mem_insert.mp hx with rfl|hx
    · exact ⟨by omega,no_middle h hs he⟩
    rcases mem_union.mp hx with hh|hh
    · obtain ⟨h1,h2⟩ := mem_low.mp hh
      exact ⟨by omega,h2⟩
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hh
    exact ⟨Nat.lt_succ_of_le (high he hy).2.1,(high he hy).2.2⟩
  have hh : hit s ⊆ range (2*m+1) :=
    fun x hx => mem_range.mpr (Nat.lt_succ_of_le ((hit_le hx).trans he.le))
  have ht := card_le_card hd
  rw [card_insert_of_notMem hm0,card_union_of_disjoint hl,hc,
    card_sdiff_of_subset hh,card_range,hit_card h,hq] at ht
  change L.card ≤ r
  omega

lemma odd_part (h : strict s) (he : total s = 2*m) (hq : m+1 < 2^s.card) :
    ∃ a ∈ s, Odd a := by
  by_contra hbad
  have heven (x) (hx : x ∈ hit s) : Even x := by
    obtain ⟨A,hA,rfl⟩ := mem_image.mp hx
    apply even_iff_two_dvd.mpr
    exact dvd_sum (fun z hz => even_iff_two_dvd.mp
      (Nat.not_odd_iff_even.mp (fun ho => hbad ⟨z,mem_powerset.mp hA hz,ho⟩)))
  have ht : hit s ⊆ (range (m+1)).image (2*·) := by
    intro x hx
    have := (hit_le hx).trans he.le
    obtain ⟨a,ha⟩ := heven x hx
    exact mem_image.mpr ⟨a,mem_range.mpr (by omega),by omega⟩
  have hu := (card_le_card ht).trans card_image_le
  rw [card_range,hit_card h] at hu
  omega

lemma odd_lower (h : strict s) (ha : ∃ a ∈ s, Odd a) :
    2^(s.card-1) ≤ ((hit s).filter fun x => x % 2 = 1).card := by
  obtain ⟨a,ha,hodd⟩ := ha
  obtain ⟨hc,hh⟩ := split_hit h ha
  obtain ⟨t,ht⟩ := hodd
  let f (x : ℕ) := if x % 2 = 1 then x else x+a
  rw [← hc]
  apply card_le_card_of_injOn f
  · intro x hx
    apply mem_filter.mpr
    unfold f
    split
    · exact ⟨(hh x hx).1,by omega⟩
    · exact ⟨(hh x hx).2.1,by omega⟩
  intro x hx y hy heq
  have hx' : x+a ≠ y := by rintro ht; exact (hh x hx).2.2 (ht.symm ▸ hy)
  have hy' : y+a ≠ x := by rintro ht; exact (hh y hy).2.2 (ht.symm ▸ hx)
  unfold f at heq
  split_ifs at heq <;> omega

lemma odd_unique (h : strict s) (hs : s.Nonempty) (he : total s = 2*m)
    (hq : 2^(s.card-1) = q) (hm : m = q+3) (hm' : m % 2 = 1) (hq' : 8 ≤ q)
    {x y : ℕ} (hx : x ∈ low s m) (hy : y ∈ low s m)
    (hxo : x % 2 = 1) (hyo : y % 2 = 1) : x = y := by
  let R := (range m).image (fun i => 2*i+1)
  have f (i : ℕ) (hi : i ≤ 2*m) (ho : i % 2 = 1) : i ∈ R :=
    mem_image.mpr ⟨i/2,mem_range.mpr (by omega),by omega⟩
  let O := (hit s).filter fun z => z % 2 = 1
  have hc : 2^s.card = 2*q := by
    rw [← hq,← pow_succ',Nat.sub_add_cancel (card_pos.mpr hs)]
  have h₀ : q ≤ O.card := hq ▸ odd_lower h (odd_part h he (by omega))
  have h₁ : O ⊆ R := fun z hz => f z ((hit_le (mem_filter.mp hz).1).trans he.le)
    (mem_filter.mp hz).2
  have h₂ : R.card ≤ m := card_image_le.trans (card_range _).le
  obtain ⟨hx',hx''⟩ := mem_low.mp hx
  obtain ⟨hy',hy''⟩ := mem_low.mp hy
  by_contra hn
  let V : Finset ℕ := {x,y,m,2*m-x,2*m-y}
  have hv : V.card = 5 := by
    unfold V
    repeat first | rw [card_insert_of_notMem (by simp only [mem_insert,mem_singleton]; omega)]
                 | rw [card_singleton]
  have hv' : V ⊆ R \ O := by
    intro z hz
    refine mem_sdiff.mpr ⟨f z ?_ ?_,fun hh => ?_⟩
    · simp only [V,mem_insert,mem_singleton] at hz
      omega
    · simp only [V,mem_insert,mem_singleton] at hz
      omega
    have hu := (mem_filter.mp hh).1
    simp only [V,mem_insert,mem_singleton] at hz
    rcases hz with rfl|rfl|rfl|rfl|rfl
    · exact hx'' hu
    · exact hy'' hu
    · exact no_middle h hs he hu
    · exact (high he hx).2.2 hu
    exact (high he hy).2.2 hu
  have := card_le_card hv'
  rw [card_sdiff_of_subset h₁,hv] at this
  omega

end BagEnergy

namespace BagEnergy
open Finset
variable {s : Finset ℕ} {m q n k r a t : ℕ}

lemma zero_hit (s : Finset ℕ) : 0 ∈ hit s :=
  mem_image.mpr ⟨∅,mem_powerset.mpr (empty_subset _),by simp [total]⟩

lemma even_block (h : strict s) (he : total s = 2*m) (ha : a ∈ s)
    (ht : m = a+t) (hl : 2*t < a) {x y : ℕ} (hxy : x+y = 2*t) :
    x ∈ low s m ∨ y ∈ low s m := by
  by_contra! hh
  have hh' (z : ℕ) (hz : z ≤ 2*t) (hn : z ∉ low s m) : z ∈ hit (s.erase a) := by
    have hu : z ∈ hit s := by
      by_contra hu
      exact hn (mem_low.mpr ⟨by omega,hu⟩)
    obtain ⟨A,hA,hv⟩ := mem_image.mp hu
    refine mem_image.mpr ⟨A,mem_powerset.mpr (subset_erase.mpr ⟨mem_powerset.mp hA,?_⟩),hv⟩
    intro hbad
    have := part_le hbad
    omega
  have hx := hh' x (by omega) hh.1
  have hy := hh' y (by omega) hh.2
  have hu := mirror hy
  have hc : total (s.erase a) + a = total s := sum_erase_add _ id ha
  apply ((split_hit h ha).2 x hx).2.2
  rwa [show total (s.erase a) - y = x+a by omega] at hu

lemma block (h : strict s) (he : total s = 2*m) (ha : a ∈ s)
    (ht : m = a+t) (hl : 2*t < a) : t ∈ low s m ∧ 2*t ∈ low s m := by
  have h₁ := even_block h he ha ht hl (show t+t = 2*t by omega)
  have h₂ := even_block h he ha ht hl (show 0 + 2*t = 2*t by omega)
  exact ⟨h₁.elim id id,h₂.resolve_left (fun h => (mem_low.mp h).2 (zero_hit s))⟩

lemma pattern_of_card {L : Finset ℕ} (h1 : L ⊆ low s m) (h2 : (low s m).card ≤ L.card)
    (hu : n < m) : ∀ i ≤ n, i ∈ hit s ↔ i ∉ L := by
  have h := eq_of_subset_of_card_le h1 h2
  intro i hi
  rw [h,mem_low]
  simp [lt_of_le_of_lt hi hu]

lemma exclude2 (h : strict s) (hs : s.Nonempty) (he : total s = 2*m)
    (hq : 2^s.card = 2*q) (hm : m = q+2) (hq' : 8 ≤ q) (ha : q+1 ∈ s) : False := by
  have ht := block h he ha (t := 1) (by omega) (by omega)
  have hl : ({1,2} : Finset ℕ) ⊆ low s m := by
    simp only [insert_subset_iff, singleton_subset_iff]
    exact ht
  exact ban12 h (pattern_of_card hl (by simpa using few h hs he hq hm) (by omega))

lemma exclude3 (h : strict s) (hs : s.Nonempty) (he : total s = 2*m)
    (hq : 2^(s.card-1) = q) (hm : m = q+3) (hm' : m % 2 = 1) (hq' : 32 ≤ q)
    (ha : a ∈ s) (ht : q < a) (hlt : a < m) : False := by
  have hc : 2^s.card = 2*q := by
    rw [← hq,← pow_succ',Nat.sub_add_cancel (card_pos.mpr hs)]
  have hf := few h hs he hc hm
  have h124 (h1 : 1 ∈ low s m) (h2 : 2 ∈ low s m) (h4 : 4 ∈ low s m) : False := by
    have hL : ({1,2,4} : Finset ℕ) ⊆ low s m := by
      simp only [insert_subset_iff,singleton_subset_iff]; exact ⟨h1,h2,h4⟩
    exact ban124 h (pattern_of_card hL (by simpa using hf) (by omega))
  rcases (by omega : a = q+1 ∨ a = q+2) with hy | hy
  · obtain ⟨h2,h4⟩ := block h he ha (t := 2) (by omega) (by omega)
    rcases even_block h he ha (t := 2) (by omega) (by omega)
      (show 1+3 = 2*2 by decide) with h1|h3
    · exact h124 h1 h2 h4
    have hL : ({2,3,4} : Finset ℕ) ⊆ low s m := by
      simp only [insert_subset_iff,singleton_subset_iff]; exact ⟨h2,h3,h4⟩
    exact ban234 h (pattern_of_card hL (by simpa using hf) (by omega))
  obtain ⟨h1,h2⟩ := block h he ha (t := 1) (by omega) (by omega)
  by_cases h4 : 4 ∈ low s m
  · exact h124 h1 h2 h4
  by_cases h6 : 6 ∈ low s m
  · have hL : ({1,2,6} : Finset ℕ) ⊆ low s m := by
      simp only [insert_subset_iff,singleton_subset_iff]; exact ⟨h1,h2,h6⟩
    exact ban126 h (pattern_of_card hL (by simpa using hf) (by omega))
  apply ban12 h
  intro i hi
  simp only [mem_insert,mem_singleton]
  constructor
  · rintro hx (rfl|rfl)
    · exact (mem_low.mp h1).2 hx
    · exact (mem_low.mp h2).2 hx
  intro hne
  by_contra hbad
  have hlow := mem_low.mpr (show i < m ∧ i ∉ hit s from ⟨by omega,hbad⟩)
  rcases (by omega : i = 0 ∨ i = 4 ∨ i = 6 ∨ i % 2 = 1) with rfl|rfl|rfl|ho
  · exact hbad (zero_hit s)
  · exact h4 hlow
  · exact h6 hlow
  exact hne (Or.inl (odd_unique h hs he hq hm hm' (by omega) hlow h1 ho rfl))

end BagEnergy

namespace BagEnergy
open Finset
variable {s : Finset ℕ} {m q n k r a t : ℕ}

lemma minimum (h : strict s) : 2^s.card ≤ total s + 1 := by
  have hc : hit s ⊆ range (total s + 1) :=
    fun z hz => mem_range.mpr (Nat.lt_succ_of_le (hit_le hz))
  simpa only [hit_card h,card_range] using card_le_card hc

lemma four_le (hc : s.card = 4) (hm : ∀ z ∈ s, z ≤ 6) : total s ≤ 18 := by
  have hh : s ⊆ range 7 := fun z hz => mem_range.mpr (Nat.lt_succ_of_le (hm z hz))
  calc
    total s ≤ ∑ z ∈ s, (3+(z-3)) := sum_le_sum (fun z hz => by change z ≤ _; omega)
    _ = 12 + ∑ z ∈ s, (z-3) := by rw [sum_add_distrib,sum_const,hc]; rfl
    _ ≤ 12 + ∑ z ∈ range 7, (z-3) := Nat.add_le_add_left (sum_le_sum_of_subset hh) _
    _ = 18 := by decide

lemma power_even (hq : 2^k = q) (hk : 1 ≤ k) : q % 2 = 0 := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [pow_add] at hq
  norm_num at hq
  omega

lemma above_half (h : strict s) (hk : s.card = k+1) (hq : 2^k = q)
    (he : total s = 2*m) (ha : a ∈ s) (hm : ∀ z ∈ s, z ≤ a)
    (hr : m ≤ q+1 ∨ (8 ≤ q ∧ m ≤ q+2) ∨ (32 ≤ q ∧ m ≤ q+3)) :
    m < a := by
  have hs : s.Nonempty := ⟨a,ha⟩
  have hc : 2^s.card = 2*q := by rw [hk,pow_succ',hq]
  have hq0 : 0 < q := hq ▸ pow_pos (by decide : 0 < (2:ℕ)) k
  have hq1 : q ≤ m := by have := minimum h; omega
  by_contra hb
  have hlt : a < m := lt_of_le_of_ne (by omega)
    (fun e => no_middle h hs he (e ▸ hit_part ha))
  have hk2 : 2 ≤ k := by
    have hu : total s ≤ (k+1)*a := calc
      _ ≤ ∑ _ ∈ s, a := sum_le_sum hm
      _ = (k+1)*a := by rw [sum_const,hk,smul_eq_mul]
    by_contra hh
    have := Nat.mul_le_mul_right a (show k+1 ≤ 2 by omega)
    omega
  have hqe := power_even hq (by omega)
  have hy := fold_hit h he ha hlt.le
  rw [hk,Nat.add_sub_cancel,hq] at hy
  have hv := variance h hs he
  rw [hc] at hv
  have hu : ∑ z ∈ s, z^2 ≤ a*(2*m) := calc
    _ ≤ ∑ z ∈ s, a * id z := sum_le_sum fun z hz => by
      rw [pow_two,id_eq]; exact Nat.mul_le_mul_right z (hm z hz)
    _ = _ := by rw [← mul_sum]; exact congrArg (a*·) he
  have hv' := hv.trans (Nat.mul_le_mul_left 3 hu)
  by_cases hqa : q < a
  · rcases (by omega : (m=q+2 ∧ 8 ≤ q) ∨ (m=q+3 ∧ 32 ≤ q)) with h2|h3
    · exact exclude2 h hs he hc h2.1 h2.2 (by rwa [← show a = q+1 by omega])
    exact exclude3 h hs he (by rw [hk,Nat.add_sub_cancel,hq]) h3.1 (by omega) h3.2 ha hqa hlt
  have hmax : q + 2*a ≤ 2*m+1 := by omega
  rcases hr with h1|⟨h8,h2⟩|⟨h32,h3⟩
  · by_cases hk3 : 3 ≤ k
    case neg =>
      rw [show k = 2 by omega] at hq hk
      norm_num at hq hk
      have hu' : total s ≤ 3*a := calc
        _ ≤ ∑ _ ∈ s, a := sum_le_sum hm
        _ = 3*a := by rw [sum_const,hk,smul_eq_mul]
      omega
    have h4 : 8 ≤ q := hq ▸ Nat.pow_le_pow_right (by decide : 0 < 2) hk3
    have hb' := Nat.mul_le_mul (by omega : 2*a ≤ q+2) h1
    nlinarith only [h4,hb',hv',Nat.mul_le_mul_right q h4]
  · by_cases h16 : 16 ≤ q
    · have hb' := Nat.mul_le_mul (by omega : 2*a ≤ q+4) h2
      nlinarith only [h16,hb',hv',Nat.mul_le_mul_right q h16]
    have hk3 : k = 3 := by
      by_cases hk4 : 4 ≤ k
      · have : 16 ≤ 2^k := Nat.pow_le_pow_right (by decide : 0 < 2) hk4
        omega
      by_contra hh
      rw [show k = 2 by omega] at hq
      norm_num at hq
      omega
    rw [hk3] at hk hq
    norm_num at hq
    have ht := four_le hk (fun z hz => (hm z hz).trans (by omega))
    have hb' := Nat.mul_le_mul (by omega : 2*a ≤ q+2) (by omega : m ≤ q+1)
    nlinarith only [h8,hb',hv',Nat.mul_le_mul_right q h8]
  have hb' := Nat.mul_le_mul (by omega : 2*a ≤ q+6) h3
  nlinarith only [h32,hb',hv',Nat.mul_le_mul_right q h32]

end BagEnergy

-- The next even total is 2^j + 8. Erase the maximum, force three holes among
-- 0 through 19, then use complement symmetry to identify the entire core.
-- The dominant-maximum strategy originated with @sunidhiashtekar.
namespace BagEnergy
open Finset
lemma same_of_hit {s t : Finset ℕ} (hs : strict s) (ht : strict t) (he : hit s = hit t) : s = t := by
  ext x
  induction x using Nat.strong_induction_on
  next x ih =>
    have step (u v : Finset ℕ) (hu : strict u) (eq : hit u = hit v)
        (lower : ∀ y < x, y ∈ v → y ∈ u) (hx : x ∈ u) : x ∈ v := by
      have h1 : ({x} : Finset ℕ) ∈ u.powerset := mem_powerset.mpr (singleton_subset_iff.mpr hx)
      have h2 : total {x} = x := by simp [total]
      have h3 : x ∈ hit v := eq ▸ (mem_image.mpr ⟨{x}, h1, h2⟩ : x ∈ hit u)
      obtain ⟨A,hA,h⟩ := mem_image.mp h3
      have sub := mem_powerset.mp hA
      by_contra bad
      have same : A = {x} := by
        apply hu _ (mem_powerset.mpr ?_) _ h1 (h.trans h2.symm)
        intro y hy
        have le : y ≤ total A := single_le_sum (f := id) (fun _ _ => Nat.zero_le _) hy
        apply lower _ (lt_of_le_of_ne (le.trans_eq h) ?_) (sub hy)
        rintro rfl
        exact bad (sub hy)
      exact bad (sub (same.symm ▸ mem_singleton_self x))
    exact ⟨step s t hs he (fun y hy => (ih y hy).mpr),
      step t s ht he.symm (fun y hy => (ih y hy).mp)⟩

variable {s c : Finset ℕ} {a q k t : ℕ}

-- The holes below 20 and their reflected copies are disjoint.
lemma reflect_low (hn : 40 ≤ total c) :
    let L := low c 20
    (L ∪ L.image (total c - ·)) ⊆ low c (total c + 1) ∧
    (L ∪ L.image (total c - ·)).card = 2 * L.card := by
  intro L
  have hm {x : ℕ} (hx : x ∈ L) : x < 20 ∧ x ∉ hit c := mem_low.mp hx
  constructor
  · intro x hx
    apply mem_low.mpr
    rcases mem_union.mp hx with hh|hh
    · have hg := hm hh
      exact ⟨by omega,hg.2⟩
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hh
    have hg := hm hy
    refine ⟨by omega,fun he => hg.2 ?_⟩
    have hv := mirror he
    rwa [show total c - (total c - y) = y by omega] at hv
  have hd : Disjoint L (L.image (total c - ·)) := by
    rw [disjoint_left]
    intro x hx hy
    obtain ⟨y,hy0,rfl⟩ := mem_image.mp hy
    have := (hm hy0).1
    have := (hm hx).1
    omega
  rw [card_union_of_disjoint hd,card_image_of_injOn,two_mul]
  intro x hx y hy he
  have := (hm hx).1
  have := (hm hy).1
  dsimp at he
  omega

lemma core_limits (hs : strict s) (cs : s.card = k + 1) (hq : 2^k = q)
    (h64 : 64 ≤ q) (es : total s = 2 * (q+4))
    (ha : a ∈ s) (hma : ∀ z ∈ s, z ≤ a) (he : a ≤ q+4) :
    a = q+3 ∨ a = q+2 ∨ a = q+1 := by
  have hlt : a < q+4 := he.lt_of_ne
    (fun e => no_middle hs ⟨a,ha⟩ es (e ▸ hit_part ha))
  have hy := fold_hit hs es ha he
  rw [cs, Nat.add_sub_cancel, hq] at hy
  by_cases hqa : q < a
  · omega
  have hv := variance hs ⟨a, ha⟩ es
  rw [cs,pow_succ',hq] at hv
  have hu : ∑ z ∈ s, z^2 ≤ a * (2 * (q+4)) := calc
    _ ≤ ∑ z ∈ s, a * id z := sum_le_sum fun z hz => by
      rw [pow_two,id_eq]; exact Nat.mul_le_mul_right z (hma z hz)
    _ = _ := by rw [← mul_sum]; exact congrArg (a*·) es
  have hb := Nat.mul_le_mul_right (q+4) (show 2*a ≤ q+9 by omega)
  nlinarith only [h64,hb,hv.trans (Nat.mul_le_mul_left 3 hu), Nat.mul_le_mul_right q h64]

-- Reflecting holes in the core leaves at most three low holes for t = 1,2
-- and four for t = 3. A pair summing to 2t cannot consist of two hits.
set_option maxRecDepth 4096 in
set_option maxHeartbeats 9000000 in
lemma force_low {c : Finset ℕ} {t : ℕ} (h : strict c)
    (ht : t = 1 ∨ t = 2 ∨ t = 3) (hl : (range 20 \ hit c).card ≤ (5+t)/2)
    (hpair : ∀ x y : ℕ, x+y=2*t → x ∉ hit c ∨ y ∉ hit c) :
    t = 1 ∧ 1 ∉ hit c ∧ 2 ∉ hit c ∧ 5 ∉ hit c := by
  have ht' : t ∉ hit c := (hpair t t (by omega)).elim id id
  have h2t : 2*t ∉ hit c := (hpair 0 (2*t) (by omega)).resolve_left (not_not.mpr (zero_hit c))
  change (low c 20).card ≤ (5+t)/2 at hl
  rcases ht with rfl | rfl | rfl
  · refine ⟨rfl,ht',h2t,?_⟩
    have h3 : 3 ∈ hit c := by
      by_contra h3
      have hs : ({1,2,3} : Finset ℕ) ⊆ low c 20 := by
        simp only [insert_subset_iff, singleton_subset_iff, mem_low]
        exact ⟨⟨by decide, ht'⟩,⟨by decide,h2t⟩,by decide,h3⟩
      exact impossible h {4,5,6,7} _ 7 (by unfold certificate; decide)
        (pattern_of_card hs (hl.trans (by decide)) (by decide))
    have h4 : 4 ∈ hit c := by
      by_contra h4
      have hs : ({1,2,4} : Finset ℕ) ⊆ low c 20 := by
        simp only [insert_subset_iff, singleton_subset_iff, mem_low]
        exact ⟨⟨by decide,ht'⟩,⟨by decide,h2t⟩,by decide,h4⟩
      exact ban124 h (pattern_of_card hs (hl.trans (by decide)) (by decide))
    have h6 : 6 ∈ hit c := by
      by_contra h6
      have hs : ({1,2,6} : Finset ℕ) ⊆ low c 20 := by
        simp only [insert_subset_iff, singleton_subset_iff, mem_low]
        exact ⟨⟨by decide,ht'⟩,⟨by decide,h2t⟩,by decide,h6⟩
      exact ban126 h (pattern_of_card hs (hl.trans (by decide)) (by decide))
    intro h5
    apply ban12 h
    intro i hi
    change 2 ∉ hit c at h2t
    have h0 := zero_hit c
    interval_cases i <;> simp [h0,ht',h2t,h3,h4,h5,h6]
  · exfalso
    rcases hpair 1 3 (by decide) with h1 | h3
    · have hs : ({1,2,4} : Finset ℕ) ⊆ low c 20 := by
        simp only [insert_subset_iff, singleton_subset_iff, mem_low]
        exact ⟨⟨by decide,h1⟩,⟨by decide,ht'⟩,by decide,h2t⟩
      exact ban124 h (pattern_of_card hs (hl.trans (by decide)) (by decide))
    · have hs : ({2,3,4} : Finset ℕ) ⊆ low c 20 := by
        simp only [insert_subset_iff, singleton_subset_iff, mem_low]
        exact ⟨⟨by decide,ht'⟩,⟨by decide,h3⟩,by decide,h2t⟩
      exact ban234 h (pattern_of_card hs (hl.trans (by decide)) (by decide))
  · exfalso
    rcases hpair 1 5 (by decide) with h1 | h5 <;> rcases hpair 2 4 (by decide) with h2 | h4
    · have hs : ({1,2,3,6} : Finset ℕ) ⊆ low c 20 := by
        simp only [insert_subset_iff, singleton_subset_iff, mem_low]
        exact ⟨⟨by decide,h1⟩,⟨by decide,h2⟩,⟨by decide,ht'⟩,by decide,h2t⟩
      exact impossible h {4,5,7,8} _ 8 (by unfold certificate; decide)
        (pattern_of_card hs (hl.trans (by decide)) (by decide))
    · have hs : ({1,3,4,6} : Finset ℕ) ⊆ low c 20 := by
        simp only [insert_subset_iff, singleton_subset_iff, mem_low]
        exact ⟨⟨by decide,h1⟩,⟨by decide,ht'⟩,⟨by decide,h4⟩,by decide,h2t⟩
      exact impossible h {2,5,8,9,12} _ 12 (by unfold certificate; decide)
        (pattern_of_card hs (hl.trans (by decide)) (by decide))
    · have hs : ({2,3,5,6} : Finset ℕ) ⊆ low c 20 := by
        simp only [insert_subset_iff, singleton_subset_iff, mem_low]
        exact ⟨⟨by decide,h2⟩,⟨by decide,ht'⟩,⟨by decide,h5⟩,by decide,h2t⟩
      exact impossible h {1,4,7,9,15} _ 15 (by unfold certificate; decide)
        (pattern_of_card hs (hl.trans (by decide)) (by decide))
    · have hs : ({3,4,5,6} : Finset ℕ) ⊆ low c 20 := by
        simp only [insert_subset_iff, singleton_subset_iff, mem_low]
        exact ⟨⟨by decide,ht'⟩,⟨by decide,h4⟩,⟨by decide,h5⟩,by decide,h2t⟩
      exact impossible h {1,2,7,11,15} _ 15 (by unfold certificate; decide)
        (pattern_of_card hs (hl.trans (by decide)) (by decide))

-- Once the largest part is erased, the remaining holes are forced.
lemma forced_hits (hs : strict s) (ha : a ∈ s) (hc : (hit (s.erase a)).card = q)
    (h64 : 64 ≤ q) (es : total s = 2*(q+4)) (ht : t = 1 ∨ t = 2 ∨ t = 3)
    (hat : a+t=q+4) :
    a = q+3 ∧ hit (s.erase a) =
      range (q+6) \ ({1,2,5} ∪ ({1,2,5} : Finset ℕ).image (q+5 - ·)) := by
  let c := s.erase a
  have hsum : total c + a = total s := sum_erase_add s id ha
  have hc0 : strict c := smaller hs (erase_subset _ _)
  have hpair (x y : ℕ) (hxy : x+y=2*t) : x ∉ hit c ∨ y ∉ hit c := by
    by_contra! hh
    have hv := mirror hh.2
    apply ((split_hit hs ha).2 x hh.1).2.2
    rwa [show total c - y = x+a by omega] at hv
  have hsub : hit c ⊆ range (total c + 1) :=
    fun _ hp => mem_range.mpr (Nat.lt_succ_of_le (hit_le hp))
  have hc1 : (low c (total c + 1)).card = 5 + t := by
    change (hit c).card = q at hc
    rw [low,card_sdiff_of_subset hsub,card_range,hc]
    omega
  obtain ⟨h1,h2⟩ := reflect_low (c:=c) (by omega)
  have hb : (low c 20).card ≤ (5+t)/2 := by
    have := card_le_card h1
    omega
  obtain ⟨rfl,h1',h2',h5'⟩ := force_low hc0 ht hb hpair
  have heq : ({1,2,5} : Finset ℕ) = low c 20 := by
    apply eq_of_subset_of_card_le
    · simp only [insert_subset_iff, singleton_subset_iff, mem_low]
      exact ⟨⟨by decide,h1'⟩,⟨by decide,h2'⟩,by decide,h5'⟩
    exact hb.trans (by decide)
  have hd := eq_of_subset_of_card_le h1 (by
    rw [h2, ← heq, hc1]
    decide)
  refine ⟨by omega, ?_⟩
  change hit c = _
  rw [heq, ← show total c = q+5 by omega, ← show total c + 1 = q+6 by omega, hd, low]
  exact (Finset.sdiff_sdiff_eq_self hsub).symm

lemma exceptional_unique {j : ℕ} (hj : 7 ≤ j) {s t : Finset ℕ} (hs : strict s) (ht : strict t)
    (cs : s.card = j) (ct : t.card = j) (es : total s = 2^j+8) (et : total t = 2^j+8)
    (ms : ∀ z ∈ s, 2*z ≤ 2^j+8) (mt : ∀ z ∈ t, 2*z ≤ 2^j+8) : s = t := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show j ≠ 0 by omega)
  let q := 2^k
  have h64 : 64 ≤ q := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 6 ≤ k)
  have ex (u : Finset ℕ) (hu : strict u) (cu : u.card = k+1) (eu : total u = 2^(k+1)+8)
      (mu : ∀ z ∈ u, 2*z ≤ 2^(k+1)+8) :
      q+3 ∈ u ∧ hit (u.erase (q+3)) =
        range (q+6) \ ({1,2,5} ∪ ({1,2,5} : Finset ℕ).image (q+5 - ·)) := by
    have hne := card_pos.mp (show 0 < u.card by omega)
    let a := u.max' hne
    have ha : a ∈ u := max'_mem u hne
    have hmax (z) (hz : z ∈ u) : z ≤ a := le_max' _ _ hz
    have he : total u = 2*(q+4) := by rw [eu,pow_succ']; unfold q; omega
    have hle : a ≤ q+4 := by have := mu a ha; omega
    have hl := core_limits hu cu rfl h64 he ha hmax hle
    have hc := (split_hit hu ha).1
    rw [cu,Nat.add_sub_cancel] at hc
    obtain ⟨heq,hc'⟩ := forced_hits hu ha hc h64 he (t:=q+4-a) (by omega) (by omega)
    rw [heq] at ha hc'
    exact ⟨ha,hc'⟩
  obtain ⟨ha,hee⟩ := ex s hs cs es ms
  obtain ⟨hb,hef⟩ := ex t ht ct et mt
  have eq := same_of_hit (smaller hs (erase_subset _ _)) (smaller ht (erase_subset _ _))
    (hee.trans hef.symm)
  exact (insert_erase ha).symm.trans ((congrArg (insert (q+3)) eq).trans (insert_erase hb))

end BagEnergy

namespace BagEnergy
open Finset
variable {s c : Finset ℕ} {a q k m t : ℕ}

-- If the predicted prefix already has a collision, some predicted part is missing.
lemma omitted_part (h : strict c) (b holes : Finset ℕ) (u : ℕ)
    (cert : certificate b holes u) (bad : ∀ i ∈ holes, i ∉ hit c) :
    ∃ a ∈ b, a ∉ hit c := by
  by_contra! hh
  obtain ⟨hp,hq,hr⟩ := cert
  apply impossible h b (low c (u+1)) u ?_ (fun i hi => by simp only [mem_low, Nat.lt_succ_of_le hi, true_and, not_not])
  refine ⟨fun a ha => ⟨(hp a ha).1, fun had => (mem_low.mp had).2 (hh a ha),
    (hp a ha).2.2⟩,?_,hr⟩
  intro a ha hn
  exact hq a ha (fun he => hn (mem_low.mpr ⟨mem_range.mp ha,bad a he⟩))

-- A saturated low-hole count fixes all the holes up to reflection.
lemma full_low (h : strict c) (L b : Finset ℕ) (u : ℕ) (hn : 71 ≤ total c)
    (bound : (low c (total c+1)).card = 2 * L.card)
    (hsub : L ⊆ low c 20) (hcut : u ≤ 36) (cert : certificate b L u) : False := by
  obtain ⟨hub,huc⟩ := reflect_low (c:=c) (by omega)
  have hL := eq_of_subset_of_card_le hsub (by have := card_le_card hub; omega)
  have hall := eq_of_subset_of_card_le hub (by rw [bound,huc,hL])
  apply impossible h b L u cert
  intro i hi
  constructor
  · intro hv hw
    exact (mem_low.mp (hsub hw)).2 hv
  · intro hv
    by_contra hf
    have hh : i ∈ low c (total c+1) := mem_low.mpr ⟨by omega,hf⟩
    rw [← hall] at hh
    rcases mem_union.mp hh with hl | hr
    · exact hv (hL.symm ▸ hl)
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hr
    have := (mem_low.mp hz).1
    omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 22000000 in
lemma omit_four (h : strict c) (hn : 71 ≤ total c)
    (hb : (low c (total c+1)).card = 8)
    (hh : ∀ x y : ℕ, x+y=4 → x ∉ hit c ∨ y ∉ hit c) : False := by
  have h2 : 2 ∉ hit c := (hh 2 2 rfl).elim id id
  have h4 : 4 ∉ hit c := (hh 0 4 rfl).resolve_left (not_not.mpr (zero_hit c))
  rcases hh 1 3 rfl with h1 | h3
  · have hr := omitted_part h {3,5,6,7,17,19} {1,2,4} 19 (by unfold certificate; decide) (by
      intro i hi
      simp only [mem_insert,mem_singleton] at hi
      rcases hi with rfl | rfl | rfl <;> assumption)
    obtain ⟨i,hi,hnone⟩ := hr
    have hs : ({i,1,2,4} : Finset ℕ) ⊆ low c 20 := by
      have hi' : i < 20 := by
        simp only [mem_insert,mem_singleton] at hi
        omega
      simp only [insert_subset_iff,singleton_subset_iff,mem_low]
      exact ⟨⟨hi',hnone⟩,⟨by decide,h1⟩,⟨by decide,h2⟩,by decide,h4⟩
    simp only [mem_insert,mem_singleton] at hi
    rcases hi with rfl|rfl|rfl|rfl|rfl|rfl
    · exact full_low h _ {5,6,7,8} 8 hn (hb.trans (by decide)) hs
        (by decide) (by unfold certificate; decide)
    · exact full_low h _ {3,6,7,8,12} 12 hn (hb.trans (by decide)) hs
        (by decide) (by unfold certificate; decide)
    · exact full_low h _ {3,5,7,9} 9 hn (hb.trans (by decide)) hs
        (by decide) (by unfold certificate; decide)
    · exact full_low h _ {3,5,6,10,12} 12 hn (hb.trans (by decide)) hs
        (by decide) (by unfold certificate; decide)
    · exact full_low h _ {3,5,6,7,19,20} 20 hn (hb.trans (by decide)) hs
        (by decide) (by unfold certificate; decide)
    · exact full_low h _ {3,5,6,7,17,34,36} 36 hn (hb.trans (by decide)) hs
        (by decide) (by unfold certificate; decide)
  · have hr := omitted_part h {1,5,7,9,11} {3,2,4} 11 (by unfold certificate; decide) (by
      intro i hi
      simp only [mem_insert,mem_singleton] at hi
      rcases hi with rfl | rfl | rfl <;> assumption)
    obtain ⟨i,hi,hnone⟩ := hr
    have hs : ({i,3,2,4} : Finset ℕ) ⊆ low c 20 := by
      have hi' : i < 20 := by
        simp only [mem_insert,mem_singleton] at hi
        omega
      simp only [insert_subset_iff,singleton_subset_iff,mem_low]
      exact ⟨⟨hi',hnone⟩,⟨by decide,h3⟩,⟨by decide,h2⟩,by decide,h4⟩
    simp only [mem_insert,mem_singleton] at hi
    rcases hi with rfl|rfl|rfl|rfl|rfl
    · exact full_low h _ {5,6,7,8} 8 hn (hb.trans (by decide)) hs
        (by decide) (by unfold certificate; decide)
    · exact full_low h _ {1,6,8,10,12} 12 hn (hb.trans (by decide)) hs
        (by decide) (by unfold certificate; decide)
    · exact full_low h _ {1,5,8,10,12} 12 hn (hb.trans (by decide)) hs
        (by decide) (by unfold certificate; decide)
    · exact full_low h _ {1,5,7,10,14} 14 hn (hb.trans (by decide)) hs
        (by decide) (by unfold certificate; decide)
    · exact full_low h _ {1,5,7,9,18,20} 20 hn (hb.trans (by decide)) hs
        (by decide) (by unfold certificate; decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 13000000 in
lemma omit_five (h : strict c) (hn : 71 ≤ total c)
    (hb : (low c (total c+1)).card = 10)
    (hh : ∀ x y : ℕ, x+y=8 → x ∉ hit c ∨ y ∉ hit c) : False := by
  have h4 : 4 ∉ hit c := (hh 4 4 rfl).elim id id
  have h8 : 8 ∉ hit c := (hh 0 8 rfl).resolve_left (not_not.mpr (zero_hit c))
  rcases hh 1 7 rfl with h1 | h7 <;> rcases hh 2 6 rfl with h2 | h6 <;>
    rcases hh 3 5 rfl with h3 | h5
  · exact full_low h {1,2,3,4,8} {5,6,7,9,10} 10 hn (hb.trans (by decide))
      (by simp only [insert_subset_iff,singleton_subset_iff,mem_low]; exact
        ⟨⟨by decide,h1⟩,⟨by decide,h2⟩,⟨by decide,h3⟩,⟨by decide,h4⟩,by decide,h8⟩) (by decide) (by unfold certificate; decide)
  · exact full_low h {1,2,5,4,8} {3,6,7,11,12} 12 hn (hb.trans (by decide))
      (by simp only [insert_subset_iff,singleton_subset_iff,mem_low]; exact
        ⟨⟨by decide,h1⟩,⟨by decide,h2⟩,⟨by decide,h5⟩,⟨by decide,h4⟩,by decide,h8⟩) (by decide) (by unfold certificate; decide)
  · exact full_low h {1,6,3,4,8} {2,5,9,10,13} 13 hn (hb.trans (by decide))
      (by simp only [insert_subset_iff,singleton_subset_iff,mem_low]; exact
        ⟨⟨by decide,h1⟩,⟨by decide,h6⟩,⟨by decide,h3⟩,⟨by decide,h4⟩,by decide,h8⟩) (by decide) (by unfold certificate; decide)
  · exact full_low h {1,6,5,4,8} {2,3,7,11,15} 15 hn (hb.trans (by decide))
      (by simp only [insert_subset_iff,singleton_subset_iff,mem_low]; exact
        ⟨⟨by decide,h1⟩,⟨by decide,h6⟩,⟨by decide,h5⟩,⟨by decide,h4⟩,by decide,h8⟩) (by decide) (by unfold certificate; decide)
  · exact full_low h {7,2,3,4,8} {1,5,9,11,13} 13 hn (hb.trans (by decide))
      (by simp only [insert_subset_iff,singleton_subset_iff,mem_low]; exact
        ⟨⟨by decide,h7⟩,⟨by decide,h2⟩,⟨by decide,h3⟩,⟨by decide,h4⟩,by decide,h8⟩) (by decide) (by unfold certificate; decide)
  · exact full_low h {7,2,5,4,8} {1,3,6,11,13} 13 hn (hb.trans (by decide))
      (by simp only [insert_subset_iff,singleton_subset_iff,mem_low]; exact
        ⟨⟨by decide,h7⟩,⟨by decide,h2⟩,⟨by decide,h5⟩,⟨by decide,h4⟩,by decide,h8⟩) (by decide) (by unfold certificate; decide)
  · exact full_low h {7,6,3,4,8} {1,2,5,9,13} 13 hn (hb.trans (by decide))
      (by simp only [insert_subset_iff,singleton_subset_iff,mem_low]; exact
        ⟨⟨by decide,h7⟩,⟨by decide,h6⟩,⟨by decide,h3⟩,⟨by decide,h4⟩,by decide,h8⟩) (by decide) (by unfold certificate; decide)
  · exact full_low h {7,6,5,4,8} {1,2,9,13,17,21} 21 hn (hb.trans (by decide))
      (by simp only [insert_subset_iff,singleton_subset_iff,mem_low]; exact
        ⟨⟨by decide,h7⟩,⟨by decide,h6⟩,⟨by decide,h5⟩,⟨by decide,h4⟩,by decide,h8⟩) (by decide) (by unfold certificate; decide)

lemma ten_limits (hs : strict s) (cs : s.card = k + 1) (hq : 2^k = q)
    (h64 : 64 ≤ q) (es : total s = 2 * (q+5))
    (ha : a ∈ s) (hma : ∀ z ∈ s, z ≤ a) (he : a ≤ q+5) :
    q < a ∧ a < q+5 := by
  refine ⟨?_, he.lt_of_ne (fun e => no_middle hs ⟨a,ha⟩ es (e ▸ hit_part ha))⟩
  by_contra! hqa
  have hy := fold_hit hs es ha he
  rw [cs, Nat.add_sub_cancel, hq] at hy
  have hv := variance hs ⟨a, ha⟩ es
  rw [cs,pow_succ',hq] at hv
  have hu : ∑ z ∈ s, z^2 ≤ a * (2 * (q+5)) := calc
    _ ≤ ∑ z ∈ s, a * id z := sum_le_sum fun z hz => by
      rw [pow_two,id_eq]; exact Nat.mul_le_mul_right z (hma z hz)
    _ = _ := by rw [← mul_sum]; exact congrArg (a*·) es
  have hb := Nat.mul_le_mul_right (q+5) (show 2*a ≤ q+11 by omega)
  nlinarith only [h64,hb,hv.trans (Nat.mul_le_mul_left 3 hu), Nat.mul_le_mul_right q h64]

/-- Ten above a power of two, all strict sets of the corresponding size
    have a dominant maximum from seven parts onward. -/
lemma plus_ten_dominant {j : ℕ} (hj : 7 ≤ j) {s : Finset ℕ} (hs : strict s)
    (cs : s.card = j) (es : total s = 2^j+10) : ∃ z ∈ s, 2^j+10 < 2*z := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show j ≠ 0 by omega)
  let q := 2^k
  have h64 : 64 ≤ q := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 6 ≤ k)
  have hne := card_pos.mp (show 0 < s.card by omega)
  let a := s.max' hne
  have ha : a ∈ s := max'_mem s hne
  have hmax (z) (hz : z ∈ s) : z ≤ a := le_max' _ _ hz
  have he : total s = 2*(q+5) := by rw [es,pow_succ']; unfold q; omega
  refine ⟨a,ha,?_⟩
  by_contra! hle
  have hl := ten_limits hs cs rfl h64 he ha hmax (by omega)
  let t := q+5-a
  let c := s.erase a
  have ht : a+t=q+5 := by unfold t; omega
  have hsum : total c + a = total s := sum_erase_add s id ha
  have hc0 : strict c := smaller hs (erase_subset _ _)
  have hc : (hit c).card = q := by
    rw [hit_card hc0,card_erase_of_mem ha,cs,Nat.succ_sub_one]
  have hpair (x y : ℕ) (hxy : x+y=2*t) : x ∉ hit c ∨ y ∉ hit c := by
    by_contra! hh
    have hv := mirror hh.2
    apply ((split_hit hs ha).2 x hh.1).2.2
    rwa [show total c - y = x+a by omega] at hv
  have hsub : hit c ⊆ range (total c + 1) :=
    fun _ hp => mem_range.mpr (Nat.lt_succ_of_le (hit_le hp))
  have hc1 : (low c (total c + 1)).card = 6 + t := by
    rw [low,card_sdiff_of_subset hsub,card_range,hc]
    omega
  obtain ⟨h1,h2⟩ := reflect_low (c:=c) (by omega)
  have hb : (low c 20).card ≤ (6+t)/2 := by
    have := card_le_card h1
    omega
  by_cases h4 : t = 4
  · rw [h4] at hpair hc1
    exact omit_five hc0 (by omega) hc1 hpair
  by_cases h2' : t = 2
  · rw [h2'] at hpair hc1
    exact omit_four hc0 (by omega) hc1 hpair
  have hl' : (low c 20).card ≤ (5+t)/2 := by omega
  obtain ⟨h1',hmiss,_,hmiss'⟩ := force_low hc0 (t:=t) (by omega) hl' hpair
  have hck : c.card = k := by rw [show c = s.erase a from rfl,card_erase_of_mem ha,cs]; omega
  let p := 2^(k-1)
  have hp : 2*p = q := by
    unfold p q
    rw [← pow_succ',Nat.sub_add_cancel (by omega : 1 ≤ k)]
  have hpp : p % 2 = 0 := by
    have hdiv : 2 ∣ p := dvd_pow_self 2 (by omega : k-1 ≠ 0)
    exact Nat.mod_eq_zero_of_dvd hdiv
  have hbad := odd_unique (m:=p+3) hc0 (card_pos.mp (by omega)) (by omega)
    (q:=p) (by rw [hck]) rfl (by omega) (by omega)
    (mem_low.mpr ⟨by omega,hmiss⟩) (mem_low.mpr ⟨by omega,hmiss'⟩) rfl rfl
  omega

end BagEnergy

namespace SixParts
open Finset

theorem near_classification : H1 := by
  intro k m hk hm E s t hs ht
  obtain ⟨cs,es,gs,ms⟩ := hs
  obtain ⟨ct,et,gt,mt⟩ := ht
  have hs' : BagEnergy.strict s := gs
  have es' : BagEnergy.total s = 2*m := es
  have hq : 32 ≤ (2:ℕ)^k := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 5 ≤ k)
  by_cases had : m ≤ 2^k+3
  · have hn := Finset.card_pos.mp (by omega : 0 < s.card)
    have h := BagEnergy.above_half hs' cs rfl es' (Finset.max'_mem s hn)
      (fun z hz => Finset.le_max' s z hz) (Or.inr (Or.inr ⟨hq,had⟩))
    exact (h.not_ge (ms _ (Finset.max'_mem s hn))).elim
  by_cases h10 : m = 2^k+5
  · obtain ⟨z,hz,hhi⟩ := BagEnergy.plus_ten_dominant (j:=k+1) (by omega) hs' cs
      (by rw [es',pow_succ]; omega)
    rw [pow_succ] at hhi
    have := ms _ hz
    omega
  have h8 : m = 2^k+4 := by omega
  refine ⟨h8,BagEnergy.exceptional_unique (j:=k+1) (by omega) hs' gt cs ct ?_ ?_ ?_ ?_⟩
  · rw [es',pow_succ]; omega
  · change t.sum id = _
    rw [et,pow_succ]; omega
  · intro z hz; have := ms z hz; rw [pow_succ]; omega
  · intro z hz; have := mt z hz; rw [pow_succ]; omega

lemma compare_size (k m : ℕ) (hm : 0 < m) :
    let G := fun (s : Finset ℕ) => ∀ A ∈ s.powerset, ∀ B ∈ s.powerset,
      A.sum id = B.sum id → A = B
    let C := (Icc 1 (2*m+1)).powerset.filter fun c => c.card = k ∧ G c ∧
      c.sum id < 2*m ∧ (∀ z ∈ c, z + c.sum id < 2*m) ∧ m ≤ c.sum id
    let miss := fun (c : Finset ℕ) i => ∀ A ∈ c.powerset, ∀ B ∈ c.powerset,
      A.sum id + B.sum id ≠ 2*(c.sum id-m)+i
    let D := fun w => (((Icc 1 w).powerset.filter fun s => s.sum id = w ∧ G s).filter
      fun s => s.card = k+1).card
    D (2*m) ≤ D (2*m-1) ↔
      (C.filter fun c => miss c 0 ∧ ¬miss c 1).card ≤
      (C.filter fun c => miss c 1 ∧ ¬miss c 0).card := by
  intro G C miss D
  have e : D (2*m) + (C.filter fun c => miss c 1 ∧ ¬miss c 0).card =
      D (2*m-1) + (C.filter fun c => miss c 0 ∧ ¬miss c 1).card :=
    boundary_identity G (fun _ => Iff.rfl) k m hm
  omega

theorem six_near (k m : ℕ) (hk : 6 ≤ k) (hm : 0 < m) (hb : m ≤ 2^k+5) :
    let G := fun (s : Finset ℕ) => ∀ A ∈ s.powerset, ∀ B ∈ s.powerset,
      A.sum id = B.sum id → A = B
    let D := fun w => (((Icc 1 w).powerset.filter fun s => s.sum id = w ∧ G s).filter
      fun s => s.card = k+1).card
    D (2*m) ≤ D (2*m-1) :=
  (compare_size k m hm).mpr (small_boundary near_classification k m hk hb)

lemma sum_tail (G : Finset ℕ → Prop) [DecidablePred G] (w b : ℕ) (hw : w ≤ b) :
    let P := (Icc 1 w).powerset.filter fun s => s.sum id = w ∧ G s
    (P.filter fun s => 5 < s.card).card =
      ∑ j ∈ Icc 6 b, (P.filter fun s => s.card = j).card := by
  intro P
  have hb (s) (hs : s ∈ P.filter fun s => 5 < s.card) : s.card ∈ Icc 6 b := by
    obtain ⟨hp,hk⟩ := mem_filter.mp hs
    have ht := card_le_card (mem_powerset.mp (mem_filter.mp hp).1)
    rw [Nat.card_Icc] at ht
    exact mem_Icc.mpr ⟨hk,by omega⟩
  rw [card_eq_sum_card_fiberwise (f := Finset.card) hb]
  apply sum_congr rfl
  intro j hj
  have hj' := (mem_Icc.mp hj).1
  apply congrArg Finset.card
  ext s
  simp only [mem_filter]
  exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,by omega⟩,h.2⟩⟩

theorem tail_of_boundary : H2 → H3 → ∀ n : ℕ, Odd n →
    (((Icc 1 (n+1)).powerset.filter (fun s => s.sum id = n+1 ∧
      ∀ A ∈ s.powerset, ∀ B ∈ s.powerset, A.sum id = B.sum id → A = B)).filter (fun s => 5 < s.card)).card ≤
    (((Icc 1 n).powerset.filter (fun s => s.sum id = n ∧
      ∀ A ∈ s.powerset, ∀ B ∈ s.powerset, A.sum id = B.sum id → A = B)).filter (fun s => 5 < s.card)).card := by
  intro h2 h3 n hn
  let G := fun (s : Finset ℕ) => ∀ A ∈ s.powerset, ∀ B ∈ s.powerset,
    A.sum id = B.sum id → A = B
  let P := fun w => (Icc 1 w).powerset.filter fun s => s.sum id = w ∧ G s
  change ((P (n+1)).filter fun s => 5 < s.card).card ≤ ((P n).filter fun s => 5 < s.card).card
  rw [sum_tail G (n+1) (n+1) le_rfl, sum_tail G n (n+1) (by omega)]
  apply sum_le_sum
  intro j hj
  have hj' := (mem_Icc.mp hj).1
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  let m := (n+1)/2
  obtain ⟨a,ha⟩ := hn
  have he : n+1 = 2*m := by unfold m; omega
  have hm : 0 < m := by omega
  have ho : n = 2*m-1 := by omega
  rw [he, ho]
  apply (compare_size k m hm).mpr
  by_cases h : k = 5
  · subst k
    exact h2 m hm
  by_cases hb : m ≤ 2^k+5
  · exact small_boundary near_classification k m (by omega) hb
  exact h3 k m (by omega) (by omega)

#print axioms boundary_identity
#print axioms near_classification
#print axioms six_near
#print axioms tail_of_boundary

end SixParts
