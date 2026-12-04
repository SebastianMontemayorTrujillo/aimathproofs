import Init

/-!
# Five exceptions to the uniqueness list in OEIS A270594

Zhi-Wei Sun's conjecture (i) in https://oeis.org/A270594 gives a list of
positive integers whose representation count may be one. Its last entry
is 26148. In each of the five cases below the ordered representation is
unique. The square root is positive, the triangular index is nonnegative,
and the generalized pentagonal index runs over all integers.
-/

namespace A270594

def tri (t : Nat) := t * (t + 1) / 2

/-- These two branches give z(3z+1)/2 for the two signs of the integer z. -/
def pent : Int → Nat
  | .ofNat k   => k * (3 * k + 1) / 2
  | .negSucc j => (j + 1) * (3 * (j + 1) - 1) / 2

abbrev Triple := Nat × Nat × Int

def represents (n : Nat) (r : Triple) : Prop :=
  0 < r.2.1 ∧ tri r.1 + r.2.1 * r.2.1 + pent r.2.2 * pent r.2.2 = n

private theorem sqrt_square (s : Nat) : Nat.sqrt (s*s) = s := by
  have lo := Nat.mul_self_le_mul_self_iff.mp (Nat.sqrt_le (s*s))
  have hi := Nat.mul_self_lt_mul_self_iff.mp (Nat.lt_succ_sqrt (s*s))
  omega

/-- The search uses all triangular indices below 610 and all integer
pentagonal indices from -17 through 17. These cover every n ≤ 183543. -/
private def indices : List Int :=
  (List.range 18).map Int.ofNat ++ (List.range 17).map Int.negSucc

private def row (n : Nat) (z : Int) : List Triple :=
  (List.range 610).filterMap fun t =>
    let p := pent z
    let a := tri t + p*p
    let s := Nat.sqrt (n - a)
    if 0 < s ∧ a + s*s = n then some (t, s, z) else none

private def search (n : Nat) : List Triple := indices.flatMap (row n)

private theorem bounds {n t s : Nat} {z : Int}
    (hn : n ≤ 183543) (h : represents n (t,s,z)) :
    t < 610 ∧ z ∈ indices := by
  obtain ⟨_, heq⟩ := h
  change tri t + s*s + pent z * pent z = n at heq
  constructor
  · apply Nat.lt_of_not_ge
    intro ht
    have hprod : 610 * (610+1) ≤ t * (t+1) := Nat.mul_le_mul ht (Nat.succ_le_succ ht)
    unfold tri at heq
    omega
  · have hp : pent z < 429 := by
      apply Nat.lt_of_not_ge
      intro hz
      have := Nat.mul_self_le_mul_self hz
      omega
    cases z with
    | ofNat k =>
      have hk : k < 18 := by
        apply Nat.lt_of_not_ge
        intro h
        have hlin : 3*18+1 ≤ 3*k+1 := by omega
        have hprod := Nat.mul_le_mul h hlin
        change k*(3*k+1)/2 < 429 at hp
        omega
      exact List.mem_append_left _ (List.mem_map.mpr ⟨k, List.mem_range.mpr hk, rfl⟩)
    | negSucc j =>
      have hj : j < 17 := by
        apply Nat.lt_of_not_ge
        intro h
        have hj' : 18 ≤ j + 1 := by omega
        have hlin : 3*18-1 ≤ 3*(j+1)-1 := by omega
        have hprod := Nat.mul_le_mul hj' hlin
        change (j+1)*(3*(j+1)-1)/2 < 429 at hp
        omega
      exact List.mem_append_right _ (List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩)

private theorem mem_search {n : Nat} (hn : n ≤ 183543) (r : Triple)
    (h : represents n r) : r ∈ search n := by
  obtain ⟨t,s,z⟩ := r
  obtain ⟨ht,hz⟩ := bounds hn h
  obtain ⟨hs,heq⟩ := h
  change tri t + s*s + pent z * pent z = n at heq
  have hd : n - (tri t + pent z * pent z) = s*s := by omega
  apply List.mem_flatMap.mpr
  refine ⟨z, hz, List.mem_filterMap.mpr ⟨t, List.mem_range.mpr ht, ?_⟩⟩
  have heq' : tri t + pent z * pent z + s*s = n := by omega
  simp [hd, sqrt_square, hs, heq']

private theorem unique_of_search {n : Nat} {w : Triple}
    (hn : n ≤ 183543) (hw : represents n w) (hc : search n = [w]) :
    ∃ r, represents n r ∧ ∀ q, represents n q → q = r := by
  refine ⟨w,hw,fun q hq => ?_⟩
  have hmem := mem_search hn q hq
  simpa [hc] using hmem

def UniqueRepresentation (n : Nat) : Prop :=
  ∃ r, represents n r ∧ ∀ q, represents n q → q = r

set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

theorem unique_66738 : UniqueRepresentation 66738 :=
  unique_of_search (w := (22,74,-13)) (by decide) (by unfold represents; decide +kernel) (by decide +kernel)

theorem unique_67518 : UniqueRepresentation 67518 :=
  unique_of_search (w := (355,62,-4)) (by decide) (by unfold represents; decide +kernel) (by decide +kernel)

theorem unique_77143 : UniqueRepresentation 77143 :=
  unique_of_search (w := (374,33,7)) (by decide) (by unfold represents; decide +kernel) (by decide +kernel)

theorem unique_131218 : UniqueRepresentation 131218 :=
  unique_of_search (w := (507,42,4)) (by decide) (by unfold represents; decide +kernel) (by decide +kernel)

theorem unique_183543 : UniqueRepresentation 183543 :=
  unique_of_search (w := (604,28,2)) (by decide) (by unfold represents; decide +kernel) (by decide +kernel)

def listed : List Nat :=
  [1, 3, 21, 24, 48, 90, 138, 213, 283, 462, 468, 567, 573, 1998, 2068,
   2488, 2687, 5208, 5547, 5638, 6093, 6492, 6548, 6717, 7538, 7731,
   8522, 14763, 16222, 17143, 24958, 26148]

theorem uniqueness_list_false :
    ¬ (∀ n, 0 < n → UniqueRepresentation n → n ∈ listed) := by
  intro h
  exact (by decide : 66738 ∉ listed) (h 66738 (by decide) unique_66738)

end A270594

#print axioms A270594.unique_66738
#print axioms A270594.unique_67518
#print axioms A270594.unique_77143
#print axioms A270594.unique_131218
#print axioms A270594.unique_183543
#print axioms A270594.uniqueness_list_false
