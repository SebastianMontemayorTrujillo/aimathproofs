import Init

/-!
# Two exceptions to the uniqueness list in OEIS A262945

https://oeis.org/A262945 counts pairs (x,y) of nonnegative integers for
which n - x^4 - 2*y² is an ordinary triangular or pentagonal number.
An index of zero is allowed for either polygonal number.
-/
namespace A262945

def polygon (pentagonal : Bool) (k : Nat) : Nat :=
  if pentagonal then k * (3*k-1) / 2 else k * (k+1) / 2

def represents (n : Nat) (r : Nat × Nat) : Prop :=
  ∃ b : Bool, ∃ k : Nat, r.1^4 + 2*(r.2*r.2) + polygon b k = n

def UniquePair (n : Nat) : Prop :=
  ∃ r, represents n r ∧ ∀ q, represents n q → q = r

private theorem sqrt_square (s : Nat) : Nat.sqrt (s*s) = s := by
  have lo := Nat.mul_self_le_mul_self_iff.mp (Nat.sqrt_le (s*s))
  have hi := Nat.mul_self_lt_mul_self_iff.mp (Nat.lt_succ_sqrt (s*s))
  omega

private def row (n x : Nat) (b : Bool) : List (Nat × Nat) :=
  (List.range 755).filterMap fun k =>
    let a := x^4 + polygon b k
    let y := Nat.sqrt ((n - a) / 2)
    if a + 2*(y*y) = n then some (x,y) else none

private def search (n : Nat) : List (Nat × Nat) :=
  (List.range 24).flatMap fun x => [false,true].flatMap (row n x)

private theorem mem_search {n : Nat} (hn : n ≤ 283457)
    (r : Nat × Nat) (h : represents n r) : r ∈ search n := by
  obtain ⟨x,y⟩ := r
  obtain ⟨b,k,h⟩ := h
  change x^4 + 2*(y*y) + polygon b k = n at h
  have hx : x < 24 := by
    apply Nat.lt_of_not_ge
    intro hx
    have h4 := Nat.pow_le_pow_left hx 4
    omega
  have hk : k < 755 := by
    apply Nat.lt_of_not_ge
    intro hk
    cases b with
    | false =>
      have hprod : 755 * (755+1) ≤ k * (k+1) := Nat.mul_le_mul hk (Nat.succ_le_succ hk)
      change x^4 + 2*(y*y) + k*(k+1)/2 = n at h
      omega
    | true =>
      have hlin : 3*755-1 ≤ 3*k-1 := by omega
      have hprod := Nat.mul_le_mul hk hlin
      change x^4 + 2*(y*y) + k*(3*k-1)/2 = n at h
      omega
  have hb : b ∈ [false,true] := by cases b <;> simp
  apply List.mem_flatMap.mpr
  refine ⟨x,List.mem_range.mpr hx,List.mem_flatMap.mpr ⟨b,hb,?_⟩⟩
  apply List.mem_filterMap.mpr
  refine ⟨k,List.mem_range.mpr hk,?_⟩
  have hd : (n - (x^4 + polygon b k))/2 = y*y := by omega
  have heq : x^4 + polygon b k + 2*(y*y) = n := by omega
  simp [hd,sqrt_square,heq]

private theorem unique_of_search {n : Nat} {w : Nat × Nat}
    (hn : n ≤ 283457) (hw : represents n w) (hc : search n = [w]) : UniquePair n := by
  refine ⟨w,hw,fun q hq => ?_⟩
  have hm := mem_search hn q hq
  simpa [hc] using hm

set_option maxHeartbeats 4000000
set_option maxRecDepth 30000

theorem unique_254702 : UniquePair 254702 :=
  unique_of_search (w := (21,28)) (by decide) ⟨false,342,by decide +kernel⟩ (by decide +kernel)

theorem unique_283457 : UniquePair 283457 :=
  unique_of_search (w := (10,156)) (by decide) ⟨false,670,by decide +kernel⟩ (by decide +kernel)

def listed : List Nat :=
  [0, 26, 27, 32, 41, 42, 50, 65, 80, 97, 112, 122, 130, 160, 196, 227, 239,
   272, 322, 371, 612, 647, 736, 967, 995, 1007, 1106, 1127, 1205, 1237, 1240,
   1262, 1637, 1657, 1757, 2912, 2987, 3062, 3107, 3524, 3647, 3902, 5387, 5587,
   5657, 6047, 6107, 11462, 13427, 14717, 15002, 17132, 20462, 30082, 35750]

theorem uniqueness_list_false : ¬ (∀ n, UniquePair n → n ∈ listed) := by
  intro h
  exact (by decide : 254702 ∉ listed) (h 254702 unique_254702)

end A262945
#print axioms A262945.unique_254702
#print axioms A262945.unique_283457
#print axioms A262945.uniqueness_list_false
