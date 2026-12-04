import Init

/-!
# Positive rows of OEIS A365658

Gus Wiseman conjectured that the strictly positive rows of A365658 occur at
the positions in A048166. Row n starts at column 1 and ends at column n.
Entry T(n,k) counts partitions of n with k distinct positive submultiset sums.
A048166 consists of the positive integers divisible by their number of
unitary divisors.

The positive rows are exactly 1, 2 and the positive multiples of four.
For n ≥ 4, column 4 supplies the obstruction. A partition with four positive
sums has at most four parts, since its nonempty prefix sums are distinct.
Examining the possible parts leaves only (2a,a,a) and (a,a,a,a).
For n = 4m, every odd column is realized by a single part and some ones.
The even columns use four equal parts for k = 4 and two parts with some
ones for all other k. The proof of `positive_multiple_four` gives these
parts explicitly according to k modulo 6.

The original conjecture was already refuted by @avivorly at n = 60 on
November 28, 2026. Their certificate supplies witnesses for those 60 columns.
Here `positive_row_iff` proves the classification for all positive n, and
`refutes_OEIS` uses row 84. The eight unitary divisors of 84 are
1, 3, 4, 7, 12, 21, 28, 84.

This independent Python 3 check takes the support of the generating
polynomial ∏ (1 + x^t) for each candidate partition. The bits mark the
attainable exponents. A positive part can give zero only when omitted.

```
from math import gcd
n = 84
ranks = set()
for a in range(n + 1):
    for b in range(a, n - a + 1):
        for c in range(b, n - a - b + 1):
            r = n - a - b - c
            bits = (1 << (r + 1)) - 1  # sums 0 through r from the ones
            for t in (a, b, c):
                if t:
                    bits |= bits << t
            ranks.add(bits.bit_count() - 1)
assert ranks == set(range(1, n + 1))
assert [d for d in range(1, n+1) if n % d == 0 and gcd(d, n//d) == 1] == [1,3,4,7,12,21,28,84]
```

Compile with Lean 4.36.0 using `lean -j 1 A365658_positive_rows.lean`.

* https://oeis.org/A365658
* https://oeis.org/history?seq=A365658
* https://oeis.org/A365658/b365658.txt
* https://oeis.org/A048166
* https://github.com/lefttosolve2/open-math-agents/pull/38281
* https://lefttosolve.com/p/oeis-a365658
-/
namespace PositiveRows

/-- Each occurrence may be either omitted or used once. -/
def Subsum : List Nat → Nat → Prop
  | [], x => x = 0
  | a :: p, x => Subsum p x ∨ (a ≤ x ∧ Subsum p (x-a))

/-- Existential form of positivity of the partition count T(n,k). -/
def Occupied (n k : Nat) : Prop :=
  ∃ p : List Nat, p.Pairwise (· ≥ ·) ∧ (∀ x ∈ p, 0 < x) ∧ p.sum = n ∧
    ∃ support : List Nat, support.Nodup ∧ support.length = k+1 ∧
      ∀ x, x ∈ support ↔ Subsum p x

def PositiveRow (n : Nat) : Prop := ∀ k, 1 ≤ k → k ≤ n → Occupied n k

private theorem ones (r x : Nat) : Subsum (List.replicate r 1) x ↔ x ≤ r := by
  induction r generalizing x with
  | zero => simp [Subsum]
  | succ r ih =>
    simp only [List.replicate_succ, Subsum, ih]
    omega

/-- r ones and one separate part give exactly 2r+1 positive sums. -/
theorem oneLarge (r b : Nat) (hb : r < b) : Occupied (b+r) (2*r+1) := by
  refine ⟨b :: List.replicate r 1, ?_, ?_, ?_,
    List.range' 0 (r+1) ++ List.range' b (r+1), ?_, ?_, ?_⟩
  · simp [List.pairwise_cons, List.mem_replicate]; omega
  · simp [List.mem_replicate]; omega
  · simp [List.sum_replicate_nat]
  · simp only [List.nodup_append, (List.nodup_range' (step := 1)), true_and, List.mem_range'_1]
    omega
  · simp; omega
  · intro x
    simp only [List.mem_append, List.mem_range'_1, Subsum, ones]
    omega

/-- Two larger parts whose translated intervals overlap or touch in the middle.
    The first and last intervals are disjoint from the middle. -/
theorem twoLarge (r u v : Nat) (hu : r < u) (huv : u ≤ v) (hgap : v ≤ u+r+1) :
    Occupied (v+u+r) (3*r+2+(v-u)) := by
  refine ⟨v :: u :: List.replicate r 1, ?_, ?_, ?_,
    List.range' 0 (r+1) ++ List.range' u (v-u+r+1) ++ List.range' (u+v) (r+1),
    ?_, ?_, ?_⟩
  · simp [List.pairwise_cons, List.mem_replicate]; omega
  · simp [List.mem_replicate]; omega
  · simp [List.sum_replicate_nat]; omega
  · simp only [List.nodup_append, (List.nodup_range' (step := 1)), List.mem_append, List.mem_range'_1,
      true_and]
    constructor <;> intros <;> omega
  · simp; omega
  · intro x
    simp only [List.mem_append, List.mem_range'_1, Subsum, ones]
    omega

theorem fourEqual (a : Nat) (ha : 0 < a) : Occupied (4*a) 4 := by
  refine ⟨[a,a,a,a], ?_, ?_, ?_, [0,a,2*a,3*a,4*a], ?_, rfl, ?_⟩
  · simp [List.pairwise_cons]
  · simpa using ha
  · simp; omega
  · simp; omega
  · intro x
    simp only [List.mem_cons, List.not_mem_nil, or_false, Subsum]
    omega

private theorem occupied_of_eq {n k m j : Nat} (h : Occupied n k) (hn : n = m) (hk : k = j) :
    Occupied m j := hn ▸ hk ▸ h

theorem positive_multiple_four (m : Nat) (hm : 0 < m) : PositiveRow (4*m) := by
  intro k hk hkn
  by_cases hodd : k % 2 = 1
  · let r := k/2
    have h := oneLarge r (4*m-r) (by dsimp [r]; omega)
    apply occupied_of_eq h <;> dsimp only [r] <;> omega
  by_cases hfour : k = 4
  · exact hfour ▸ fourEqual m hm
  let s := k/6
  by_cases hzero : k % 6 = 0
  · have h := twoLarge (2*s-1) (2*m-s) (2*m-s+1)
        (by dsimp [s]; omega) (by omega) (by dsimp [s]; omega)
    apply occupied_of_eq h <;> dsimp only [s] <;> omega
  by_cases htwo : k % 6 = 2
  · have h := twoLarge (2*s) (2*m-s) (2*m-s) (by dsimp [s]; omega) (by omega) (by omega)
    apply occupied_of_eq h <;> dsimp only [s] <;> omega
  · have h := twoLarge (2*s) (2*m-s-1) (2*m-s+1)
        (by dsimp [s]; omega) (by omega) (by dsimp [s]; omega)
    apply occupied_of_eq h <;> dsimp only [s] <;> omega

/-- Unitary divisors are the positive divisors coprime to their cofactors. -/
def unitaryCount (n : Nat) : Nat :=
  ((List.range (n+1)).filter fun d =>
    0 < d && n % d == 0 && Nat.gcd d (n/d) == 1).length

private def partialSums : List Nat → List Nat
  | [] => [0]
  | a :: p => 0 :: (partialSums p).map (a + ·)

private theorem partial_length (p : List Nat) : (partialSums p).length = p.length + 1 := by
  induction p <;> simp [partialSums, *]

private theorem subsum_zero (p : List Nat) : Subsum p 0 := by
  induction p with
  | nil => rfl
  | cons a p ih => exact Or.inl ih

private theorem partial_subsum (p : List Nat) {x : Nat} (hx : x ∈ partialSums p) :
    Subsum p x := by
  induction p generalizing x with
  | nil => simpa [partialSums, Subsum] using hx
  | cons a p ih =>
    simp only [partialSums, List.mem_cons, List.mem_map] at hx
    rcases hx with rfl | ⟨y, hy, rfl⟩
    · exact subsum_zero _
    · exact Or.inr ⟨by omega, by simpa using ih hy⟩

private theorem partial_nodup (p : List Nat) (hp : ∀ x ∈ p, 0 < x) :
    (partialSums p).Nodup := by
  induction p with
  | nil => simp [partialSums]
  | cons a p ih =>
    have ha := hp a (by simp)
    rw [partialSums, List.nodup_cons]
    constructor
    · simp only [List.mem_map]; rintro ⟨x, _, hx⟩; omega
    · apply List.pairwise_map.mpr
      exact (ih fun x hx => hp x (by simp [hx])).imp (by intros; omega)

private theorem max_parts {p support : List Nat} (hp : ∀ x ∈ p, 0 < x)
    (hs : ∀ x, x ∈ support ↔ Subsum p x) : p.length + 1 ≤ support.length := by
  rw [← partial_length]
  exact (partial_nodup p hp).length_le_of_subset fun _ hx => (hs _).2 (partial_subsum p hx)

private theorem lower_count {p support : List Nat} (hs : ∀ x, x ∈ support ↔ Subsum p x)
    (xs : List Nat) (hn : xs.Nodup) (h : ∀ x ∈ xs, Subsum p x) :
    xs.length ≤ support.length :=
  hn.length_le_of_subset fun _ hx => (hs _).2 (h _ hx)

private theorem upper_count {p support : List Nat} (hs : ∀ x, x ∈ support ↔ Subsum p x)
    (hn : support.Nodup) (xs : List Nat) (h : ∀ x, Subsum p x → x ∈ xs) :
    support.length ≤ xs.length :=
  hn.length_le_of_subset fun _ hx => h _ ((hs _).1 hx)

/-- A partition with exactly four positive subset sums has total divisible by four. -/
theorem four_column {n : Nat} (h : Occupied n 4) : 4 ∣ n := by
  obtain ⟨p, hsort, hp, rfl, support, hn, hlen, hs⟩ := h
  have parts := max_parts hp hs
  match p with
  | [] => exact ⟨0, rfl⟩
  | [a] =>
    have h := upper_count hs hn [0,a] (by simp [Subsum]; omega)
    simp at h; omega
  | [a,b] =>
    have h := upper_count hs hn [0,a,b,a+b] (by simp [Subsum]; omega)
    simp at h; omega
  | [a,b,c] =>
    simp [List.pairwise_cons] at hsort
    simp at hp
    by_cases hab : a = b
    · subst a
      by_cases hbc : b = c
      · subst b
        have h := upper_count hs hn [0,c,2*c,3*c] (by simp [Subsum]; omega)
        simp at h; omega
      · have h := lower_count hs [0,c,b,b+c,2*b,2*b+c] (by simp; omega) (by simp [Subsum]; omega)
        simp at h; omega
    · by_cases hbc : b = c
      · subst b
        by_cases hac : a = 2*c
        · exact ⟨c, by simp; omega⟩
        · have h := lower_count hs [0,c,2*c,a,a+c,a+2*c] (by simp; omega) (by simp [Subsum]; omega)
          simp at h; omega
      · have h := lower_count hs [0,c,b,a,a+b,a+b+c] (by simp; omega) (by simp [Subsum]; omega)
        simp at h; omega
  | [a,b,c,d] =>
    simp [List.pairwise_cons] at hsort
    simp at hp
    by_cases had : a = d
    · exact ⟨a, by simp; omega⟩
    · have h := lower_count hs [0,d,a,a+b,a+b+c,a+b+c+d] (by simp; omega) (by simp [Subsum]; omega)
      simp at h; omega
  | _ :: _ :: _ :: _ :: _ :: _ =>
    simp at parts; omega

private theorem two_column {n : Nat} (h : Occupied n 2) : 2 ∣ n := by
  obtain ⟨p, _, hp, rfl, support, hn, hlen, hs⟩ := h
  have parts := max_parts hp hs
  match p with
  | [] => exact ⟨0, rfl⟩
  | [a] =>
    have h := upper_count hs hn [0,a] (by simp [Subsum]; omega)
    simp at h; omega
  | [a,b] =>
    simp at hp
    by_cases hab : a = b
    · exact ⟨a, by simp; omega⟩
    · have h := lower_count hs [0,b,a,a+b] (by simp; omega) (by simp [Subsum])
      simp at h; omega
  | _ :: _ :: _ :: _ =>
    simp at parts; omega

/-- Exactly rows 1, 2 and the positive multiples of 4 are strictly positive. -/
theorem positive_row_iff (n : Nat) (hn : 0 < n) :
    PositiveRow n ↔ n = 1 ∨ n = 2 ∨ 4 ∣ n := by
  constructor
  · intro h
    by_cases hfour : 4 ≤ n
    · exact Or.inr (Or.inr (four_column (h 4 (by decide) hfour)))
    by_cases hthree : n = 3
    · subst n
      have := two_column (h 2 (by decide) (by decide))
      omega
    omega
  · rintro (rfl | rfl | ⟨m, rfl⟩)
    · intro k hk hi
      have : k = 1 := by omega
      subst k
      exact oneLarge 0 1 (by decide)
    · intro k hk hi
      by_cases h : k = 1
      · subst k; exact oneLarge 0 2 (by decide)
      · have : k = 2 := by omega
        subst k
        exact twoLarge 0 1 1 (by decide) (by decide) (by decide)
    · exact positive_multiple_four m (by omega)

theorem row84 : PositiveRow 84 := positive_multiple_four 21 (by decide)
theorem unitary84 : unitaryCount 84 = 8 := by decide
theorem refutes_OEIS :
    ¬ (∀ n, 1 ≤ n → (PositiveRow n ↔ unitaryCount n ∣ n)) := by
  intro h
  have hd := (h 84 (by decide)).mp row84
  rw [unitary84] at hd
  exact (by decide : ¬ (8 ∣ 84)) hd

#print axioms positive_multiple_four
#print axioms positive_row_iff
#print axioms row84
#print axioms unitary84
#print axioms refutes_OEIS

end PositiveRows
