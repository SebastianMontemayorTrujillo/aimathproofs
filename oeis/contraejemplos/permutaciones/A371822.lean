import Init

/-!
# A371822 and the predicted 6-superpattern in row 17

The displayed row 14 is 11,6,1,14,9,4,12,7,2,10,5,13,8,3.
After three insertions and arbitrary rotations, deleting the new labels
15,16,17 must leave a rotation of this row. There are therefore
14 · binom(17,3) · 3! = 57120 candidates. The accompanying C++ checker
covers all of them: 6044 contain both monotone patterns of length 6 and
none of those contains all 720 patterns. The accompanying checker also
recomputes the greedy continuation. Its row 17 contains 710 patterns.

These Lean theorems certify the missing increasing and decreasing six-patterns
in the computed row and its reverse. The exhaustive bound on every continuation
and the identification of the greedy row are checked by verify_A371822.cpp.

https://oeis.org/A371822
https://oeis.org/A371822/b371822.txt
https://oeis.org/A371823
https://oeis.org/A342474
https://arxiv.org/abs/1810.08252 (section 6)
-/

namespace A371822

/-- During a search, each pair records a pattern value and the matching word value.
For pairwise distinct entries, a new pair fits exactly when it preserves every
comparison with previously chosen pairs. Skipping a word position is always allowed. -/
def embeds (word pattern : List Nat) (matched : List (Nat × Nat)) : Bool :=
  match word, pattern with
  | _, [] => true
  | [], _ :: _ => false
  | x :: xs, p :: ps =>
    (matched.all (fun q => decide (q.1 < p) == decide (q.2 < x)) &&
      embeds xs ps ((p, x) :: matched)) || embeds xs (p :: ps) matched
termination_by structural word

def Superpattern (k : Nat) (word : List Nat) : Prop :=
  ∀ p : List Nat, p.Perm (List.range' 1 k) → embeds word p [] = true

def row17 : List Nat := [8,3,16,11,6,1,14,9,17,4,12,7,15,2,10,5,13]

theorem valid_row : row17.Perm (List.range' 1 17) := by decide

theorem missing_monotone :
    embeds row17 [1,2,3,4,5,6] [] = false ∧
    embeds row17 [6,5,4,3,2,1] [] = false := by decide

theorem greedy_row_not_superpattern : ¬ Superpattern 6 row17 := by
  intro h
  have contradiction := h [1,2,3,4,5,6] (by decide)
  rw [missing_monotone.1] at contradiction
  contradiction

theorem reverse_row_not_superpattern : ¬ Superpattern 6 row17.reverse := by
  intro h
  have contradiction := h [1,2,3,4,5,6] (by decide)
  have absent : embeds row17.reverse [1,2,3,4,5,6] [] = false := by decide
  rw [absent] at contradiction
  contradiction

#print axioms greedy_row_not_superpattern
#print axioms reverse_row_not_superpattern

end A371822
