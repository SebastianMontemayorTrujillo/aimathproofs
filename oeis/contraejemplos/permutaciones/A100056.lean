import Init

/-!
# Golden-ratio order does not maximize the sum of successive jumps

A054065 orders the labels 1 through n by the fractional parts of hφ, where
φ = (1+√5)/2. A100056 takes the sum of the absolute differences along this
order. Its conjecture asserts that this is the largest sum among all orders
of the labels. The entry begins at n=2.

This file checks a counterexample at n=5 directly from the defining order.
The same witness was previously published in open-math-agents PR 26494.

In fact every n ≥ 5 fails. The following general argument is given in prose.
For such n the largest and smallest fractional parts are separated by at least
{3φ} − {5φ} = 4 − 2φ. Consecutive labels have fractional parts separated by
φ−1 or 2−φ. Both are strictly below 4−2φ since 1 < φ < 5/3. Hence the labels
at the two endpoints of the golden order differ by at least two.

Closing the path into a cycle adds at least two to its variation. Any cycle
crosses the cut after label k at most 2 min(k,n−k) times because each vertex
on its smaller side has degree two. Summing over cuts gives cyclic variation
at most floor(n²/2). The golden path therefore scores at most floor(n²/2)−2.
For even n=2m the alternating cycle m,m+1,m−1,m+2,...,1,2m has variation
2(sum of high labels − sum of low labels) = 2m² and a unit edge. For odd
n=2m+1, begin with m,m+2,m−1,m+3,...,1,2m+1 and insert m+1 between m and
m+2. Insertion preserves variation, which is 2m(m+1), and creates a unit edge.
Deleting a unit edge produces a path of variation floor(n²/2)−1 in both cases.
The golden order does attain the maximum at n=2,3,4.

* https://oeis.org/A100056
* https://oeis.org/A054065
* https://oeis.org/A047838
* https://github.com/lefttosolve2/open-math-agents/pull/26494
* https://doi.org/10.1016/S0195-6698(05)80011-3
* https://doi.org/10.4230/LIPIcs.CPM.2021.11
-/

namespace A100056

/-- Exact sign test for a + b√5. In the opposite-sign cases we compare squares. -/
def surdNonnegative (a b : Int) : Bool :=
  if 0 ≤ b then
    decide (0 ≤ a ∨ a * a ≤ 5 * b * b)
  else
    decide (0 ≤ a ∧ 5 * b * b ≤ a * a)

/-- Count positive integers k ≤ hφ. Since φ < 2, 2h suffices as a cutoff.
The condition 2k ≤ h + h√5 is equivalent to (max(2k−h,0))² ≤ 5h².
The subtraction in this expression is natural subtraction. -/
def goldenFloor (h : Nat) : Nat :=
  ((List.range' 1 (2 * h)).filter fun k => decide ((2 * k - h)^2 ≤ 5 * h * h)).length

/-- Twice ({jφ}−{iφ}) is d − 2(floor(jφ)−floor(iφ)) + d√5 for d=j−i. -/
def fractionLE (i j : Nat) : Bool :=
  let d : Int := (j : Int) - i
  surdNonnegative (d - 2 * ((goldenFloor j : Int) - goldenFloor i)) d

private def insertLabel (x : Nat) : List Nat → List Nat
  | [] => [x]
  | y :: ys => if fractionLE x y then x :: y :: ys else y :: insertLabel x ys

def goldenRow (n : Nat) : List Nat :=
  (List.range' 1 n).foldr insertLabel []

def variation (xs : List Nat) : Nat :=
  ((xs.zip xs.tail).map fun p => ((p.1 : Int) - p.2).natAbs).sum

def MaximalAt (n : Nat) : Prop :=
  ∀ xs : List Nat, xs.Perm (List.range' 1 n) → variation xs ≤ variation (goldenRow n)

theorem goldenRow_five : goldenRow 5 = [5, 2, 4, 1, 3] := by decide

theorem goldenVariation_five : variation (goldenRow 5) = 10 := by
  rw [goldenRow_five]
  decide

theorem witness :
    [2, 5, 1, 4, 3].Perm (List.range' 1 5) ∧ variation [2, 5, 1, 4, 3] = 11 := by
  decide

theorem failure_at_five : ¬ MaximalAt 5 := by
  intro h
  have bound := h _ witness.1
  rw [witness.2, goldenVariation_five] at bound
  exact (by decide : ¬ (11 ≤ 10)) bound

theorem disproof : ¬ (∀ n, 2 ≤ n → MaximalAt n) :=
  fun h => failure_at_five (h 5 (by decide))

#print axioms disproof

end A100056
