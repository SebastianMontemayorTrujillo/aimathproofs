import Std

/-!
A373183, conjecture 5 (M. Kurkov, 19 June 2024).
See https://oeis.org/A373183/internal, https://oeis.org/A329369/internal
and https://oeis.org/A357990/internal. Indices are natural numbers.
All arithmetic differences in the definition of the coefficients are signed.
-/
namespace OEIS.A373183

/-- Exponents of the powers of two occurring in n, greatest first. -/
def exponents (n : Nat) : List Nat :=
  ((List.range (n.log2 + 1)).filter n.testBit).reverse

/-- Number of zeros after each 1 up to the next 1 or the end of the word.
The first gap gives A290255. Removing the first gap clears the leading
one and discards any leading zeros, as in A053645. -/
def gaps : List Nat → List Nat
  | [] => []
  | p :: ps => (p - ((ps.head?.map (· + 1)).getD 0)) :: gaps ps

/-- Absolute unsigned Stirling cycle number. -/
def stirling : Nat → Nat → Nat
  | 0, j => if j = 0 then 1 else 0
  | _ + 1, 0 => 0
  | r + 1, j + 1 => r * stirling r (j + 1) + stirling r j

def factorial : Nat → Nat
  | 0 => 1
  | r + 1 => (r + 1) * factorial r

/-- Coefficient d from the formula immediately preceding conjecture 5.
The first argument is the list of binary gaps of n. -/
def coeff : List Nat → Nat → Nat → Int
  | _, _, 0 => 0
  | [], k, j+1 => if j+1 ≤ k then stirling k (k-j) else 0
  | g :: gs, k, j+1 =>
      (k+1 : Int)^g * coeff gs (k+1) (j+1) -
      (k : Int)^(g+1) * coeff gs k j

/-- A357990 from its defining finite difference, on the same binary gaps. -/
def arrayValue : List Nat → Nat → Int
  | [], _ => 1
  | g :: gs, k =>
      (k+1 : Int)^(g+1) * arrayValue gs (k+1) -
      (k : Int)^(g+1) * arrayValue gs k

/-- Insert an element at every position, giving each permutation exactly once
when the element is new. -/
def insertEverywhere (x : Nat) : List Nat → List (List Nat)
  | [] => [[x]]
  | y :: ys => (x :: y :: ys) :: (insertEverywhere x ys).map (y :: ·)

def perms : List Nat → List (List Nat)
  | [] => [[]]
  | x :: xs => (perms xs).flatMap (insertEverywhere x)

/-- Excedances, scanned from left to right as in A329369's binary word.
The final position of a permutation can never be an excedance. Both
positions and permuted values are shifted down by one here. -/
def excedanceCode (p : List Nat) : Nat :=
  (p.dropLast.zipIdx).foldl
    (fun acc (v, j) => 2 * acc + if j < v then 1 else 0) 0

def excedanceCount (n : Nat) : Nat :=
  let width := if n = 0 then 0 else n.log2 + 1
  ((perms (List.range (width+1))).filter (fun p => excedanceCode p == n)).length

/-- A001511(u) for positive u. -/
def ruler (u : Nat) : Nat :=
  ((List.range (u.log2+1)).takeWhile (fun j => !(u.testBit j))).length + 1

def lhs (n k m q : Nat) : Int :=
  let es := exponents n
  let upper := es.length + k
  let lower := ruler (n+1)
  ((List.range (upper+1)).filter (fun i => lower ≤ i)).foldl
    (fun acc i => acc + coeff (gaps es) k (upper+1-i) *
      (excedanceCount (2^m * (2^(i-1)-1) + q) : Int)) 0

def rhs (n k m q : Nat) : Int :=
  (factorial k : Int) * arrayValue (gaps (exponents (2^m*n+q))) k

def ConjectureFive : Prop :=
  ∀ n k m q : Nat, 0 < k → lhs n k m q = rhs n k m q

theorem within_dyadic_block : lhs 0 2 1 0 = 4 ∧ rhs 0 2 1 0 = 2 := by
  decide

theorem positive_parameters : lhs 1 2 1 2 = 22 ∧ rhs 1 2 1 2 = 38 := by
  set_option maxRecDepth 16384 in decide

theorem conjecture_five_false : ¬ ConjectureFive := by
  intro h
  have he := h 0 2 1 0 (by decide)
  rw [within_dyadic_block.1, within_dyadic_block.2] at he
  contradiction

#print axioms conjecture_five_false
#print axioms positive_parameters
end OEIS.A373183
