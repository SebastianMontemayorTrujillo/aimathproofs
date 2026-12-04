import Init
import Init.Data.Nat.Sqrt.Lemmas

/-!
# A077653, the conjecture for arbitrary starting triples

The COMMENTS in https://oeis.org/A077653 propose an eventual shifted floor
square root for the running maximum of every unbounded orbit.  The seed
(2,4,4) stays even and reaches arbitrarily large values.  For each integer
shift, the claimed formula takes odd values at arbitrarily large indices.
The source indexes the initial three terms by 1, 2, 3. Its examples make
clear that the maximum is taken over the orbit of the chosen starting triple.
The earliest visible revision already gives the claim without a coprimality
restriction: https://oeis.org/history?seq=A077653&start=10 .

Write a state as three successive terms. Five steps from the seed give
(0,8,2). Starting from (2j,2d,2(j+1)) with d>0, two steps replace
(j,d) by (j+1,d-1). At d=0, one step gives (0,2(j+1),2).
Thus (0,2k,2) occurs for every k≥4. All terms and all prefix maxima
are even. For every shift w and sufficiently large odd q, the positive
index n=q²-w gives floor(sqrt(n+w))=q.

Independent check: homogeneity doubles every term of the original orbit
with seed (1,2,2). Together with the FORMULA field of A077653 this gives
M(n)=2*floor(sqrt(n+9)) for n≥5. Direct integer iteration agrees with
twice all 10000 terms of https://oeis.org/A077653/b077653.txt and with
that expression at all indices from 5 through 10000. The formal proof
below derives unboundedness and the parity obstruction from the recurrence.
-/

namespace A077653

structure Triple where
  x : Nat
  y : Nat
  z : Nat
  deriving DecidableEq

/-- The next term is |z-y-x|, expressed using natural-number subtraction. -/
def step (s : Triple) : Triple :=
  ⟨s.y, s.z, (s.x + s.y - s.z) + (s.z - (s.x + s.y))⟩

def run : Nat → Triple → Triple
  | 0, s => s
  | n + 1, s => step (run n s)

/-- Index zero is a dummy. The seed starts at index one. -/
def term (s : Triple) : Nat → Nat
  | 0 => 0
  | n + 1 => (run n s).x

/-- At a positive index this is the maximum of terms 1 through n. -/
def runningMax (s : Triple) : Nat → Nat
  | 0 => 0
  | n + 1 => max (runningMax s n) (term s (n + 1))

def unbounded (s : Triple) : Prop :=
  ∀ B : Nat, ∃ n : Nat, 0 < n ∧ B < term s n

/-- Taking toNat of the radicand has no effect for sufficiently large n. -/
def shiftedSquareRoot (s : Triple) : Prop :=
  ∃ N w : Int, ∀ n : Nat, 0 < n → N < (n : Int) →
    runningMax s n = Nat.sqrt ((n : Int) + w).toNat

def witness : Triple := ⟨2, 4, 4⟩

private theorem run_add (n m : Nat) (s : Triple) :
    run (n + m) s = run m (run n s) := by
  induction m with
  | zero => rfl
  | succ m ih => exact congrArg step ih

private def Reaches (s t : Triple) : Prop := ∃ n, run n s = t

private theorem reaches_trans {s t u : Triple} :
    Reaches s t → Reaches t u → Reaches s u := by
  rintro ⟨n, hn⟩ ⟨m, hm⟩
  exact ⟨n + m, by rw [run_add, hn, hm]⟩

/-- The two indices in a block give the increasing and decreasing components. -/
private def block (j d : Nat) : Triple := ⟨2*j, 2*d, 2*(j+1)⟩

private theorem pairStep (j d : Nat) :
    run 2 (block j (d+1)) = block (j+1) d := by
  simp [run, step, block, Triple.mk.injEq] <;> omega

private theorem blockEnd (j : Nat) :
    run 1 (block j 0) = block 0 (j+1) := by
  simp [run, step, block, Triple.mk.injEq] <;> omega

private theorem finishBlock (d j : Nat) :
    Reaches (block j d) (block 0 (j+d+1)) := by
  induction d generalizing j with
  | zero => exact ⟨1, blockEnd j⟩
  | succ d ih =>
    have h := reaches_trans (show Reaches (block j (d+1)) (block (j+1) d)
      from ⟨2, pairStep j d⟩) (ih (j+1))
    rwa [show (j+1)+d+1 = j+(d+1)+1 by omega] at h

private theorem blocksReachable (k : Nat) : Reaches witness (block 0 (4+k)) := by
  induction k with
  | zero => exact ⟨5, by decide⟩
  | succ k ih =>
    have h := reaches_trans ih (finishBlock (4+k) 0)
    simpa only [Nat.zero_add, Nat.add_succ] using h

theorem witness_unbounded : unbounded witness := by
  intro B
  obtain ⟨i, hi⟩ := blocksReachable B
  refine ⟨i+2, by omega, ?_⟩
  change B < (run i witness).y
  rw [hi]
  dsimp [block]
  omega

private def allEven (s : Triple) : Prop := s.x % 2 = 0 ∧ s.y % 2 = 0 ∧ s.z % 2 = 0

private theorem step_even (s : Triple) (h : allEven s) : allEven (step s) := by
  rcases h with ⟨hx, hy, hz⟩
  exact ⟨hy, hz, by dsimp [step]; omega⟩

private theorem orbit_even (n : Nat) : allEven (run n witness) := by
  induction n with
  | zero => exact ⟨rfl, rfl, rfl⟩
  | succ n ih => exact step_even _ ih

private theorem max_even (n : Nat) : runningMax witness n % 2 = 0 := by
  induction n with
  | zero => decide
  | succ n ih =>
    change max (runningMax witness n) (run n witness).x % 2 = 0
    rcases Nat.le_total (runningMax witness n) (run n witness).x with h | h
    · rw [Nat.max_eq_right h]
      exact (orbit_even n).1
    · rwa [Nat.max_eq_left h]

private theorem sqrt_square (q : Nat) : Nat.sqrt (q*q) = q := by
  have h₁ := Nat.mul_self_le_mul_self_iff.mp (Nat.sqrt_le (q*q))
  have h₂ := Nat.mul_self_lt_mul_self_iff.mp (Nat.lt_succ_sqrt (q*q))
  omega

private theorem large_index (N w : Int) (q s : Nat)
    (hq : q = 2*(N.toNat + w.toNat + 1)+1) (hs : q ≤ s) :
    N < (s : Int) - w ∧ 0 < (s : Int) - w := by omega

theorem witness_no_shift : ¬ shiftedSquareRoot witness := by
  rintro ⟨N, w, h⟩
  let q := 2 * (N.toNat + w.toNat + 1) + 1
  let n := ((q*q : Nat) : Int) - w
  have hlarge : N < n ∧ 0 < n := large_index N w q (q*q) rfl (Nat.le_mul_self q)
  have hindex : (n.toNat : Int) = n := Int.toNat_of_nonneg (by omega)
  have hrad : ((n.toNat : Int) + w).toNat = q*q := by
    rw [hindex]
    dsimp [n]
    omega
  have value := h n.toNat (by omega) (by omega)
  rw [hrad, sqrt_square] at value
  have he := max_even n.toNat
  rw [value] at he
  dsimp [q] at he
  omega

/-- Explicit positive starting triple and a refutation of the universal claim. -/
theorem counterexample : unbounded witness ∧ ¬ shiftedSquareRoot witness :=
  ⟨witness_unbounded, witness_no_shift⟩

theorem conjecture_false :
    ¬ (∀ s : Triple, 0 < s.x → 0 < s.y → 0 < s.z → unbounded s → shiftedSquareRoot s) :=
  fun h => counterexample.2 (h witness (by decide) (by decide) (by decide) counterexample.1)

#print axioms A077653.conjecture_false

end A077653
