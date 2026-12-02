import Agafonov.Stream
import Agafonov.MatrixNormality.StableCapitalGeometry
import Mathlib.Data.Matrix.Mul
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.List.Lemmas

/-!
# Probabilistic betting automata

Finite-state probabilistic betting automata of Bienvenu–Cifuentes–Gimbert
(2026), Section 1.3: a stochastic transition kernel on the states for each
observed letter and a nonnegative fair betting multiplier at each state.
The expected capital after a prefix is the finite sum of path weights,
grouped by terminal state (no division by state probabilities), and equals
the mass of the start row times the ordered product of the one-letter
matrices `M_a = D_a T_a`. The matrix family is fair, hence superfair, and
entrywise nonnegative, so it is an instance of the matrix model of
Theorem 7.
-/

namespace Agafonov

open scoped BigOperators Classical
noncomputable section

/-- A finite-state betting procedure with a stochastic transition law and
a nonnegative fair multiplier at each state; Bienvenu–Cifuentes–Gimbert
(2026), Section 1.3. -/
structure ProbabilisticBettingAutomaton (q : ℕ) (S : Type*) [Fintype S] where
  start : S
  transition : S → Fin q → S → ℝ
  transition_nonneg : ∀ s a t, 0 ≤ transition s a t
  transition_sum_one : ∀ s a, ∑ t : S, transition s a t = 1
  betting : S → Fin q → ℝ
  betting_nonneg : ∀ s a, 0 ≤ betting s a
  fair : ∀ s, ∑ a : Fin q, betting s a = (q : ℝ)

namespace ProbabilisticBettingAutomaton

variable {q : ℕ} {S : Type*} [Fintype S]

/-- The entry of a one-letter capital matrix is the product of a betting
multiplier and a transition probability; BCG (2026), Section 1.3. -/
def matrix (B : ProbabilisticBettingAutomaton q S) (a : Fin q) :
    Matrix S S ℝ :=
  fun s t => B.betting s a * B.transition s a t

/-- The initial capital row is concentrated at the initial state;
BCG (2026), Section 1.3, initial capital C₀ = 1. -/
noncomputable def startRow (B : ProbabilisticBettingAutomaton q S) :
    S → ℝ := by
  classical
  exact fun s => if s = B.start then 1 else 0

/-- The matrix of a finite input word is the ordered product of its
one-letter matrices; BCG (2026), equation (1). -/
def wordMatrixList (B : ProbabilisticBettingAutomaton q S)
    (w : List (Fin q)) : Matrix S S ℝ :=
  (w.map B.matrix).prod

/-- The coordinate at a state is its unnormalized expected capital;
the one-step recursion is the state-weighted recurrence in
BCG (2026), proof of Theorem 8, pages 7–8. -/
noncomputable def stateCapital (B : ProbabilisticBettingAutomaton q S)
    (X : ℕ → Fin q) : ℕ → S → ℝ
  | 0 => B.startRow
  | n + 1 => fun t =>
      ∑ s : S, stateCapital B X n s * B.matrix (X n) s t

/-- Expected capital is the sum of the unnormalized terminal-state
capital weights; BCG (2026), equation (1). -/
noncomputable def expectedCapital (B : ProbabilisticBettingAutomaton q S)
    (X : ℕ → Fin q) (n : ℕ) : ℝ :=
  ∑ t : S, B.stateCapital X n t

/-- Expected capital is unbounded on every tail; BCG (2026),
Section 1.3, definition of E-success. -/
def ESucceeds (B : ProbabilisticBettingAutomaton q S)
    (X : ℕ → Fin q) : Prop :=
  ∀ R : ℝ, ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ R ≤ B.expectedCapital X n

private theorem prefixList_succ_snoc {α : Type*} (x : ℕ → α) (n : ℕ) :
    prefixList x (n + 1) = prefixList x n ++ [x n] := by
  rw [prefix_add]
  simp [prefixList]

private theorem sum_vecMul_matrix
    (B : ProbabilisticBettingAutomaton q S) (u : S → ℝ) (a : Fin q) :
    (∑ t : S, Matrix.vecMul u (B.matrix a) t) =
      ∑ s : S, u s * B.betting s a := by
  classical
  simp only [Matrix.vecMul, dotProduct, matrix]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro s _hs
  calc
    (∑ t : S, u s * (B.betting s a * B.transition s a t)) =
        (u s * B.betting s a) * ∑ t : S, B.transition s a t := by
      simp only [mul_assoc, Finset.mul_sum]
    _ = u s * B.betting s a := by
      rw [B.transition_sum_one s a]
      simp

/-- Each entry of a one-letter capital matrix is nonnegative;
BCG (2026), Section 1.3. -/
theorem matrix_nonneg
    (B : ProbabilisticBettingAutomaton q S) (a : Fin q) (s t : S) :
    0 ≤ B.matrix a s t := by
  exact mul_nonneg (B.betting_nonneg s a) (B.transition_nonneg s a t)

/-- Each multiplier is at most the alphabet size, by nonnegativity
and the fairness equation; BCG (2026), Section 1.3. -/
theorem betting_le_alphabet
    (B : ProbabilisticBettingAutomaton q S) (s : S) (a : Fin q) :
    B.betting s a ≤ (q : ℝ) := by
  calc
    B.betting s a ≤ ∑ b : Fin q, B.betting s b :=
      Finset.single_le_sum
        (fun b _hb => B.betting_nonneg s b) (Finset.mem_univ a)
    _ = (q : ℝ) := B.fair s

/-- Summing output mass over letters gives exactly q times the input
mass for every real row; BCG (2026), Definition 6. -/
theorem matrix_family_fair
    (B : ProbabilisticBettingAutomaton q S) (u : S → ℝ) :
    (∑ a : Fin q, ∑ t : S, Matrix.vecMul u (B.matrix a) t) =
      (q : ℝ) * ∑ s : S, u s := by
  classical
  calc
    (∑ a : Fin q, ∑ t : S, Matrix.vecMul u (B.matrix a) t) =
        ∑ a : Fin q, ∑ s : S, u s * B.betting s a := by
      apply Finset.sum_congr rfl
      intro a _ha
      exact sum_vecMul_matrix B u a
    _ = ∑ s : S, u s * ∑ a : Fin q, B.betting s a := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro s _hs
      rw [← Finset.mul_sum]
    _ = (q : ℝ) * ∑ s : S, u s := by
      calc
        _ = ∑ s : S, u s * (q : ℝ) := by
          apply Finset.sum_congr rfl
          intro s _hs
          rw [B.fair s]
        _ = (∑ s : S, u s) * (q : ℝ) := by
          rw [← Finset.sum_mul]
        _ = (q : ℝ) * ∑ s : S, u s := by
          exact mul_comm _ _

/-- The next unnormalized state-capital row is obtained by multiplying
by the matrix of the next input letter; BCG (2026), proof of
Theorem 8, pages 7–8. -/
theorem stateCapital_succ
    (B : ProbabilisticBettingAutomaton q S)
    (X : ℕ → Fin q) (n : ℕ) :
    B.stateCapital X (n + 1) =
      Matrix.vecMul (B.stateCapital X n) (B.matrix (X n)) := by
  rfl

/-- Every coordinate of the unnormalized state-capital row is
nonnegative; BCG (2026), Section 1.3. -/
theorem stateCapital_nonneg
    (B : ProbabilisticBettingAutomaton q S)
    (X : ℕ → Fin q) (n : ℕ) (s : S) :
    0 ≤ B.stateCapital X n s := by
  induction n generalizing s with
  | zero =>
      by_cases hs : s = B.start <;> simp [stateCapital, startRow, hs]
  | succ n ih =>
      change 0 ≤ ∑ s' : S,
        B.stateCapital X n s' * B.matrix (X n) s' s
      apply Finset.sum_nonneg
      intro s' _hs'
      exact mul_nonneg (ih s') (matrix_nonneg B (X n) s' s)

/-- The state-capital row is the initial unit row multiplied by the
ordered matrix product of the input prefix; BCG (2026), equation (1),
pages 7:26–7:30. -/
theorem stateCapital_eq_vecMul
    (B : ProbabilisticBettingAutomaton q S)
    (X : ℕ → Fin q) (n : ℕ) :
    B.stateCapital X n =
      Matrix.vecMul B.startRow
        (B.wordMatrixList (prefixList X n)) := by
  induction n with
  | zero =>
      simp [stateCapital, wordMatrixList]
  | succ n ih =>
      rw [prefixList_succ_snoc, stateCapital_succ, ih, Matrix.vecMul_vecMul]
      apply congrArg (Matrix.vecMul B.startRow)
      change
        B.wordMatrixList (prefixList X n) * B.matrix (X n) =
          B.wordMatrixList (prefixList X n ++ [X n])
      unfold wordMatrixList
      rw [List.map_append, List.prod_append]
      simp

/-- Expected capital is the sum of the coordinates of the initial
row times the prefix matrix product; BCG (2026), equation (1). -/
theorem expectedCapital_eq_matrixMass
    (B : ProbabilisticBettingAutomaton q S)
    (X : ℕ → Fin q) (n : ℕ) :
    B.expectedCapital X n =
      ∑ s : S,
        Matrix.vecMul B.startRow
          (B.wordMatrixList (prefixList X n)) s := by
  unfold expectedCapital
  rw [stateCapital_eq_vecMul]

/-- Expected capital is nonnegative because all terminal-state
capital weights are nonnegative; BCG (2026), Section 1.3. -/
theorem expectedCapital_nonneg
    (B : ProbabilisticBettingAutomaton q S)
    (X : ℕ → Fin q) (n : ℕ) :
    0 ≤ B.expectedCapital X n := by
  unfold expectedCapital
  apply Finset.sum_nonneg
  intro s _hs
  exact stateCapital_nonneg B X n s

/-- The matrices of a probabilistic betting automaton form a fair family.
Bienvenu–Cifuentes–Gimbert, proof of Theorem 8. -/
theorem matrix_fairRows {m : ℕ}
    (B : ProbabilisticBettingAutomaton q (Fin m)) :
    FairRows B.matrix := by
  intro v _hv
  simpa only [RowMass] using matrix_family_fair B v

/-- The matrices of a probabilistic betting automaton form a superfair
family. Bienvenu–Cifuentes–Gimbert, Definition 6. -/
theorem matrix_superfairRows {m : ℕ}
    (B : ProbabilisticBettingAutomaton q (Fin m)) :
    SuperfairRows B.matrix :=
  (matrix_fairRows B).superfairRows

end ProbabilisticBettingAutomaton
end
end Agafonov

#print axioms Agafonov.ProbabilisticBettingAutomaton.matrix_nonneg
#print axioms Agafonov.ProbabilisticBettingAutomaton.betting_le_alphabet
#print axioms Agafonov.ProbabilisticBettingAutomaton.matrix_family_fair
#print axioms Agafonov.ProbabilisticBettingAutomaton.stateCapital_succ
#print axioms Agafonov.ProbabilisticBettingAutomaton.stateCapital_nonneg
#print axioms Agafonov.ProbabilisticBettingAutomaton.stateCapital_eq_vecMul
#print axioms Agafonov.ProbabilisticBettingAutomaton.expectedCapital_eq_matrixMass
#print axioms Agafonov.ProbabilisticBettingAutomaton.expectedCapital_nonneg
#print axioms Agafonov.ProbabilisticBettingAutomaton.matrix_superfairRows

