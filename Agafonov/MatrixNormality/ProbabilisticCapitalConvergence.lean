import Agafonov.MatrixNormality.ProbabilisticBettingAutomaton
import Agafonov.MatrixNormality.NormalMatrixConvergence
import Agafonov.MatrixNormality.StableCapitalGeometry
import Agafonov.MatrixNormality.WordRiskCompensation
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.BigOperators

/-!
# Exponential convergence of probabilistic expected capital

A finite-state probabilistic betting automaton can be relabelled by
Fintype.equivFin without changing any path weight or expected
capital. The transported letter matrices are nonnegative and
superfair, so Theorem 7 applies to the initial state row. This proves
the exponential convergence assertion of Bienvenu–Cifuentes–Gimbert
(2026), Theorem 8.
-/

namespace Agafonov

open Filter Topology
open scoped BigOperators

/-- Relabel the finite state space by its canonical equivalence with
a finite initial segment. Bienvenu–Cifuentes–Gimbert (2026),
Theorem 8, finite-state matrix representation. -/
noncomputable def pbaFinEquiv {S : Type*} [Fintype S] :
    S ≃ Fin (Fintype.card S) :=
  Fintype.equivFin S

private noncomputable def pbaFinTransport {q : ℕ}
    {S : Type*} [Fintype S]
    (B : ProbabilisticBettingAutomaton q S) :
    ProbabilisticBettingAutomaton q (Fin (Fintype.card S)) := by
  classical
  let e : S ≃ Fin (Fintype.card S) := pbaFinEquiv
  refine
    { start := e B.start
      transition := fun i a j =>
        B.transition (e.symm i) a (e.symm j)
      transition_nonneg := ?_
      transition_sum_one := ?_
      betting := fun i a => B.betting (e.symm i) a
      betting_nonneg := ?_
      fair := ?_ }
  · intro i a j
    exact B.transition_nonneg (e.symm i) a (e.symm j)
  · intro i a
    calc
      (∑ j : Fin (Fintype.card S),
          B.transition (e.symm i) a (e.symm j)) =
        ∑ s : S, B.transition (e.symm i) a s :=
          Equiv.sum_comp e.symm
            (fun s : S => B.transition (e.symm i) a s)
      _ = 1 := B.transition_sum_one (e.symm i) a
  · intro i a
    exact B.betting_nonneg (e.symm i) a
  · intro i
    exact B.fair (e.symm i)

private theorem pbaFinTransport_startRow {q : ℕ}
    {S : Type*} [Fintype S]
    (B : ProbabilisticBettingAutomaton q S)
    (i : Fin (Fintype.card S)) :
    (pbaFinTransport B).startRow i =
      B.startRow ((pbaFinEquiv (S := S)).symm i) := by
  classical
  simp [pbaFinTransport, ProbabilisticBettingAutomaton.startRow,
    Equiv.symm_apply_eq]

private theorem pbaFinTransport_matrix {q : ℕ}
    {S : Type*} [Fintype S]
    (B : ProbabilisticBettingAutomaton q S)
    (a : Fin q) (i j : Fin (Fintype.card S)) :
    (pbaFinTransport B).matrix a i j =
      B.matrix a ((pbaFinEquiv (S := S)).symm i)
        ((pbaFinEquiv (S := S)).symm j) := by
  rfl

/-- The letter-matrix family of the relabelled automaton.
Bienvenu–Cifuentes–Gimbert (2026), Theorem 8, equation (1). -/
noncomputable def pbaFinMatrix {q : ℕ}
    {S : Type*} [Fintype S]
    (B : ProbabilisticBettingAutomaton q S) :
    Fin q → Matrix (Fin (Fintype.card S)) (Fin (Fintype.card S)) ℝ :=
  (pbaFinTransport B).matrix

/-- The initial unit row of the relabelled automaton.
Bienvenu–Cifuentes–Gimbert (2026), Theorem 8, equation (1). -/
noncomputable def pbaFinStartRow {q : ℕ}
    {S : Type*} [Fintype S]
    (B : ProbabilisticBettingAutomaton q S) :
    Fin (Fintype.card S) → ℝ :=
  (pbaFinTransport B).startRow

/-- A PBA's start state makes its finite state space nonempty.
Bienvenu–Cifuentes–Gimbert (2026), Section 1.3. -/
theorem pbaFinCard_pos {q : ℕ}
    {S : Type*} [Fintype S]
    (B : ProbabilisticBettingAutomaton q S) :
    0 < Fintype.card S := by
  exact Fintype.card_pos_iff.mpr ⟨B.start⟩

/-- Every relabelled one-letter matrix is entrywise nonnegative.
Bienvenu–Cifuentes–Gimbert (2026), Theorem 8, equation (1). -/
theorem pbaFinMatrix_nonneg {q : ℕ}
    {S : Type*} [Fintype S]
    (B : ProbabilisticBettingAutomaton q S) :
    ∀ a i j, 0 ≤ pbaFinMatrix B a i j := by
  intro a i j
  exact ProbabilisticBettingAutomaton.matrix_nonneg
    (pbaFinTransport B) a i j

/-- The relabelled matrix family is superfair on every nonnegative row.
Bienvenu–Cifuentes–Gimbert (2026), Theorem 8, equation (1). -/
theorem pbaFinMatrix_superfair {q : ℕ}
    {S : Type*} [Fintype S]
    (B : ProbabilisticBettingAutomaton q S) :
    SuperfairRows (pbaFinMatrix B) := by
  exact ProbabilisticBettingAutomaton.matrix_superfairRows
    (pbaFinTransport B)

/-- The relabelled initial state row is nonnegative.
Bienvenu–Cifuentes–Gimbert (2026), Theorem 8, equation (1). -/
theorem pbaFinStartRow_nonneg {q : ℕ}
    {S : Type*} [Fintype S]
    (B : ProbabilisticBettingAutomaton q S) :
    NonnegRow (pbaFinStartRow B) := by
  intro i
  simp only [pbaFinStartRow]
  rw [pbaFinTransport_startRow B i]
  simp only [ProbabilisticBettingAutomaton.startRow]
  split_ifs <;> norm_num

private theorem pbaFin_stateCapital_reindex {q : ℕ}
    {S : Type*} [Fintype S]
    (B : ProbabilisticBettingAutomaton q S)
    (X : ℕ → Fin q) (n : ℕ) :
    (pbaFinTransport B).stateCapital X n =
      fun i => B.stateCapital X n
        ((pbaFinEquiv (S := S)).symm i) := by
  classical
  let e : S ≃ Fin (Fintype.card S) := pbaFinEquiv
  induction n with
  | zero =>
      funext i
      change (pbaFinTransport B).startRow i =
        B.startRow (e.symm i)
      exact pbaFinTransport_startRow B i
  | succ n ih =>
      funext i
      change
        (∑ j : Fin (Fintype.card S),
          (pbaFinTransport B).stateCapital X n j *
            (pbaFinTransport B).matrix (X n) j i) =
        ∑ s : S,
          B.stateCapital X n s * B.matrix (X n) s (e.symm i)
      calc
        _ =
          ∑ j : Fin (Fintype.card S),
            B.stateCapital X n (e.symm j) *
              B.matrix (X n) (e.symm j) (e.symm i) := by
                apply Finset.sum_congr rfl
                intro j _hj
                rw [ih, pbaFinTransport_matrix B (X n) j i]
        _ =
          ∑ s : S,
            B.stateCapital X n s * B.matrix (X n) s (e.symm i) :=
          Equiv.sum_comp e.symm
            (fun s : S =>
              B.stateCapital X n s * B.matrix (X n) s (e.symm i))

/-- Expected capital is unchanged by relabelling the finite state space.
This is the exact finite-horizon matrix identity in the proof of
Bienvenu–Cifuentes–Gimbert (2026), Theorem 8. -/
theorem pba_expectedCapital_reindex {q : ℕ}
    {S : Type*} [Fintype S]
    (B : ProbabilisticBettingAutomaton q S)
    (X : ℕ → Fin q) (n : ℕ) :
    B.expectedCapital X n =
      RowMass (Matrix.vecMul (pbaFinStartRow B)
        (wordMatrixList (pbaFinMatrix B) (prefixList X n))) := by
  classical
  let e : S ≃ Fin (Fintype.card S) := pbaFinEquiv
  have hstate := pbaFin_stateCapital_reindex B X n
  calc
    B.expectedCapital X n =
        ∑ s : S, B.stateCapital X n s := rfl
    _ = ∑ i : Fin (Fintype.card S),
          B.stateCapital X n (e.symm i) :=
      (Equiv.sum_comp e.symm
        (fun s : S => B.stateCapital X n s)).symm
    _ = ∑ i : Fin (Fintype.card S),
          (pbaFinTransport B).stateCapital X n i := by
      apply Finset.sum_congr rfl
      intro i _hi
      exact (congrFun hstate i).symm
    _ = (pbaFinTransport B).expectedCapital X n := rfl.symm
    _ = ∑ i : Fin (Fintype.card S),
          Matrix.vecMul (pbaFinTransport B).startRow
            ((pbaFinTransport B).wordMatrixList (prefixList X n)) i :=
      ProbabilisticBettingAutomaton.expectedCapital_eq_matrixMass
        (pbaFinTransport B) X n
    _ = RowMass (Matrix.vecMul (pbaFinStartRow B)
          (wordMatrixList (pbaFinMatrix B) (prefixList X n))) := by
      simp only [RowMass, pbaFinStartRow, pbaFinMatrix,
        ProbabilisticBettingAutomaton.wordMatrixList, wordMatrixList]
      convert rfl

/-- The expected capital of every probabilistic betting automaton
converges exponentially fast along every normal input. The exponent
depends on the automaton but not on the normal input.
Bienvenu–Cifuentes–Gimbert (2026), Theorem 8. -/
theorem pba_expectedCapital_exponential_convergence
    {q : ℕ} (hq : 0 < q)
    {S : Type*} [Fintype S]
    (B : ProbabilisticBettingAutomaton q S) :
    ∃ α : ℝ, 0 < α ∧
      ∀ X : ℕ → Fin q, IsNormal X →
        ∃ ℓ C : ℝ, 0 ≤ ℓ ∧ 0 ≤ C ∧
          Tendsto (fun n : ℕ => B.expectedCapital X n)
            atTop (nhds ℓ) ∧
          ∀ n : ℕ,
            |B.expectedCapital X n - ℓ| ≤
              C * Real.exp (-α * (n : ℝ)) := by
  obtain ⟨α, hα, hT7⟩ :=
    normalMatrix_mass_exponential_convergence hq
      (pbaFinMatrix B) (pbaFinMatrix_nonneg B)
      (pbaFinMatrix_superfair B)
  refine ⟨α, hα, ?_⟩
  intro X hX
  obtain ⟨ℓ, C, hℓ, hC, hlim, hbound⟩ :=
    hT7 X hX (pbaFinStartRow B) (pbaFinStartRow_nonneg B)
  refine ⟨ℓ, C, hℓ, hC,
    Tendsto.congr (fun n => (pba_expectedCapital_reindex B X n).symm) hlim, ?_⟩
  intro n
  rw [pba_expectedCapital_reindex B X n]
  exact hbound n

end Agafonov

#print axioms Agafonov.pbaFinCard_pos
#print axioms Agafonov.pbaFinMatrix_nonneg
#print axioms Agafonov.pbaFinMatrix_superfair
#print axioms Agafonov.pbaFinStartRow_nonneg
#print axioms Agafonov.pba_expectedCapital_reindex
#print axioms Agafonov.pba_expectedCapital_exponential_convergence
