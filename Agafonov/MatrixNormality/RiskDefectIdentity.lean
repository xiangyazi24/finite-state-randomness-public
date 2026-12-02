import Agafonov.MatrixNormality.CaseTwoLiveDecay
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Matrix mass defects and vanishing logarithmic risk

For a nonnegative row, the defect in total mass after applying a letter
matrix is the pairing with the column vector of row-sum defects
(I - M_a) 1. Under superfairness, vanishing clipped Jensen risk
at a row of positive mass is equivalent to vanishing of every such
defect. This is the risk-to-linear-functional bridge used in the
finite Case 1/Case 2 tests of Theorem 36 of
Bienvenu, Cifuentes, and Gimbert, arXiv:2604.12457v1, pp. 33--35.
The positive-mass hypothesis is essential because the risk is
totalized to zero at the zero row.
-/

namespace Agafonov

open scoped BigOperators

/-- The column of one-step mass defects: its i-th coordinate is
one minus the sum of row i of the letter matrix. -/
def riskDefectVector {q m : ℕ}
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ) (a : Fin q) :
    Fin m → ℝ :=
  fun i => 1 - ∑ j : Fin m, M a i j

/-- The difference between the mass of a row and the mass after one
letter is its pairing with the one-step defect vector. This is the
coordinate form of y (I - M_a) 1. -/
theorem matrixDeficit_eq_mulVec_one_sub {q m : ℕ}
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (y : Fin m → ℝ) (a : Fin q) :
    RowMass y - RowMass (Matrix.vecMul y (M a)) =
      y ⬝ᵥ riskDefectVector M a := by
  simp only [RowMass, riskDefectVector, Matrix.vecMul, dotProduct, mul_sub, mul_one,
    Finset.sum_sub_distrib, Finset.mul_sum]
  rw [Finset.sum_comm]

/-- A row of positive mass has zero clipped Jensen risk exactly when
every letter preserves its mass. The forward implication is the
strict equality case of logarithmic Jensen under superfairness
(Proposition 30, Case 2); the reverse implication is immediate from
the definition of the risk. Bienvenu--Cifuentes--Gimbert,
Theorem 36, pp. 33--35. -/
theorem wordRisk_eq_zero_iff_all_wordDefects_zero {q m : ℕ}
    (hq : 0 < q)
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (hM : ∀ a i j, 0 ≤ M a i j)
    (hsf : SuperfairRows M)
    (y : Fin m → ℝ) (hy : NonnegRow y)
    (hypos : 0 < RowMass y) :
    wordRisk M y = 0 ↔
      ∀ a : Fin q, y ⬝ᵥ riskDefectVector M a = 0 := by
  constructor
  · intro hrisk a
    have hmass := caseTwo_riskZero_letter hq M hM hsf y hy hypos hrisk a
    have hdef := matrixDeficit_eq_mulVec_one_sub M y a
    rw [hmass] at hdef
    linarith
  · intro hdef
    have hmass (a : Fin q) :
        RowMass (Matrix.vecMul y (M a)) = RowMass y := by
      have h := matrixDeficit_eq_mulVec_one_sub M y a
      rw [hdef a] at h
      linarith
    have hchild (a : Fin q) :
        0 < RowMass (Matrix.vecMul y (M a)) := by
      rw [hmass a]
      exact hypos
    have hdead :
        ¬ ∃ a : Fin q, RowMass (Matrix.vecMul y (M a)) = 0 := by
      rintro ⟨a, ha⟩
      exact (hchild a).ne' ha
    have hlogs :
        (∑ a : Fin q, Real.log
          (RowMass (Matrix.vecMul y (M a)))) =
          (q : ℝ) * Real.log (RowMass y) := by
      calc
        (∑ a : Fin q, Real.log
            (RowMass (Matrix.vecMul y (M a)))) =
            ∑ _a : Fin q, Real.log (RowMass y) := by
              apply Finset.sum_congr rfl
              intro a _
              rw [hmass a]
        _ = (q : ℝ) * Real.log (RowMass y) := by
              simp [nsmul_eq_mul]
    have hqR : (q : ℝ) ≠ 0 := by
      exact_mod_cast hq.ne'
    have hgap :
        Real.log (RowMass y) -
          (q : ℝ)⁻¹ *
            ((q : ℝ) * Real.log (RowMass y)) = 0 := by
      rw [← mul_assoc, inv_mul_cancel₀ hqR, one_mul, sub_self]
    unfold wordRisk
    rw [if_neg hypos.ne', if_neg hdead, hlogs, hgap]
    simp

#print axioms Agafonov.riskDefectVector
#print axioms Agafonov.matrixDeficit_eq_mulVec_one_sub
#print axioms Agafonov.wordRisk_eq_zero_iff_all_wordDefects_zero
