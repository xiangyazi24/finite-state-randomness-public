module
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin
@[expose] public section

/-!
# Operator bounds by finite observation coordinates

The word stability estimate in *Gibbs-generic likelihood ratios*,
§4, may use the dual action on observable columns. A basis bounds
the operator norm by the sum of the magnitudes of its tested entries.
-/

namespace Agafonov.Algthermo.StorageGibbs

open scoped BigOperators

noncomputable section

/-- The sum of the coordinate norms of a basis controls the
corresponding linear combinations of its images. -/
theorem operator_norm_le_basis {E F I : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype I]
    (B : Module.Basis I ℝ E) (T : E →L[ℝ] F) :
    ‖T‖ ≤ ∑ i, ‖(B.coord i).toContinuousLinearMap‖ * ‖T (B i)‖ := by
  apply ContinuousLinearMap.opNorm_le_bound
  · exact Finset.sum_nonneg fun i _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)
  · intro x
    have hx : T x = ∑ i, (B.coord i x) • T (B i) := by
      simp_rw [← map_smul]
      rw [← map_sum]
      exact congrArg T (B.sum_repr x).symm
    rw [hx]
    calc
      _ ≤ ∑ i, ‖(B.coord i x) • T (B i)‖ := norm_sum_le _ _
      _ ≤ ∑ i, (‖(B.coord i).toContinuousLinearMap‖ * ‖T (B i)‖) * ‖x‖ := by
        apply Finset.sum_le_sum
        intro i _
        rw [norm_smul, mul_right_comm]
        exact mul_le_mul_of_nonneg_right
          ((B.coord i).toContinuousLinearMap.le_opNorm x) (norm_nonneg _)
      _ = _ := (Finset.sum_mul ..).symm

/-- On a finite coordinate space, the maximum norm is bounded by
the sum of the entry magnitudes. -/
theorem pi_norm_le_sum_abs {I : Type*} [Fintype I] (u : I → ℝ) :
    ‖u‖ ≤ ∑ i, |u i| := by
  classical
  apply (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _)).mpr
  intro i
  rw [Real.norm_eq_abs]
  exact Finset.single_le_sum (fun j _ => abs_nonneg (u j)) (Finset.mem_univ i)

/-- A restricted column operator is bounded by a fixed linear combination
of the absolute entries of the images of the basis columns. -/
theorem submodule_operator_norm_le_entries {d : ℕ} {I : Type*} [Fintype I]
    (F : Submodule ℝ (Fin d → ℝ)) (B : Module.Basis I ℝ F) (T : F →L[ℝ] F) :
    ‖T‖ ≤ ∑ j, ‖(B.coord j).toContinuousLinearMap‖ * (∑ i : Fin d, |(T (B j)).val i|) := by
  apply (operator_norm_le_basis B T).trans
  exact Finset.sum_le_sum fun j _ =>
    mul_le_mul_of_nonneg_left (pi_norm_le_sum_abs (T (B j)).val) (norm_nonneg _)

end

end Agafonov.Algthermo.StorageGibbs
