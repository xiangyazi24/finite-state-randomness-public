module
public import Agafonov.Algthermo.GibbsLikelihood
public import Agafonov.NivenCounts
public import Mathlib.Analysis.SpecificLimits.Normed
@[expose] public section

/-!
# Shifts of generic tapes

A finite first entrance leaves a generic continuation in the
likelihood assembly of *Gibbs-generic likelihood ratios*, §3.
-/

namespace Agafonov.Algthermo.StorageGibbs

open Algthermo Filter MeasureTheory Topology
open scoped BigOperators

/-- Cutting a start interval splits its raw block count into the
initial starts and those counted on the shifted tape. -/
theorem blockCount_add_shift {b : ℕ} (x : ℕ → Fin b) (w : List (Fin b)) (k n : ℕ) :
    blockCount x w (k+n) = blockCount x w k + blockCount (tapeShift k x) w n := by
  simp only [blockCount_eq_sum, Finset.sum_range_add]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  simp [blockIndicator, tapeShift, Nat.add_assoc]

/-- Genericity is unchanged by deleting a fixed finite prefix. -/
theorem cylinderGeneric_shift {b : ℕ} {μ : Measure (ℕ → Fin b)} {x : ℕ → Fin b}
    (hx : CylinderGeneric μ x) (k : ℕ) : CylinderGeneric μ (tapeShift k x) := by
  intro w
  let C := cylinderProbability μ w
  have h1 : Tendsto (fun n : ℕ => (1 : ℝ) + (k : ℝ)/n) atTop (𝓝 1) := by
    simpa only [add_zero] using tendsto_const_nhds.add (tendsto_const_div_atTop_nhds_zero_nat (k : ℝ))
  have h2 : Tendsto (fun n : ℕ => (blockCount x w (n+k) : ℝ) / ((n+k : ℕ) : ℝ))
      atTop (𝓝 C) := (hx w).comp (tendsto_add_atTop_nat k)
  have H : Tendsto (fun n : ℕ => (1 + (k : ℝ)/n) *
      ((blockCount x w (n+k) : ℝ) / ((n+k : ℕ) : ℝ)) - (blockCount x w k : ℝ)/n)
      atTop (𝓝 C) := by
    simpa only [one_mul, sub_zero] using
      (h1.mul h2).sub (tendsto_const_div_atTop_nhds_zero_nat (blockCount x w k : ℝ))
  apply H.congr'
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  rw [Nat.add_comm n k, blockCount_add_shift, Nat.cast_add, Nat.cast_add]
  have hnR : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hkR : (0 : ℝ) < (k : ℝ) + n := add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) hnR
  field_simp [hnR.ne', hkR.ne']
  ring

end Agafonov.Algthermo.StorageGibbs
