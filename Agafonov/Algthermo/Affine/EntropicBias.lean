module
public import Agafonov.Algthermo.Affine.AffineResidual
public import Agafonov.Algthermo.Affine.BiasConsequences
@[expose] public section

/-!
# Quantitative entropic bias for affine selection

A positive affine-past entropy supplies a correlated null kernel,
which biases one output letter while preserving joint affine
normality of the source (note 35, Theorem II).
-/

namespace Agafonov.Algthermo

open Agafonov.Algthermo.Affine

/-- A positive-entropy selector mask forces quantitative output bias
for some jointly affine-normal source on every alphabet. -/
theorem EntropicBias_holds : EntropicBiasStatement := by
  classical
  apply entropicBias_of_variance_residual
  intro z κ hκ h
  let v : ℕ → ℝ := fun t => @ite ℝ (z t = true) (Classical.propDecidable _) 1 0
  have hval : binaryMaskValue z = v := by
    funext t
    cases ht : z t <;> simp [binaryMaskValue, v, ht]
  have hvar : PastVarianceLowerBound z (fun b => b = true) κ := by
    intro C
    have hc := h C
    change κ ≤ Filter.limsup (fun N => empiricalFiberSquaredError (Finset.Icc 1 N)
      (binaryMaskValue z) (C.observe z N) / (N : ℝ)) Filter.atTop at hc
    rw [hval] at hc
    exact hc
  obtain ⟨w, hw, hunit, hcorr⟩ := exists_affineResidual z (fun b => b = true) κ hκ hvar
  refine ⟨w, hw, hunit, ?_⟩
  rw [hval]
  exact hcorr

end Agafonov.Algthermo
