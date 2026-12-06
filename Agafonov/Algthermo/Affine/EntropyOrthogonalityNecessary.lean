module
public import Agafonov.Algthermo.Affine.AffineResidual
public import Agafonov.Algthermo.Affine.IndicatorVariance
public import Agafonov.Algthermo.Affine.BiasedAffineSource
@[expose] public section

/-!
# Orthogonality forces zero affine-past entropy

A positive-variance indicator produces an affine null kernel whose
correlation survives binary letter sampling. The identity-form test
then contradicts affine orthogonality (note 35, Theorem D).
-/

namespace Agafonov.Algthermo.Affine
open Agafonov.Algthermo Filter Topology
noncomputable section

/-- Every affine-orthogonal finite mask has zero affine-past entropy. -/
theorem pastEntropy_eq_zero_of_affineOrthogonal {k : ℕ} (z : ℕ → Fin k)
    (hAO : AffineOrthogonal z) : pastEntropy z = 0 := by
  classical
  apply le_antisymm _ (pastEntropy_nonnegative z)
  apply le_of_not_gt
  intro hpos
  obtain ⟨a, κ, hκ, hv⟩ := exists_indicatorVariance_floor z hpos
  obtain ⟨w, hw, hunit, hcorr⟩ :=
    exists_affineResidual z (fun x => x = a) κ hκ hv
  let d : Fin 2 := 0
  let mask (t : ℕ) : Bool := decide (z t = a)
  obtain ⟨x, hx, hz⟩ := exists_jointAll_centered_letter_bias (by decide : 2 ≤ 2)
    d hw hunit mask
  let U : (Fin 1 → Fin 2) → ℝ := centeredSourceWord (fun _ => d)
  let V (u : Fin 1 → Fin k) : ℝ := if u 0 = a then 1 else 0
  let idForm : Fin 1 → AffineForm := fun _ => offsetAffineForm 0
  have hf : Function.Injective idForm := fun _ _ _ => Subsingleton.elim _ _
  have H := hAO 2 (by decide) x hx 1 1 idForm idForm hf U V (centeredSourceWord_sum _)
  let measured (t : ℕ) := ((if x t = d then (2 : ℝ) else 0) - 1) *
    (if z t = a then 1 else 0)
  let kernel (t : ℕ) := w t * @ite ℝ (z t = a) (Classical.propDecidable _) 1 0
  let error (t : ℕ) := if mask t then (if x t = d then 1 else 0) - (1 + w t) / 2 else 0
  have hword (t : ℕ) : ((fun _ : Fin 1 => x t) = fun _ : Fin 1 => d) ↔ x t = d :=
    ⟨fun h => congrFun h 0, fun eq => funext fun _ => eq⟩
  have hmeas : Tendsto (scalarCesaro measured) atTop (𝓝 0) := by
    refine H.congr (fun N => ?_)
    unfold scalarCesaro
    apply congrArg (fun y : ℝ => y / (N : ℝ))
    apply Finset.sum_congr rfl
    intro t _
    simp [idForm, offsetAffineForm_cell, U, V, centeredSourceWord, hword, measured]
  have hpoint (t : ℕ) : measured t - 2 * error t = kernel t := by
    by_cases ht : z t = a <;> by_cases hx : x t = d <;>
      simp [measured, error, kernel, mask, ht, hx] <;> ring
  have hlim : Tendsto (scalarCesaro kernel) atTop (𝓝 0) := by
    have ht := hmeas.sub (hz.const_mul 2)
    rw [mul_zero, sub_zero] at ht
    refine ht.congr fun N => ?_
    change scalarCesaro measured N - 2 * scalarCesaro error N = scalarCesaro kernel N
    unfold scalarCesaro
    rw [← mul_div_assoc, Finset.mul_sum, ← sub_div, ← Finset.sum_sub_distrib]
    simp only [hpoint]
  change κ / 2 ≤ limsup (scalarCesaro kernel) atTop at hcorr
  rw [hlim.limsup_eq] at hcorr
  exact (not_le_of_gt (by positivity : 0 < κ / 2)) hcorr

end

end Agafonov.Algthermo.Affine
