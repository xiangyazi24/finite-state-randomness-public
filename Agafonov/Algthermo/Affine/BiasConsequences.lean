module
public import Agafonov.Algthermo.BinaryContextVariance
public import Agafonov.Algthermo.SelectedLetterBias
public import Agafonov.Algthermo.Affine.BiasedAffineSource
public import Mathlib.Tactic.Ring
@[expose] public section

/-!
# From an affine residual to a selected-letter bias

Given the variance-correlated residual of note 35, Proposition W, the
biased independent source and the binary entropy-variance bound give the
quantitative bias in Theorem II.
-/

namespace Agafonov.Algthermo.Affine

open Agafonov.Algthermo Filter Topology
open scoped BigOperators

/-- The masked centered-letter convergence yields the physical discrepancy
estimate with the scaling used for selected ranks. -/
private theorem exists_jointAll_selectedLetter_discrepancy {e : ℕ → ℕ} {b : ℕ}
    (hb : 2 ≤ b) (d : Fin b) {w : ℕ → ℝ} (hw : NullKernel none w)
    (hunit : ∀ t, |w t| ≤ 1) :
    ∃ x : ℕ → Fin b, JointAll x ∧
      Tendsto (fun N : ℕ =>
        (selectedPhysicalLetterDiscrepancy e x d N -
          ∑ t ∈ Finset.range N, w t * binaryMaskValue (Kamae1973.rangeIndicator e) t) /
          (N : ℝ)) atTop (𝓝 0) := by
  classical
  let z := Kamae1973.rangeIndicator e
  obtain ⟨x, hx, hcenter⟩ := exists_jointAll_centered_letter_bias hb d hw hunit z
  refine ⟨x, hx, ?_⟩
  have hb' : (b : ℝ) ≠ 0 := by exact_mod_cast (show b ≠ 0 by omega)
  let U (t : ℕ) : ℝ := if z t then (if x t = d then 1 else 0) - (1 + w t) / (b : ℝ)
    else 0
  have hU (t : ℕ) : (b : ℝ) * U t =
      (((if x t = d then (b : ℝ) else 0) - 1) * (if z t = true then 1 else 0)) -
        w t * binaryMaskValue z t := by
    have hc : (b : ℝ) * ((1 + w t) / (b : ℝ)) = 1 + w t := by
      rw [mul_comm, div_mul_cancel₀ _ hb']
    by_cases hz : z t = true
    · have hhit : (b : ℝ) * (if x t = d then (1 : ℝ) else 0) =
          if x t = d then (b : ℝ) else 0 := by
        by_cases h : x t = d <;> simp [h]
      simp only [U, hz, ite_true, mul_sub, hc, hhit, binaryMaskValue, mul_one]
      ring
    · simp [U, binaryMaskValue, hz]
  have hsame : (fun N => (b : ℝ) * scalarCesaro U N) =
      fun N : ℕ =>
        (selectedPhysicalLetterDiscrepancy e x d N -
          ∑ t ∈ Finset.range N, w t * binaryMaskValue z t) / (N : ℝ) := by
    funext N
    rw [scalarCesaro, ← mul_div_assoc, Finset.mul_sum, selectedPhysicalLetterDiscrepancy,
      ← Finset.sum_sub_distrib]
    congr 1
    exact Finset.sum_congr rfl (fun t _ => hU t)
  have hscaled := (show Tendsto (scalarCesaro U) atTop (𝓝 0) from hcenter).const_mul (b : ℝ)
  rw [mul_zero, hsame] at hscaled
  exact hscaled

/-- Unit-bounded weights times a Boolean mask have Cesàro means bounded below
by minus one, including at the zero cutoff. -/
private theorem masked_weight_mean_ge_neg_one (z : ℕ → Bool) {w : ℕ → ℝ}
    (hunit : ∀ t, |w t| ≤ 1) (N : ℕ) :
    -1 ≤ scalarCesaro (fun t => w t * binaryMaskValue z t) N := by
  by_cases hN : N = 0
  · subst N
    simp [scalarCesaro]
  · unfold scalarCesaro
    apply (le_div_iff₀ (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN))).2
    calc
      (-1 : ℝ) * (N : ℝ) = ∑ _t ∈ Finset.range N, (-1 : ℝ) := by
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ t ∈ Finset.range N, w t * binaryMaskValue z t := by
        apply Finset.sum_le_sum
        intro t _
        by_cases hz : z t = true
        · simpa only [binaryMaskValue, hz, ite_true, mul_one] using (abs_le.mp (hunit t)).1
        · simp [binaryMaskValue, hz]

/-- The variance-correlated null kernel produces the quantitative selected
letter bias in the affine Kamae–Weiss theorem. -/
theorem entropicBias_of_variance_residual
    (hW : ∀ (z : ℕ → Bool) (κ : ℝ), 0 < κ →
      (∀ C, κ ≤ limsup (binaryPastVariance z C) atTop) →
      ∃ w : ℕ → ℝ, NullKernel none w ∧ (∀ t, |w t| ≤ 1) ∧
        κ / 2 ≤ limsup (scalarCesaro fun t => w t * binaryMaskValue z t) atTop) :
    EntropicBiasStatement := by
  intro e he
  let z := Kamae1973.rangeIndicator e
  let η := pastEntropy z
  have H : 0 < η → ∀ b, 2 ≤ b → ∃ x : ℕ → Fin b, JointAll x ∧ ∃ a,
      1 / (b : ℝ) + η ^ 2 / (16 * b) ≤ limsup (frequency (fun t => x (e t) = a)) atTop := by
    intro hη b hb
    let κ := η ^ 2 / 4
    have hκ : 0 < κ := div_pos (pow_pos hη 2) (by norm_num)
    obtain ⟨w, hw, hunit, hcorr⟩ := hW z κ hκ (pastEntropy_sq_le_binaryPastVariance z)
    let d : Fin b := ⟨0, by omega⟩
    obtain ⟨x, hx, happrox⟩ :=
      exists_jointAll_selectedLetter_discrepancy (e := e) hb d hw hunit
    let g (t : ℕ) := w t * binaryMaskValue z t
    have hlo : (atTop : Filter ℕ).IsBoundedUnder (· ≥ ·) (scalarCesaro g) :=
      Filter.isBoundedUnder_of ⟨-1, masked_weight_mean_ge_neg_one z hunit⟩
    have hgap : η ^ 2 / 12 < κ / 2 := by
      calc
        η ^ 2 / 12 = η ^ 2 * (1 / 12 : ℝ) := by ring
        _ < η ^ 2 * (1 / 8 : ℝ) := mul_lt_mul_of_pos_left (by norm_num) (pow_pos hη 2)
        _ = κ / 2 := by dsimp only [κ]; ring
    have hmean : ∃ᶠ N in atTop, η ^ 2 / 12 ≤ scalarCesaro g N :=
      (frequently_lt_of_lt_limsup hlo.isCobounded_flip (hgap.trans_le hcorr)).mono
        (fun _ h => h.le)
    exact ⟨x, hx, d, selectedLetter_entropy_bias_of_sampling he hb x d g η hη hmean happrox⟩
  exact H

end Agafonov.Algthermo.Affine
