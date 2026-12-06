module
public import Agafonov.Algthermo.StorageGibbs.NormalizedPrepend
public import Mathlib.MeasureTheory.Integral.CompactlySupported
public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.Topology.Algebra.Indicator
@[expose] public section

/-!
# Cesàro stationarity for Gibbs prepend laws

A weak accumulation point of the finite word-law averages is
stationary for the normalized reverse operator in
*Gibbs-generic likelihood ratios*, §2.
-/

namespace Agafonov.Algthermo.StorageGibbs

open Algthermo Filter MeasureTheory Topology
open scoped BigOperators ENNReal

noncomputable section

/-- Probability averages of consecutive lengths, with a positive denominator. -/
def prependAverage {b : ℕ} (φ h : (ℕ → Fin b) → ℝ) (p : ℝ) (n : ℕ)
    (x : ℕ → Fin b) : Measure (ℕ → Fin b) :=
  (↑(n+1) : ℝ≥0∞)⁻¹ • ∑ i ∈ Finset.range (n+1), normalizedPrependMeasure φ h p i x

/-- The normalized Cesàro average is a probability measure. -/
theorem prependAverage_probability {b : ℕ} (φ h : (ℕ → Fin b) → ℝ) (p : ℝ)
    (hpos : ∀ x, 0 < h x) (hh : gibbsTransfer φ p h = h) (n : ℕ) (x : ℕ → Fin b) :
    IsProbabilityMeasure (prependAverage φ h p n x) := by
  have hu (i : ℕ) : normalizedPrependMeasure φ h p i x Set.univ = 1 :=
    (normalizedPrependMeasure_probability φ h p hpos hh i x).measure_univ
  constructor
  simp only [prependAverage, smul_apply, smul_eq_mul,
    _root_.sum_apply, hu,
    Finset.sum_const, Finset.card_range, nsmul_one]
  exact ENNReal.inv_mul_cancel (by positivity) (by simp)

/-- A continuous test of the average is the arithmetic mean of its tests
of the individual word laws. -/
theorem integral_prependAverage {b : ℕ} (φ h : (ℕ → Fin b) → ℝ) (p : ℝ)
    (hpos : ∀ x, 0 < h x) (hh : gibbsTransfer φ p h = h) {f : (ℕ → Fin b) → ℝ}
    (hf : Continuous f) (n : ℕ) (x : ℕ → Fin b) :
    (∫ y, f y ∂prependAverage φ h p n x) =
      ((∑ i ∈ Finset.range (n+1), ∫ y, f y ∂normalizedPrependMeasure φ h p i x) /
        ((n+1 : ℕ) : ℝ)) := by
  unfold prependAverage
  rw [integral_smul_measure, integral_finsetSum_measure]
  · simp only [ENNReal.toReal_inv, ENNReal.toReal_natCast, smul_eq_mul, div_eq_inv_mul]
  · intro i _
    let := normalizedPrependMeasure_probability φ h p hpos hh i x
    exact hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

/-- Weak limits of prepend averages satisfy the stationary expectation identity. -/
theorem exists_prependStationary {b : ℕ} (φ h : (ℕ → Fin b) → ℝ) (p : ℝ)
    (hφ : Continuous φ) (hc : Continuous h)
    (hpos : ∀ x, 0 < h x) (hh : gibbsTransfer φ p h = h) (x : ℕ → Fin b) :
    ∃ ν : ProbabilityMeasure (ℕ → Fin b),
      ∀ (f : (ℕ → Fin b) → ℝ), Continuous f →
        (∫ y, normalizedPrependOperator φ h p f y ∂(ν : Measure (ℕ → Fin b))) =
          ∫ y, f y ∂(ν : Measure (ℕ → Fin b)) := by
  let A (n : ℕ) : ProbabilityMeasure (ℕ → Fin b) :=
    ⟨prependAverage φ h p n x, prependAverage_probability φ h p hpos hh n x⟩
  let U := Ultrafilter.of (atTop : Filter ℕ)
  have hU : (U : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  obtain ⟨ν,_,hν⟩ := isCompact_univ.ultrafilter_le_nhds (U.map A) (by simp)
  change Tendsto A (U : Filter ℕ) (𝓝 ν) at hν
  refine ⟨ν,fun f hf => ?_⟩
  let F := normalizedPrependOperator φ h p f
  have hF : Continuous F := normalizedPrependOperator_continuous φ h p hφ hc hpos hf
  have test (g : (ℕ → Fin b) → ℝ) (hg : Continuous g) :
      Tendsto (fun n => ∫ y, g y ∂prependAverage φ h p n x) (U : Filter ℕ)
        (𝓝 (∫ y, g y ∂(ν : Measure (ℕ → Fin b)))) :=
    ((ProbabilityMeasure.continuous_integral_continuousMap (⟨g,hg⟩ : C(ℕ → Fin b,ℝ))).tendsto ν).comp hν
  let E (i : ℕ) := ∫ y, f y ∂normalizedPrependMeasure φ h p i x
  have he (i : ℕ) : (∫ y, F y ∂normalizedPrependMeasure φ h p i x) = E (i+1) := by
    rw [integral_normalizedPrependMeasure φ h p hpos F, normalizedPrepend_successor φ h p hpos]
    exact (integral_normalizedPrependMeasure φ h p hpos f _ _).symm
  have hδ (n : ℕ) :
      (∫ y, F y ∂prependAverage φ h p n x) - (∫ y, f y ∂prependAverage φ h p n x) =
        (E (n+1) - E 0) / ((n+1 : ℕ) : ℝ) := by
    rw [integral_prependAverage φ h p hpos hh hF, integral_prependAverage φ h p hpos hh hf,
      ← sub_div]
    simp only [he]
    change ((∑ i ∈ Finset.range (n+1), E (i+1)) - ∑ i ∈ Finset.range (n+1), E i) /
      ((n+1 : ℕ) : ℝ) = _
    have hdiff : ((∑ i ∈ Finset.range (n+1), E (i+1)) - ∑ i ∈ Finset.range (n+1), E i) =
        E (n+1) - E 0 := by
      linarith only [Finset.sum_range_succ' E (n+1), Finset.sum_range_succ E (n+1)]
    rw [hdiff]
  let g := BoundedContinuousFunction.mkOfCompact (⟨f,hf⟩ : C(ℕ → Fin b,ℝ))
  have hE (i : ℕ) : |E i| ≤ ‖g‖ := by
    let := normalizedPrependMeasure_probability φ h p hpos hh i x
    have hInt := norm_integral_le_of_norm_le_const (f := f) (μ := normalizedPrependMeasure φ h p i x)
      (C := ‖g‖) (Eventually.of_forall g.norm_coe_le_norm)
    simpa only [E, Real.norm_eq_abs, measureReal_def, measure_univ, ENNReal.toReal_one, mul_one] using hInt
  have hzero : Tendsto (fun n => (E (n+1)-E 0) / ((n+1 : ℕ) : ℝ)) atTop (𝓝 0) := by
    have hupper : Tendsto (fun n : ℕ => (‖g‖-E 0) / ((n+1 : ℕ) : ℝ)) atTop (𝓝 0) :=
      (tendsto_const_div_atTop_nhds_zero_nat _).comp (tendsto_add_atTop_nat 1)
    have hlower : Tendsto (fun n : ℕ => (-‖g‖-E 0) / ((n+1 : ℕ) : ℝ)) atTop (𝓝 0) :=
      (tendsto_const_div_atTop_nhds_zero_nat _).comp (tendsto_add_atTop_nat 1)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlower hupper
      (fun n => div_le_div_of_nonneg_right (sub_le_sub_right (abs_le.mp (hE (n+1))).1 _) (by positivity))
      (fun n => div_le_div_of_nonneg_right (sub_le_sub_right (abs_le.mp (hE (n+1))).2 _) (by positivity))
  have hComp := (hzero.mono_left hU).congr (fun n => (hδ n).symm)
  exact sub_eq_zero.mp (tendsto_nhds_unique ((test F hF).sub (test f hf)) hComp)

end

end Agafonov.Algthermo.StorageGibbs
