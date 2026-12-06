module
public import Agafonov.Algthermo.StorageGibbs.PrependStationarity
public import Mathlib.MeasureTheory.Integral.Bochner.Set
@[expose] public section

/-!
# Reverse cylinder identities

Stationarity of the normalized prepend operator from *Gibbs-generic
likelihood ratios*, §2, identifies every cylinder ratio with an
average of a continuous reverse word weight.
-/

namespace Agafonov.Algthermo.StorageGibbs

open Algthermo MeasureTheory
open scoped BigOperators

noncomputable section

private theorem wordCylinder_prepend_mem {b : ℕ} (u v w : List (Fin b))
    (h : w.length = u.length) (x : ℕ → Fin b) :
    prependTape w x ∈ wordCylinder (u++v) ↔ w = u ∧ x ∈ wordCylinder v := by
  change prefixList (prependTape w x) (u++v).length = u++v ↔ w=u ∧ prefixList x v.length = v
  rw [List.length_append, ← h, prefixList_prependTape_add]
  constructor
  · intro hab
    have ht := congrArg (List.take w.length) hab
    rw [List.take_left, h, List.take_left] at ht
    exact ⟨ht,List.append_cancel_left (ht ▸ hab)⟩
  · rintro ⟨rfl,hv⟩
    rw [hv]

/-- A word's reverse weight is continuous when the potential and
positive normalizer are continuous. -/
theorem normalizedPrependWeight_continuous {b : ℕ} (φ h : (ℕ → Fin b) → ℝ) (p : ℝ)
    (hφ : Continuous φ) (hh : Continuous h) (hpos : ∀ x, 0 < h x) (u : List (Fin b)) :
    Continuous (normalizedPrependWeight φ h p u) :=
  ((continuous_prependWeight φ hφ p u).mul (hh.comp (continuous_prependTape u))).div
    hh (fun x => (hpos x).ne')

/-- The word transition sends the indicator of [uv] to the reverse
weight for u restricted to the tail cylinder [v]. -/
theorem prependOperator_cylinder {b : ℕ} (φ h : (ℕ → Fin b) → ℝ) (p : ℝ)
    (hpos : ∀ x, 0 < h x) (u v : List (Fin b)) (x : ℕ → Fin b) :
    ((normalizedPrependOperator φ h p)^[u.length]
      ((wordCylinder (u++v)).indicator (fun _ => (1 : ℝ)))) x =
      (wordCylinder v).indicator (normalizedPrependWeight φ h p u) x := by
  classical
  rw [normalizedPrependOperator_iterate φ h p hpos]
  by_cases hx : x ∈ wordCylinder v
  · rw [Set.indicator_of_mem hx]
    rw [Finset.sum_eq_single u.get]
    · rw [List.ofFn_get]
      simp only [Set.indicator_of_mem ((wordCylinder_prepend_mem u v u rfl x).mpr ⟨rfl,hx⟩), mul_one]
    · intro w _ hw
      have hnot : prependTape (List.ofFn w) x ∉ wordCylinder (u++v) := by
        intro he
        have hw' := ((wordCylinder_prepend_mem u v (List.ofFn w) (by simp) x).mp he).1
        exact hw (List.ofFn_injective (hw'.trans (List.ofFn_get u).symm))
      simp [Set.indicator_of_notMem hnot]
    · simp
  · rw [Set.indicator_of_notMem hx]
    apply Finset.sum_eq_zero
    intro w _
    have hw : prependTape (List.ofFn w) x ∉ wordCylinder (u++v) :=
      fun hc => hx ((wordCylinder_prepend_mem u v (List.ofFn w) (by simp) x).mp hc).2
    simp [Set.indicator_of_notMem hw]

/-- Stationarity gives the reverse cylinder integral at every prepend length. -/
theorem stationary_prepend_cylinderProbability {b : ℕ} (φ h : (ℕ → Fin b) → ℝ) (p : ℝ)
    (hφ : Continuous φ) (hh : Continuous h) (hpos : ∀ x, 0 < h x)
    (ν : Measure (ℕ → Fin b))
    (hstat : ∀ f : (ℕ → Fin b) → ℝ, Continuous f →
      (∫ y, normalizedPrependOperator φ h p f y ∂ν) = ∫ y, f y ∂ν)
    (u v : List (Fin b)) :
    cylinderProbability ν (u++v) = ∫ y in wordCylinder v, normalizedPrependWeight φ h p u y ∂ν := by
  have hstat' (n : ℕ) (f : (ℕ → Fin b) → ℝ) (hf : Continuous f) :
      (∫ y, ((normalizedPrependOperator φ h p)^[n] f) y ∂ν) = ∫ y, f y ∂ν := by
    induction n generalizing f with
    | zero => rfl
    | succ n ih =>
        rw [Function.iterate_succ_apply,
          ih _ (normalizedPrependOperator_continuous φ h p hφ hh hpos hf)]
        exact hstat f hf
  let f := (wordCylinder (u++v)).indicator (fun _ => (1 : ℝ))
  have hf : Continuous f := (isClopen_wordCylinder _).continuous_indicator continuous_const
  have he := hstat' u.length f hf
  change (∫ y, ((normalizedPrependOperator φ h p)^[u.length] f) y ∂ν) = (∫ y, f y ∂ν) at he
  simp only [f, prependOperator_cylinder φ h p hpos] at he
  rw [integral_indicator (measurableSet_wordCylinder v),
    integral_indicator (measurableSet_wordCylinder (u++v)), setIntegral_const,
    smul_eq_mul, mul_one] at he
  exact he.symm

/-- A stationary prepend law with a bounded positive normalizer
is comparable to the reference Gibbs cylinder probabilities. -/
theorem stationary_prepend_cylinder_le {b : ℕ} (φ h : (ℕ → Fin b) → ℝ) (p K : ℝ)
    (hK : 1 ≤ K) (hφ : Continuous φ) (hh : Continuous h)
    (hbound : ∀ y, 1/K ≤ h y ∧ h y ≤ K)
    (μ ν : Measure (ℕ → Fin b)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hG : GibbsCylinderBound μ φ p K)
    (hstat : ∀ f : (ℕ → Fin b) → ℝ, Continuous f →
      (∫ y, normalizedPrependOperator φ h p f y ∂ν) = ∫ y, f y ∂ν)
    (u : List (Fin b)) : cylinderProbability ν u ≤ K^3 * cylinderProbability μ u := by
  have hKpos : 0 < K := zero_lt_one.trans_le hK
  have hpos (y : ℕ → Fin b) : 0 < h y := (one_div_pos.mpr hKpos).trans_le (hbound y).1
  cases u with
  | nil =>
      simpa [cylinderProbability] using (one_le_pow₀ hK : 1 ≤ K^3)
  | cons a w =>
      let u := a::w
      have hu : 0 < u.length := by simp [u]
      have he := stationary_prepend_cylinderProbability φ h p hφ hh hpos ν hstat u []
      rw [List.append_nil, show wordCylinder ([] : List (Fin b)) = Set.univ by ext y; simp [wordCylinder],
        Measure.restrict_univ] at he
      change cylinderProbability ν u ≤ _
      rw [he]
      have hp (y : ℕ → Fin b) : normalizedPrependWeight φ h p u y ≤
          K^3 * cylinderProbability μ u := by
        have h1 := (hG (prependTape u y) u.length hu).1
        rw [prefixList_prependTape] at h1
        have hweight : prependWeight φ p u y ≤ K * cylinderProbability μ u := by
          simpa only [prependWeight, mul_comm K] using (div_le_iff₀ hKpos).mp h1
        apply (div_le_iff₀ (hpos y)).mpr
        calc
          _ ≤ (K * cylinderProbability μ u) * K :=
            mul_le_mul hweight (hbound _).2 (hpos _).le
              (mul_nonneg hKpos.le ENNReal.toReal_nonneg)
          _ = (K^3 * cylinderProbability μ u) * (1/K) := by field_simp [hKpos.ne']
          _ ≤ _ := mul_le_mul_of_nonneg_left (hbound _).1
            (mul_nonneg (pow_nonneg hKpos.le _) ENNReal.toReal_nonneg)
      have hInt : Integrable (normalizedPrependWeight φ h p u) ν :=
        (normalizedPrependWeight_continuous φ h p hφ hh hpos u).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      simpa only [integral_const, measureReal_def, measure_univ, ENNReal.toReal_one,
        smul_eq_mul, one_mul] using
        integral_mono hInt (integrable_const _) hp

end

end Agafonov.Algthermo.StorageGibbs
