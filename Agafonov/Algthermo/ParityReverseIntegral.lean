import Agafonov.Algthermo.ParityPhase
import Mathlib.MeasureTheory.Integral.CompactlySupported
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.MeasurableSpace.Instances

/-!
# Reverse-cylinder integral bounds for the parity source

For the parity-phase sharpness construction in Section 7 of
*Gibbs-generic likelihood ratios*, a continuous reverse conditional
probability must respect its minimum and maximum on each nonempty
cylinder. The integral estimate is independent of the construction
of the stationary measure.
-/

namespace Agafonov.Algthermo

open MeasureTheory
open scoped BigOperators

private def parityFiniteCoordinates (n : ℕ)
    (x : ℕ → Fin 2) : Fin n → Fin 2 :=
  fun i => x i

private theorem parityFiniteCoordinates_measurable (n : ℕ) :
    Measurable (parityFiniteCoordinates n) := by
  apply measurable_pi_iff.mpr
  intro i
  change Measurable (fun x : ℕ → Fin 2 => x (i : ℕ))
  exact measurable_pi_apply (i : ℕ)

/-- The literal one-sided cylinder used by cylinderProbability. -/
def parityCylinder (w : List (Fin 2)) : Set (ℕ → Fin 2) :=
  {x | prefixList x w.length = w}

/-- A cylinder of length n is one fiber of the first n coordinates. -/
private theorem parityCylinder_ofFn (n : ℕ) (w : Fin n → Fin 2) :
    parityCylinder (List.ofFn w) =
      parityFiniteCoordinates n ⁻¹' {w} := by
  ext x
  simp only [parityCylinder, List.length_ofFn, Set.mem_setOf_eq,
    Set.mem_preimage, Set.mem_singleton_iff, prefixList, List.ofFn_inj]
  rfl

/-- Every finite-word cylinder is Borel measurable. -/
theorem measurableSet_parityCylinder (w : List (Fin 2)) :
    MeasurableSet (parityCylinder w) := by
  have hm := (parityFiniteCoordinates_measurable w.length)
    (measurableSet_singleton w.get)
  rw [← parityCylinder_ofFn, List.ofFn_get] at hm
  exact hm

/-- Seeing one before the shifted cylinder is the cylinder of the
word obtained by prepending one. -/
theorem parityCylinder_cons_one (w : List (Fin 2)) :
    parityCylinder (1 :: w) =
      {x : ℕ → Fin 2 | x 0 = 1} ∩
        tapeShift 1 ⁻¹' parityCylinder w := by
  ext x
  simp only [parityCylinder, Set.mem_setOf_eq, Set.mem_inter_iff,
    Set.mem_preimage]
  have hlen : (1 :: w).length = 1 + w.length := by
    simp [Nat.add_comm]
  rw [hlen, prefix_add x 1 w.length]
  simp [prefixList, tapeShift]

/-- A continuous real observable is integrable under every probability
measure on the compact binary tape space. -/
private theorem integrable_continuous_binary_tape
    (μ : Measure (ℕ → Fin 2)) [IsProbabilityMeasure μ]
    (G : (ℕ → Fin 2) → ℝ) (hG : Continuous G) :
    Integrable G μ :=
  hG.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace G)

/-- Normalizing the integral of a bounded continuous observable over
a positive-probability cylinder preserves its pointwise bounds.

No conditional expectation or regular conditional distribution is used. -/
theorem parityCylinder_integral_ratio_bounds
    (μ : Measure (ℕ → Fin 2)) [IsProbabilityMeasure μ]
    (G : (ℕ → Fin 2) → ℝ) (hG : Continuous G)
    (w : List (Fin 2)) (lo hi : ℝ)
    (hpositive : 0 < cylinderProbability μ w)
    (hinterval : ∀ x : ℕ → Fin 2,
      prefixList x w.length = w → lo ≤ G x ∧ G x ≤ hi) :
    lo ≤ (∫ x in parityCylinder w, G x ∂μ) /
      cylinderProbability μ w ∧
    (∫ x in parityCylinder w, G x ∂μ) /
      cylinderProbability μ w ≤ hi := by
  have hmeas : MeasurableSet (parityCylinder w) :=
    measurableSet_parityCylinder w
  have hint : IntegrableOn G (parityCylinder w) μ :=
    (integrable_continuous_binary_tape μ G hG).integrableOn
  have hconst (a : ℝ) :
      (∫ _ in parityCylinder w, a ∂μ) =
        a * cylinderProbability μ w := by
    simp only [setIntegral_const, smul_eq_mul]
    change (μ (parityCylinder w)).toReal * a =
      a * (μ (parityCylinder w)).toReal
    exact mul_comm _ _
  have hlow :
      (∫ _ in parityCylinder w, lo ∂μ) ≤
        ∫ x in parityCylinder w, G x ∂μ :=
    setIntegral_mono_on (integrable_const lo).integrableOn
      hint hmeas (fun x hx => (hinterval x hx).1)
  have hupp :
      (∫ x in parityCylinder w, G x ∂μ) ≤
        ∫ _ in parityCylinder w, hi ∂μ :=
    setIntegral_mono_on hint (integrable_const hi).integrableOn
      hmeas (fun x hx => (hinterval x hx).2)
  have hbound :
      lo * cylinderProbability μ w ≤
        (∫ x in parityCylinder w, G x ∂μ) ∧
      (∫ x in parityCylinder w, G x ∂μ) ≤
        hi * cylinderProbability μ w := by
    constructor
    · rw [← hconst lo]
      exact hlow
    · rw [← hconst hi]
      exact hupp
  exact ⟨(le_div_iff₀ hpositive).2 hbound.1,
    (div_le_iff₀ hpositive).2 hbound.2⟩

/-- The reverse-cylinder identity supplies exactly the normalized
bound required to compare a continuous reverse conditional with
the probability of a prepended one. -/
theorem parityReverseCylinder_bounds
    (μ : Measure (ℕ → Fin 2)) [IsProbabilityMeasure μ]
    (G : (ℕ → Fin 2) → ℝ) (hG : Continuous G)
    (hreverse : ∀ F : Set (ℕ → Fin 2), MeasurableSet F →
      (μ ({x | x 0 = 1} ∩ tapeShift 1 ⁻¹' F)).toReal =
        ∫ y in F, G y ∂μ)
    (w : List (Fin 2)) (lo hi : ℝ)
    (hpositive : 0 < cylinderProbability μ w)
    (hinterval : ∀ x : ℕ → Fin 2,
      prefixList x w.length = w → lo ≤ G x ∧ G x ≤ hi) :
    lo ≤ cylinderProbability μ (1 :: w) /
      cylinderProbability μ w ∧
    cylinderProbability μ (1 :: w) /
      cylinderProbability μ w ≤ hi := by
  have hidentity :
      cylinderProbability μ (1 :: w) =
        ∫ y in parityCylinder w, G y ∂μ := by
    change (μ (parityCylinder (1 :: w))).toReal = _
    rw [parityCylinder_cons_one]
    exact hreverse (parityCylinder w) (measurableSet_parityCylinder w)
  rw [hidentity]
  exact parityCylinder_integral_ratio_bounds μ G hG w lo hi
    hpositive hinterval

end Agafonov.Algthermo

#print axioms Agafonov.Algthermo.measurableSet_parityCylinder
#print axioms Agafonov.Algthermo.parityCylinder_cons_one
#print axioms Agafonov.Algthermo.parityCylinder_integral_ratio_bounds
#print axioms Agafonov.Algthermo.parityReverseCylinder_bounds
