module
public import Agafonov.Algthermo.StorageGibbs.CylinderMeasure
public import Agafonov.Algthermo.StorageGibbs.GibbsErgodicity
public import Agafonov.Algthermo.StorageGibbs.ReverseRatio
public import Mathlib.Dynamics.Ergodic.Extreme
@[expose] public section

/-!
# Reverse cylinder limits for a Hölder–Gibbs reference law

The reverse law in *Gibbs-generic likelihood ratios*, §2, is obtained
from the normalized prepend kernel and identified using ergodicity
and cylinder domination.
-/

namespace Agafonov.Algthermo.StorageGibbs

open Algthermo Filter MeasureTheory Topology
open scoped BigOperators

/-- A stationary prepend law is preserved by the ordinary left shift. -/
theorem stationaryPrepend_shiftPreserving {b : ℕ}
    (φ h : (ℕ → Fin b) → ℝ) (p : ℝ)
    (hpos : ∀ x, 0 < h x) (hh : gibbsTransfer φ p h = h)
    (ν : Measure (ℕ → Fin b)) [IsProbabilityMeasure ν]
    (hstat : ∀ f : (ℕ → Fin b) → ℝ, Continuous f →
      (∫ y, normalizedPrependOperator φ h p f y ∂ν) = ∫ y, f y ∂ν) :
    MeasurePreserving (tapeShift 1) ν ν := by
  have hm : Measurable (tapeShift (b := b) 1) := (continuous_tapeShift 1).measurable
  let : IsProbabilityMeasure (Measure.map (tapeShift 1) ν) :=
    inferInstance
  refine ⟨hm,?_⟩
  apply wordCylinder_measure_ext
  intro w
  let g := (wordCylinder w).indicator (fun _ => (1 : ℝ))
  have hg : Continuous g := (isClopen_wordCylinder _).continuous_indicator continuous_const
  have hker : normalizedPrependOperator φ h p (g ∘ tapeShift 1) = g := by
    funext y
    unfold normalizedPrependOperator
    have hs (a : Fin b) : tapeShift 1 (prependTape [a] y) = y := tapeShift_prependTape [a] y
    simp only [Function.comp_apply, hs, ← Finset.sum_mul]
    have hsum := normalizedPrependWeight_sum φ h p hpos hh 1 y
    have h₁ : (∑ a : Fin b, normalizedPrependWeight φ h p [a] y) = 1 := by
      let e : (Fin 1 → Fin b) ≃ Fin b := Equiv.funUnique (Fin 1) (Fin b)
      rw [← e.sum_comp]
      have he (w : Fin 1 → Fin b) : List.ofFn w = [e w] := by
        simp [e, List.ofFn_succ, List.ofFn_zero]
      simpa only [he] using hsum
    rw [h₁,one_mul]
  have h := hstat (g ∘ tapeShift 1) (hg.comp (continuous_tapeShift 1))
  rw [hker] at h
  have hmap : (∫ y, g y ∂Measure.map (tapeShift 1) ν) = ∫ y, g y ∂ν := by
    rw [integral_map hm.aemeasurable hg.aestronglyMeasurable]
    exact h.symm
  simp only [g, integral_indicator (measurableSet_wordCylinder w), setIntegral_const,
    smul_eq_mul, mul_one] at hmap
  exact hmap

/-- Every fixed word has a positive limiting reverse cylinder ratio
along every tape for the original Hölder–Gibbs measure. -/
theorem holderGibbs_reverseRatios {b : ℕ} (hb : 2 ≤ b)
    (μ : Measure (ℕ → Fin b)) (hG : HolderGibbsLaw μ) {x : ℕ → Fin b}
    (hx : CylinderGeneric μ x) (u : List (Fin b)) (z : ℕ → Fin b) :
    ∃ l : ℝ, 0 < l ∧ Tendsto (fun n : ℕ =>
      cylinderProbability μ (u++prefixList z n) / cylinderProbability μ (prefixList z n)) atTop (𝓝 l) := by
  obtain ⟨hμ,hShift,φ,p,C,θ,K,hC,hθ,hθ₁,hK,hVar,hBound⟩ := hG
  let : IsProbabilityMeasure μ := hμ
  obtain ⟨h,hEigen,hBounds,hReg⟩ := gibbsTransfer_exists_eigenfunction hx φ p C θ K hC hθ hθ₁ hK hVar hBound
  have hφ : Continuous φ := continuous_of_holderVariation φ C θ hθ hθ₁ hVar
  have hc : Continuous h := continuous_of_prependDistortion h C θ K hC hθ hθ₁
    (fun w => (hBounds w).2) hReg
  have hp (w : ℕ → Fin b) : 0 < h w :=
    (one_div_pos.mpr (zero_lt_one.trans_le hK)).trans_le (hBounds w).1
  obtain ⟨q,hstat⟩ := exists_prependStationary φ h p hφ hc hp hEigen x
  let ν : Measure (ℕ → Fin b) := q
  let : IsProbabilityMeasure ν := q.prop
  have hν : MeasurePreserving (tapeShift 1) ν ν :=
    stationaryPrepend_shiftPreserving φ h p hp hEigen ν hstat
  have hDom : ν ≪ μ :=
    absolutelyContinuous_of_cylinder_le μ ν (K^3) (by positivity)
      (stationary_prepend_cylinder_le φ h p K hK hφ hc hBounds μ ν hBound hstat)
  obtain ⟨hPositive,hQB⟩ := gibbsCylinderProduct b hb μ hμ φ p K hK hBound
  have hErg : Ergodic (tapeShift 1) μ :=
    ergodic_of_cylinder_lower_product μ hShift (K^3) (by positivity) (fun u v => (hQB u v).1)
  have he : ν = μ := hErg.eq_of_absolutelyContinuous hν hDom
  rw [show (q : Measure (ℕ → Fin b)) = μ from he] at hstat
  exact reverse_cylinderRatio_tendsto μ hPositive φ h p hφ hc hp hstat u z

end Agafonov.Algthermo.StorageGibbs
