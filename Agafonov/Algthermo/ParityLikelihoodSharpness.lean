module
public import Agafonov.Algthermo.ParityLikelihoodOscillation
@[expose] public section

/-!
# Sharpness of parity likelihood convergence

The stationary parity law is mixing and fully supported, but lacks a
continuous reverse conditional and a Hölder--Gibbs bound. A single
generic tape realizes both extreme likelihood limits.
-/

namespace Agafonov.Algthermo

open MeasureTheory Filter Topology
open scoped BigOperators ENNReal

noncomputable section

theorem parityLikelihood_cylinder_pos
    (p q : ℝ) (hp : p ∈ Set.Ioo 0 1) (hq : q ∈ Set.Ioo 0 1)
    (μ : Measure ParityLikelihoodTape)
    (hmass : ParityLikelihoodCylinderLaw p q μ) (w : ParityLikelihoodWord) :
    0 < cylinderProbability μ w := by
  rw [hmass w]
  exact ((parity_cylinder_weights p q hp hq).2 w).1

-- parityReverseCylinder_bounds supplies the normalized integral
-- estimate. Rewrite by the cylinder law and apply
-- reverse_cylinder_average_impossible with the stationary balance.
theorem parityLikelihood_no_continuous_reverse
    (p q : ℝ) (hp : p ∈ Set.Ioo 0 1) (hq : q ∈ Set.Ioo 0 1)
    (hne : p ≠ q) (μ : Measure ParityLikelihoodTape)
    [IsProbabilityMeasure μ] (hmass : ParityLikelihoodCylinderLaw p q μ) :
    ¬ ContinuousReverseOne μ := by
  rintro ⟨G,hG,hreverse⟩
  have hsum : 0 < p+q := add_pos hp.1 hq.1
  have ha : 0 < q/(p+q) := div_pos hq.1 hsum
  have hb : 0 < p/(p+q) := div_pos hp.1 hsum
  have hbal : q/(p+q)*p = p/(p+q)*q := by
    field_simp [hsum.ne']
  apply reverse_cylinder_average_impossible p q (q/(p+q)) (p/(p+q))
    ha hb hp hq hne hbal G hG
  intro w lo hi hinterval
  have H := parityReverseCylinder_bounds μ G hG hreverse w lo hi
    (parityLikelihood_cylinder_pos p q hp hq μ hmass w)
    (fun x hx => hinterval x hx)
  rw [hmass (1::w),hmass w] at H
  exact H

-- Choose the two phase laws and form their stationary mixture.
-- Obtain probability, stationarity, mixing and full support;
-- apply the reverse obstruction and parity_not_holderGibbs.
-- Transfer stationary almost-sure genericity to the phase-zero
-- law to obtain the template, then splice it for both odds limits.
-- Apply parity_word_ratio_limits with A=q/(p+q), B=p/(p+q)
-- and words n=prefixList x n, rewriting by the cylinder law.
theorem parityLikelihoodSharpness_holds : ParityLikelihoodSharpnessStatement := by
  intro p q hp hq hne
  dsimp only
  obtain ⟨νA,hprobA,hA⟩ := parityLikelihood_phase_law_exists p q hp hq 0
  obtain ⟨νB,hprobB,hB⟩ := parityLikelihood_phase_law_exists p q hp hq 1
  let : IsProbabilityMeasure νA := hprobA
  let : IsProbabilityMeasure νB := hprobB
  let μ := parityLikelihoodMixture p q νA νB
  let : IsProbabilityMeasure μ :=
    parityLikelihood_mixture_probability p q hp hq νA νB
  have hmass : ParityLikelihoodCylinderLaw p q μ :=
    parityLikelihood_mixture_cylinders p q hp hq νA νB hA hB
  have hmass' (w : ParityLikelihoodWord) :
      cylinderProbability μ w =
        emissionMass (parityEmissions p q)
          (fun i => if i = 0 then q/(p+q) else p/(p+q)) w :=
    hmass w
  have hshift := parityLikelihood_stationary_measure p q hp hq μ hmass
  have hmix : ShiftMixing μ :=
    parityLikelihood_mixing_of_cylinders μ hshift
      (parityLikelihood_cylinder_mixing p q hp hq μ hmass)
  have hgeneric : ∀ᵐ x ∂μ, CylinderGeneric μ x :=
    parityLikelihood_generic_ae p q hp hq μ hmass hshift
  obtain ⟨y,hy,hodds⟩ :=
    parityLikelihood_template_exists p q hp hq hne νA νB hA hgeneric
  obtain ⟨x,u,v,hx,hu,hv,hlarge,hsmall⟩ :=
    parityLikelihood_oscillating_generic p q hp hq μ y hy hodds
  refine ⟨μ,inferInstance,hmass',hshift,hmix,
    parityLikelihood_cylinder_pos p q hp hq μ hmass,
    parityLikelihood_no_continuous_reverse p q hp hq hne μ hmass,
    parity_not_holderGibbs p q hp hq hne μ hmass',x,hx,?_⟩
  have hsum : 0 < p+q := add_pos hp.1 hq.1
  have ha : 0 < q/(p+q) := div_pos hq.1 hsum
  have hb : 0 < p/(p+q) := div_pos hp.1 hsum
  have H := parity_word_ratio_limits p q (q/(p+q)) (p/(p+q))
    hp hq ha hb (fun n => prefixList x n) u v hu hv hlarge hsmall
  simpa only [hmass'] using H

end

end Agafonov.Algthermo
