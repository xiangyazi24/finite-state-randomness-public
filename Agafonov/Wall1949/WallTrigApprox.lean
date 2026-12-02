import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Topology.Instances.AddCircle.Real
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Topology.ContinuousMap.Compact

/-!
# Trigonometric approximation of periodic functions

A continuous one-periodic complex function on `ℝ` is a uniform limit of finite
trigonometric polynomials `∑ a_h exp (2 π i h u)`. This is the density step of
the converse half of Weyl's criterion quoted in Wall's *Normal Numbers* (1949),
Section 2; it is obtained from Mathlib's density of the Fourier span in
`C(AddCircle 1, ℂ)`.
-/

open Set Topology
open scoped BigOperators

namespace Agafonov.Wall1949

noncomputable section

/-- A continuous function of period one descends continuously to the additive circle.
This is the circle-lifting step in the converse Weyl criterion of Wall (1949), Section 2. -/
private theorem wall_periodic_lift_continuous
    (g : ℝ → ℂ) (hg : Continuous g) (hper : Function.Periodic g 1) :
    Continuous (hper.lift : AddCircle (1 : ℝ) → ℂ) := by
  apply (isQuotientMap_quotient_mk'.continuous_iff).2
  convert hg using 1
  funext x
  exact hper.lift_coe x

/-- Every continuous one-periodic complex function is uniformly approximable by
a finite trigonometric polynomial. Wall (1949), Section 2, converse Weyl criterion. -/
theorem wall_periodic_trig_approx (g : ℝ → ℂ) (hg : Continuous g)
    (hper : Function.Periodic g 1) (ε : ℝ) (hε : 0 < ε) :
    ∃ (s : Finset ℤ) (a : ℤ → ℂ), ∀ u : ℝ,
      ‖g u - ∑ h ∈ s, a h *
        Complex.exp (2 * Real.pi * Complex.I * (h : ℂ) * (u : ℂ))‖ ≤ ε := by
  classical
  letI : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  let G : C(AddCircle (1 : ℝ), ℂ) :=
    ⟨hper.lift, wall_periodic_lift_continuous g hg hper⟩
  have hspan :
      (Submodule.span ℂ (Set.range (fourier (T := (1 : ℝ))))).topologicalClosure =
        ⊤ := span_fourier_closure_eq_top
  have hG :
      G ∈ (Submodule.span ℂ
        (Set.range (fourier (T := (1 : ℝ))))).topologicalClosure := by
    rw [hspan]
    exact Submodule.mem_top
  rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe] at hG
  obtain ⟨P, hP, hnear⟩ := (Metric.mem_closure_iff.mp hG) ε hε
  change P ∈ Submodule.span ℂ
    (Set.range (fourier (T := (1 : ℝ)))) at hP
  obtain ⟨c, hc⟩ :=
    (Finsupp.mem_span_range_iff_exists_finsupp).mp hP
  have hPpoint (u : ℝ) :
      P (u : AddCircle (1 : ℝ)) =
        ∑ h ∈ c.support, c h *
          Complex.exp (2 * Real.pi * Complex.I * (h : ℂ) * (u : ℂ)) := by
    rw [← hc, Finsupp.sum, ContinuousMap.sum_apply]
    refine Finset.sum_congr rfl (fun h _ => ?_)
    rw [ContinuousMap.smul_apply, smul_eq_mul, fourier_coe_apply,
      Complex.ofReal_one, div_one]
  have hGpoint (u : ℝ) : G (u : AddCircle (1 : ℝ)) = g u := by
    change hper.lift (u : AddCircle (1 : ℝ)) = g u
    exact hper.lift_coe u
  have hnorm : ‖G - P‖ < ε := by
    simpa only [dist_eq_norm] using hnear
  refine ⟨c.support, (fun h => c h), ?_⟩
  intro u
  calc
    ‖g u - ∑ h ∈ c.support, c h *
        Complex.exp (2 * Real.pi * Complex.I * (h : ℂ) * (u : ℂ))‖ =
      ‖(G - P) (u : AddCircle (1 : ℝ))‖ := by
        rw [ContinuousMap.sub_apply, hGpoint u, hPpoint u]
    _ ≤ ‖G - P‖ :=
      ContinuousMap.norm_coe_le_norm (G - P) (u : AddCircle (1 : ℝ))
    _ ≤ ε := hnorm.le

end

end Agafonov.Wall1949

#print axioms Agafonov.Wall1949.wall_periodic_trig_approx
