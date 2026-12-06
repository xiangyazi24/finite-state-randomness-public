module
public import Agafonov.Algthermo.Heads.FairCountAtoms
public import Mathlib.MeasureTheory.Measure.Prod
@[expose] public section

/-!
# Atom bounds across revealed choices

The pairing-walk occupation estimate (§5.1 of the adaptive three-head
separation) and the selector rank estimate (Selection-based multi-head
Kamae–Weiss, §3.9.3) condition on which signs remain independent fair.
Their common atom bound pays the probability of too few remaining signs.
-/

namespace Agafonov.Algthermo.Heads

open MeasureTheory
open scoped ENNReal Classical

/-- When the first component decides the number and addresses of
independent fair choices, a point event pays the mass of, and only
uses the atom bound outside, the low-count part of the first component. -/
theorem mixedFairCount_atom_le {Ω I : Type*} [MeasurableSpace Ω] [DecidableEq I]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (n : Ω → ℕ)
    (addr : (ω : Ω) → Fin (n ω) → I) (ha : ∀ ω, Function.Injective (addr ω))
    (base : Ω → ℤ) (δ y : ℤ) (hδ : δ ≠ 0) (N : ℕ)
    (hn : MeasurableSet {ω | n ω < N})
    (hE : MeasurableSet {x : Ω × (I → Fin 2) |
      base x.1 + δ * (finiteOneCount (fun i => x.2 (addr x.1 i)) : ℤ) = y}) :
    μ.prod (fairRootLaw I) {x : Ω × (I → Fin 2) |
      base x.1 + δ * (finiteOneCount (fun i => x.2 (addr x.1 i)) : ℤ) = y} ≤
      ENNReal.ofReal (Real.sqrt (2/(N+1 : ℝ))) + μ {ω | n ω < N} := by
  let ν := fairRootLaw I
  let B := {ω | n ω < N}
  let P := ENNReal.ofReal (Real.sqrt (2/(N+1 : ℝ)))
  let E := {x : Ω × (I → Fin 2) |
    base x.1 + δ * (finiteOneCount (fun i => x.2 (addr x.1 i)) : ℤ) = y}
  change μ.prod ν E ≤ P + μ B
  rw [Measure.prod_apply hE]
  have hsec (ω : Ω) : ν (Prod.mk ω ⁻¹' E) ≤
      P + B.indicator (fun _ => (1 : ℝ≥0∞)) ω := by
    by_cases h : n ω < N
    · have H : ν (Prod.mk ω ⁻¹' E) ≤ 1 := by
        exact (measure_mono (Set.subset_univ _)).trans_eq measure_univ
      exact H.trans (by simp [B,h])
    · have H := fairRoot_linear_count_atom_le (addr ω) (ha ω) (base ω) δ y hδ
      change ν (Prod.mk ω ⁻¹' E) ≤ ENNReal.ofReal (Real.sqrt (2/(n ω+1 : ℝ))) at H
      have hnR : (N+1 : ℝ) ≤ (n ω+1 : ℝ) := by exact_mod_cast Nat.succ_le_succ (Nat.le_of_not_gt h)
      have hdiv : (2 : ℝ)/(n ω+1 : ℝ) ≤ 2/(N+1 : ℝ) :=
        div_le_div_of_nonneg_left (by norm_num) (by positivity) hnR
      simpa only [B,Set.indicator_of_notMem (show ω ∉ B from h),add_zero] using
        H.trans (ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt hdiv))
  calc
    _ ≤ ∫⁻ ω, P + B.indicator (fun _ => (1 : ℝ≥0∞)) ω ∂μ := lintegral_mono hsec
    _ = _ := by
      rw [lintegral_add_left measurable_const,lintegral_const,measure_univ,mul_one,
        lintegral_indicator_const hn,one_mul]

end Agafonov.Algthermo.Heads
