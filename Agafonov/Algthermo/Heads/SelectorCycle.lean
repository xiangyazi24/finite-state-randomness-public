module
public import Agafonov.Algthermo.Heads.SelectionCriterion
public import Agafonov.Algthermo.Heads.SelectorCycleInput
@[expose] public section

/-!
# The one-head selector cycle criterion

The cycle criterion of *Selection-based multi-head Kamae–Weiss*
(§3.9) combines the positive-density preservation theorem for
balanced selectors with the causal rank-copy witness for every
unbalanced selector.
-/

namespace Agafonov.Algthermo

open Agafonov.Algthermo.Heads Filter MeasureTheory

/-- Cycle balance is equivalent to the preservation properties
in the exact one-head selector statement. -/
theorem SelectorCycle_holds : SelectorCycleStatement := by
  apply selectorCycle_iff_dimension_witness.mpr
  intro q S hbad
  obtain ⟨C,hC,⟨u,hu⟩,⟨z,hz,hk⟩,hb⟩ := selectorUnbalanced_class S hbad
  have hsparse : ∀ᶠ i : ℕ in atTop, 8*selectorCycleLag i ≤ i := by
    filter_upwards [selectorCycleLag_sublinear (1/8) (by norm_num)] with i hi
    have H : 8*(selectorCycleLag i : ℝ) ≤ (i : ℝ) := by linarith only [hi]
    exact_mod_cast H
  obtain ⟨x,hx⟩ := (selectorCycleTape_ae_allHeadNormal S u C hC hu z hz hk hb).exists
  exact ⟨selectorCycleTape S u x,hx,selectorRankCopy_deficient S C hC u hu ⟨z,hz,hk⟩
    selectorCycleLag selectorCycleLag_mono hsparse (fun i => x (.inl (.inl i)))
    (fun i => x (.inl (.inr i))) (fun i => x (.inr i)) hx⟩

end Agafonov.Algthermo
