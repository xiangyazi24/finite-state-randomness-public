module
public import Agafonov.Algthermo.Heads.ConstantGapWitness
public import Agafonov.Algthermo.Heads.SelectionCriterion
public import Agafonov.Algthermo.SelectorMotionCases
public import Agafonov.Algthermo.SemanticSelection
@[expose] public section

/-!
# Movement cases in the prefix-preserving selection witness

In *Selection-based multi-head Kamae–Weiss* (§3.14.2–3), the
stationary and constant-gap cases follow from the one-head
cycle criterion. The remaining witness obligation is confined
to runs with both clocks diverging.
-/

namespace Agafonov.Algthermo.Heads

open Algthermo Filter Multihead

/-- Given the one-head cycle criterion and the witness in the
diverging case, the frozen selection witness follows with the
same classwise motion constants. -/
theorem selectionWitness_of_diverging (hcycle : SelectorCycleStatement)
    (hdiv : ∀ (q : ℕ) (R : SelectionRule 2 1 (Fin q)), ∃ ε : Finset (Fin q × Fin 2) → ℝ,
      ∀ x, DimensionNormal 2 x → PositiveDensity (adaptiveFlag R x) →
        ¬ BoundedDiscrepancy (adaptiveFlag R x) →
        (∀ K : ℕ, ∃ N, ∀ n ≥ N, K ≤ (R.run x n).2 0) →
        (∀ K : ℕ, ∃ N, ∀ n ≥ N, K ≤ n-(R.run x n).2 0) →
        ∀ k : ℕ, ∃ y, prefixList y k = prefixList x k ∧ AllHeadNormal y ∧
          PositiveDensity (adaptiveFlag R y) ∧
          adim 2 {output y (adaptiveFlag R y)} < 1 ∧ SameSelectorMotion R ε x y) :
    SelectionWitnessStatement := by
  apply selectionWitness_iff_dimension_drop.mpr
  intro q R
  obtain ⟨ε,hε⟩ := hdiv q R
  refine ⟨ε,?_⟩
  intro x hx hp hbad n
  rcases selectorMotion_cases R x hx with ⟨N,j,hj⟩ | ⟨N,d,hd⟩ | ⟨hp',hg',_⟩
  · obtain ⟨y,hy,hyn,hyp,hyout,hm⟩ :=
      stationarySelectionWitness_of_cycle hcycle R x hx hp hbad N j n hj
    exact ⟨y,hy,hyn,hyp,hyout,Or.inl ⟨j,hm⟩⟩
  · obtain ⟨y,hy,hyn,hyp,hyout,hm⟩ :=
      constantGapSelectionWitness_of_cycle hcycle R x hx hp hbad N d n hd
    exact ⟨y,hy,hyn,hyp,hyout,Or.inr (Or.inl ⟨d,hm⟩)⟩
  · exact hε x hx hp hbad hp' hg' n

end Agafonov.Algthermo.Heads
