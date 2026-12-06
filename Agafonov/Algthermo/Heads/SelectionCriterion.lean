module
public import Agafonov.Algthermo.AdaptiveGambling
public import Agafonov.Algthermo.SelectorCyclePreservation
public import Agafonov.Algthermo.SemanticSelection
@[expose] public section

/-!
# Dimension-drop criteria for selection witnesses

The one-head cycle and two-head witness statements of *Selection-based
multi-head Kamae–Weiss* (§§2.5, 3.9, 3.14) can be recovered from their
source constructions using the checked preservation implications.
For a proper all-head-normal witness, strict output dimension loss
implies both output nonrandomness and failure of bounded discrepancy.
-/

namespace Agafonov.Algthermo.Heads

open Algthermo Multihead

/-- The cycle criterion is equivalent to the existence of an
all-head-normal input losing two-head dimension for every unbalanced
selector. -/
theorem selectorCycle_iff_dimension_witness : SelectorCycleStatement ↔
    ∀ (q : ℕ) (S : Selector (Fin 2) (Fin q)), ¬ SelectorCycleBalance S →
      ∃ x, AllHeadNormal x ∧ PositiveDensity (selectorPhysicalFlag S x) ∧
        ¬ DimensionNormal 2 (output x (selectorPhysicalFlag S x)) := by
  classical
  constructor
  · intro h q S hbad
    have hp : ¬ OneHeadPreserves S AllHeadNormal (DimensionNormal 2) :=
      fun hpres => hbad ((h q S).2.1.mpr hpres)
    change ¬ ∀ x, AllHeadNormal x → PositiveDensity (selectorPhysicalFlag S x) →
      DimensionNormal 2 (output x (selectorPhysicalFlag S x)) at hp
    push Not at hp
    exact hp
  · intro h q S
    have hnec (hpres : OneHeadPreserves S AllHeadNormal (DimensionNormal 2)) :
        SelectorCycleBalance S := by
      by_contra hbad
      obtain ⟨x,hx,hd,hy⟩ := h q S hbad
      exact hy (hpres x hx hd)
    exact ⟨⟨selectorBalance_preserves_dimension S, fun hp => hnec (fun x hx hd =>
      hp 2 (by decide) x (hx 2 (by decide)) hd)⟩,
      ⟨selectorBalance_preserves_allHeadNormal S, hnec⟩,
      selectorCycleBalance_iff_normalDiscrepancy S,
      selectorBalance_preserves_random S⟩

/-- In the two-head selection witness it is enough to establish properness,
full input dimension, and a strict output dimension drop on the tape
with the required prefix and movement. -/
theorem selectionWitness_iff_dimension_drop : SelectionWitnessStatement ↔
    ∀ (q : ℕ) (R : SelectionRule 2 1 (Fin q)), ∃ ε : Finset (Fin q × Fin 2) → ℝ,
      ∀ x, DimensionNormal 2 x → PositiveDensity (adaptiveFlag R x) →
        ¬ BoundedDiscrepancy (adaptiveFlag R x) → ∀ n : ℕ, ∃ y,
          prefixList y n = prefixList x n ∧ AllHeadNormal y ∧
          PositiveDensity (adaptiveFlag R y) ∧
          adim 2 {output y (adaptiveFlag R y)} < 1 ∧ SameSelectorMotion R ε x y := by
  constructor
  · intro hw q R
    obtain ⟨ε,h⟩ := hw q R
    refine ⟨ε, ?_⟩
    intro x hx hp hbad n
    obtain ⟨y,hwrd,hy,hyp,hld,_,_,hm⟩ := h x hx hp hbad n
    exact ⟨y,hwrd,hy,hyp,hld,hm⟩
  · intro hw q R
    obtain ⟨ε,h⟩ := hw q R
    refine ⟨ε, ?_⟩
    intro x hx hp hbad n
    obtain ⟨y,hwrd,hy,hyp,hld,hm⟩ := h x hx hp hbad n
    refine ⟨y,hwrd,hy,hyp,hld,?_,?_,hm⟩
    · intro hrandom
      have he := (adaptiveGambling (by decide) (output y (adaptiveFlag R y))).1.mpr hrandom
      exact (ne_of_lt hld) he
    · intro hdisc
      have he := (finiteSelection_discrepancy_transfer discrepancySelection R (r:=2)
        (by decide) y hdisc).1 (hy 4 (by decide))
      exact (ne_of_lt hld) he

end Agafonov.Algthermo.Heads
