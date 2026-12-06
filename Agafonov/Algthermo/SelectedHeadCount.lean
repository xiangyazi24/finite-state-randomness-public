module
public import Agafonov.Algthermo.SelectorCycles
@[expose] public section

/-!
# Head counts under binary selection

The flag-and-data example and the bounded-discrepancy and sharpness theorems
of *Selection-based multi-head Kamae–Weiss* concern the selected output at its
own rank clock.
-/

namespace Agafonov.Algthermo

open Filter Topology Multihead

/-- Keep the data cell of a pair precisely when its preceding flag is one. -/
def flaggedData (x : ℕ → Fin 2) (n : ℕ) : Prop := n % 2 = 1 ∧ x (n-1) = 1

/-- Existence consequence of the flag-and-copy construction. -/
def FlaggedSelectionStatement : Prop :=
  ∃ x : ℕ → Fin 2, AllHeadNormal x ∧
    Tendsto (frequency (flaggedData x)) atTop (𝓝 (1 / 4 : ℝ)) ∧
    let y := output x (flaggedData x)
    IsNormal y ∧ (∀ h, 2 ≤ h → adim h {y} = 1/2) ∧ ¬ AdaptiveRandom 2 y

/-- Bounded discrepancy with a finite movement driver preserves each output level
at the product head count. -/
def DiscrepancySelectionStatement : Prop :=
  ∀ {g r}, 0 < g → 0 < r → ∀ q (G : AdaptiveMultiheadGambler (Fin 2) (Fin q) (g - 1))
    (L : Set (List (View 2 (g - 1)))), FiniteAccepting L → ∀ x,
    let P := fun n => history G x n ∈ L
    BoundedDiscrepancy P →
      (DimensionNormal (g*r) x → DimensionNormal r (output x P)) ∧
      (AdaptiveRandom (g*r) x → AdaptiveRandom r (output x P))

/-- One less than the product head count can fail even for a fixed quota on
all tapes and an autonomous clock. -/
def HeadProductSharpnessStatement : Prop :=
  ∀ g r : ℕ, 0 < g → 0 < r → 2 ≤ g*r →
    ∃ (q : ℕ) (R : SelectionRule 2 (g-1) (Fin q)), R.clocked ∧
      let L := 2^(g-1)
      let P := fun x n => R.accepts (R.run x n).1 = true
      (∀ x j, retained (P x) ((j+1)*L) = retained (P x) (j*L) + 1) ∧
      ∃ x, DimensionNormal (g*r-1) x ∧ adim r {output x (P x)} < 1

end Agafonov.Algthermo
