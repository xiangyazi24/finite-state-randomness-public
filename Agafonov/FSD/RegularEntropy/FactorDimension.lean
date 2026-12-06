module
public import Agafonov.FSD.RegularEntropy.CoverDimension
public import Agafonov.FSD.RegularEntropy.FactorEntropy
@[expose] public section

/-!
# Dimension of sequences with subexponential factor growth

Bourke, Hitchcock and Vinodchandran (2005), Corollary 6.5.
-/

namespace Agafonov.FSD.BHV

open Agafonov.FSD.RegularEntropy

/-- Subexponential factor growth forces zero regular entropy and dimension (BHV Corollary 6.5). -/
theorem subexponentialFactorsDimension_holds : subexponentialFactorsDimensionStatement := by
  intro S h
  have hr := regularEntropyFactorBound_holds S
  have hf : factorEntropy S = 0 := h.limsup_eq
  rw [hf] at hr
  have hD := (dimension_le_strongDimension {S}).trans
    ((strongDimensionLeRegularEntropy_holds {S}).trans hr)
  exact ⟨le_antisymm hD ENNReal.toReal_nonneg,
    le_antisymm hr (regularEntropy_bounds {S}).1⟩


end Agafonov.FSD.BHV
