module
public import Agafonov.Algthermo.Heads.SelectionWitness
public import Agafonov.Algthermo.SemanticSelection
@[expose] public section

/-!
# The semantic selection criterion

The semantic criterion in *Selection-based multi-head
Kamae–Weiss* (§3.14) follows from the verified discrepancy
reduction and the prescribed-world selection witness.
-/

namespace Agafonov.Algthermo

/-- The exact semantic criterion for two-head selection. -/
theorem SemanticSelection_holds : SemanticSelectionStatement :=
  semanticSelection_of_witness SelectionWitness_holds

end Agafonov.Algthermo
