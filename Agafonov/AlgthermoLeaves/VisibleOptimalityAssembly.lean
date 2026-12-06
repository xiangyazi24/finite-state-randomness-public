module
public import Agafonov.AlgthermoLeaves.VisibleOptimalityConstants
@[expose] public section

/-!
# Visible optimality theorem

The explicit witness and the two sharp best-constant calculations
establish the frozen visible optimality proposition.
-/

namespace Agafonov.Algthermo.Storage

theorem visibleOptimality_holds : visibleOptimalityStatement := by
  unfold visibleOptimalityStatement
  constructor
  · refine ⟨visibleWitnessTape, ?_, ?_⟩
    · exact visibleWitness_fsDim_eq
    · exact visibleWitness_visibleDim_eq
  constructor
  · exact le_antisymm visible_bestConstant_upper visible_bestConstant_lower
  · exact le_antisymm visible_union_bestConstant_upper visible_union_bestConstant_lower

end Agafonov.Algthermo.Storage
