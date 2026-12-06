module
public import Agafonov.Algthermo.Pushdown.SelectionPushdownMass
public import Agafonov.Algthermo.Pushdown.SelectionPushdownStable
public import Agafonov.Algthermo.Pushdown.SelectionDimension
@[expose] public section

/-! Theorem 8.2: positive-density pushdown selection transfers
finite-state success to the original input. -/

namespace Agafonov.Algthermo.Pushdown

open Agafonov Agafonov.Algthermo.Storage

/-- The admitted product has the exact selected-word mass. -/
theorem timedSelectionProductMass : SelectionProductMass := by
  intro P Q hQ F W x hd hW
  let : Fintype Q := hQ
  obtain ⟨G,hG,hm⟩ := pdSelection_admitted P F.start F.step W x hd
  refine ⟨G,hG,?_⟩
  intro n
  rw [hm n]
  exact pdSelectionGambler_mass_eq P F W x hd hW n

end Agafonov.Algthermo.Pushdown

namespace Agafonov.Algthermo.Storage

/-- The pushdown selection inequality with positive lower density,
both snapshot conventions and the unbounded gambler class. -/
theorem pushdownSelection_holds : pushdownSelectionStatement :=
  Agafonov.Algthermo.Pushdown.pushdownSelection_of_productMass
    Agafonov.Algthermo.Pushdown.timedSelectionProductMass

end Agafonov.Algthermo.Storage
