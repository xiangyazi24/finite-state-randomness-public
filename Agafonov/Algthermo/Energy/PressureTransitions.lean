module
public import Agafonov.Algthermo.Energy.PlantingPressure
@[expose] public section

/-!
# Matrix and tropical pressure transitions

Theorem B, Theorem C, and Remark T of *Partition functions of
finite-state energies and loss of normality*. The positive endpoint is
given by complete-component equilibria. The negative transition follows
from the common word bound proved by return-block planting.
-/

namespace Agafonov.Algthermo

open Agafonov.Algthermo.Energy

/-- The complete matrix-product classification. -/
theorem MatrixPressureTransitions_holds : MatrixPressureTransitionsStatement := by
  intro b d hb M hM
  apply (finiteStateTransitions_iff_endpoint_wordBound hb _ (matrixWordEnergy M hM)).2
  constructor
  · intro c hc hgreat
    obtain ⟨_, _, μ, hμ, hnonuniform, _⟩ := matrixEndpoint_corner hb M hM c hc hgreat
    exact ⟨μ, hμ, hnonuniform⟩
  · rintro ⟨β, hβ, hβN⟩
    exact negativeNormal_wordBound hb M hM .matrixProduct β hβ hβN

/-- The complete tropical maximum classification. -/
theorem TropicalPressureTransitions_holds : TropicalPressureTransitionsStatement := by
  intro b d hb M hM
  apply (tropicalTransitions_iff_negativeWordBound hb M hM).2
  rintro ⟨β, hβ, hβN⟩
  exact negativeNormal_wordBound hb M hM .tropical β hβ hβN


end Agafonov.Algthermo
