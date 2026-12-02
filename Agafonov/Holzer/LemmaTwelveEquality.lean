import Agafonov.Holzer.LemmaTwelve
import Agafonov.Holzer.LemmaTwelveConverse

/-!
# Holzer's nonuniform branching-program characterization
Holzer (2002), Lemma 12, both inclusions at every positive head count.
-/

namespace Agafonov.Holzer

theorem HolzerLemmaTwelveStatement_holds : HolzerLemmaTwelveStatement := by
  intro k hk det
  apply Set.Subset.antisymm
  · exact holzerNu_subset_bp k det
  · exact holzerBP_subset_nu k hk det

end Agafonov.Holzer

#print axioms Agafonov.Holzer.HolzerLemmaTwelveStatement_holds
