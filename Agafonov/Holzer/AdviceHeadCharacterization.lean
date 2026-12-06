import Agafonov.Holzer.UniformClosure
import Agafonov.Holzer.AdviceTheoremTwentySix
import Agafonov.Holzer.AdviceTheoremTwentyFour
import Agafonov.Holzer.HeadsToLogspace

/-!
# Unconditional uniform corollaries
-/

namespace Agafonov.Holzer

open Logspace

/-- Holzer, Corollary 27, unconditionally, for the full or synchronized trajectory convention
and the indexed projection reductions. -/
theorem holzerCorollaryTwentySeven_holds (mode : HolzerTrajectory)
    (hm : mode = .full ∨ mode = .synchronized) :
    ((HolzerNCOneClass = HolzerAdvicePoly LogspaceL ↔
        HolzerUniformClass Bool 2 true true ⊆
          HolzerAdvicePoly (HolzerUniformDiClass Bool 5 true false mode)) ∧
     (HolzerNCOneClass = HolzerAdvicePoly LogspaceNL ↔
        HolzerUniformClass Bool 2 false true ⊆
          HolzerAdvicePoly (HolzerUniformDiClass Bool 5 true false mode))) :=
  holzerCorollaryTwentySeven_of_theoremTwentySix HolzerIndexedProjectionRed mode
    (holzerTheoremTwentySix_holds mode hm) holzerLemmaSeven_holds
    HolzerIndexedProjection_closed_nc

end Agafonov.Holzer
