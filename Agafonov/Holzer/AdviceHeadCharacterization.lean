module
public import Agafonov.Holzer.UniformClosure
public import Agafonov.Holzer.AdviceTheoremTwentySix
public import Agafonov.Holzer.AdviceTheoremTwentyFour
public import Agafonov.Holzer.HeadsToLogspace
@[expose] public section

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
