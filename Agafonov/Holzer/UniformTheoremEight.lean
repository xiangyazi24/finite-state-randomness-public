import Agafonov.Holzer.UniformCursorIter
import Agafonov.Holzer.UniformNCForward
import Agafonov.Holzer.UniformStreamTheorem
import Agafonov.Holzer.UniformRefStream
import Agafonov.Holzer.UniformFinal

/-!
# Holzer, Theorem 8 and Corollary 9, unconditionally

The L-uniform `NC¹` class equals the union of the data-independent deterministic
multi-head classes, for the full and for the synchronized trajectory convention.
-/

namespace Agafonov.Holzer

open Logspace

/-- The uniform constant-width streams are the L-uniform `NC¹` languages. -/
theorem holzerUniformNC_eq_cwStream : HolzerUniformNCClass = UniformCWStream :=
  Set.Subset.antisymm holzerUniformNC_subset_cwStream
    (uniformBarrington_backward_of_graph cwStreamFormulaGraphStatement)

/-- Holzer, Theorem 8: the L-uniform `NC¹` is the union of the data-independent
deterministic classes (full or synchronized trajectories). -/
theorem holzerTheoremEight_holds (mode : HolzerTrajectory)
    (hm : mode = .full ∨ mode = .synchronized) :
    HolzerTheoremEightStatement HolzerUniformNCClass mode := by
  refine ⟨hm, ?_⟩
  refine Set.Subset.antisymm ?_ ?_
  · intro A hA
    have hcw : A ∈ UniformCWStream := holzerUniformNC_subset_cwStream hA
    have hs : A ∈ HolzerDiUnion .synchronized := uniformCWStream_subset_diUnion_synchronized hcw
    rcases hm with rfl | rfl
    · exact holzerDiUnion_synchronized_subset_full hs
    · exact hs
  · intro A hA
    have hf : A ∈ HolzerDiUnion .full := by
      rcases hm with rfl | rfl
      · exact hA
      · exact holzerDiUnion_synchronized_subset_full hA
    exact holzerUniformNC_eq_cwStream ▸ holzerDiUnion_full_subset_cwStream hf

/-- Holzer, Corollary 9, unconditionally, for the indexed projection reductions. -/
theorem holzerCorollaryNine_holds (mode : HolzerTrajectory)
    (hm : mode = .full ∨ mode = .synchronized) :
    ((HolzerUniformNCClass = LogspaceL ↔
        HolzerUniformClass Bool 2 true true ⊆ HolzerDiUnion mode) ∧
     (HolzerUniformNCClass = LogspaceNL ↔
        HolzerUniformClass Bool 2 false true ⊆ HolzerDiUnion mode)) :=
  holzerCorollaryNine_of_theoremEight HolzerUniformNCClass HolzerIndexedProjectionRed mode
    (holzerTheoremEight_holds mode hm) holzerLemmaSeven_holds
    holzerUniformNC_projectionClosed_holds

#print axioms Agafonov.Holzer.holzerTheoremEight_holds
#print axioms Agafonov.Holzer.holzerCorollaryNine_holds

end Agafonov.Holzer
