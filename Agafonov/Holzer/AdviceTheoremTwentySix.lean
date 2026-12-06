module
public import Agafonov.Holzer.AdviceSquareScan
public import Agafonov.Holzer.AdviceDiUpper
public import Agafonov.Holzer.UniformStatement
@[expose] public section

/-!
# Holzer Theorem 26, unconditional

Nonuniform `NC¹` is the union of the data-independent deterministic head
classes with polynomial advice, and five heads suffice (Petersen).
-/

namespace Agafonov.Holzer

/-- The lower inclusion in both data-independent conventions. -/
theorem holzerLowerNC_mode (mode : HolzerTrajectory)
    (hm : mode = .full ∨ mode = .synchronized) :
    HolzerNCOneClass ⊆ HolzerAdvicePoly (HolzerUniformDiClass Bool 5 true false mode) := by
  rcases hm with rfl | rfl
  · exact holzerLowerNC_full holzerSquareScan_holds
  · exact HolzerLowerNCStatement_holds holzerSquareScan_holds

/-- Holzer, Theorem 26 (Petersen), proved outright for the full and the
synchronized convention. -/
theorem holzerTheoremTwentySix_holds (mode : HolzerTrajectory)
    (hm : mode = .full ∨ mode = .synchronized) :
    HolzerTheoremTwentySixStatement mode := by
  have hlow := holzerLowerNC_mode mode hm
  have hup := HolzerAdviceDiUnionStatement_holds mode
  exact ⟨hm,Set.Subset.antisymm (fun A hA => ⟨5,by norm_num,hlow hA⟩) hup,
    Set.Subset.antisymm hlow (fun A hA => hup ⟨5,by norm_num,hA⟩)⟩

end Agafonov.Holzer
