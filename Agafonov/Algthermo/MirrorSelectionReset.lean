module
public import Agafonov.Algthermo.MirrorSelectionMachine
@[expose] public section

/-! A reflected macro stage restores the concrete real-time selector's
state and stack, so independently chosen stages can be concatenated. -/

namespace Agafonov.Algthermo.Storage.ContextFreeSelection

theorem readWord_macros (s l : List Macro) (p : ℕ) :
    readWord macroSelector.toPushdown.control (boundaryConfig s) (macroWord l) =
      some (boundaryConfig (l.foldl (mirrorMacroRead macroWordReverse) (s,p)).1) := by
  induction l generalizing s p with
  | nil => rfl
  | cons a l ih =>
    change readWord macroSelector.toPushdown.control (boundaryConfig s) (List.ofFn a ++ macroWord l) = _
    rw [readWord_append, readWord_one_macro, Option.bind_some, List.foldl_cons]
    exact ih _ _

theorem stage_resets (s l : List Macro) (hs : reducedMirrorStack macroWordReverse s) :
    readWord macroSelector.toPushdown.control (boundaryConfig s) (stageWord l) =
      some (boundaryConfig s) := by
  have E : stageWord l = macroWord (l ++ reflectedMacros macroWordReverse l) := by
    unfold stageWord
    rw [← macroWord_reflected]
    exact List.flatMap_append.symm
  rw [E, readWord_macros s _ 0,
    mirrorMacroFold_reflection macroWordReverse (macroWordReverse_involutive 3) _ _ _ hs]

end Agafonov.Algthermo.Storage.ContextFreeSelection
