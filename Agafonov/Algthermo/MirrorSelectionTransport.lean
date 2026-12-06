module
public import Agafonov.Algthermo.MirrorSelectionReset
public import Agafonov.Algthermo.SelectionPrefixFold
@[expose] public section

/-! Selection across a reflected stage boundary is the concatenation of
the selections on the two sides of the boundary. -/

namespace Agafonov.Algthermo.Storage.ContextFreeSelection

private theorem macroSelector_noSilent (c : macroSelector.toPushdown.Config) :
    macroSelector.toPushdown.control.silent c = false := by
  change (macroSelector.table c.state c.top none).isSome = false
  rw [macroSelector_contract.2.2.1]
  rfl

/-- Decisions after a complete reflected stage agree with decisions at
the same prefix starting with the empty macro stack. -/
theorem macroDecision_stage_restart (l : List Macro) (w : Word) :
    macroSelector.decision (stageWord l ++ w) = macroSelector.decision w := by
  unfold PushdownSelector.decision
  rw [macroSelector_contract.1,
    realtime_snapshot_eq_readWord _ macroSelector_noSilent,
    realtime_snapshot_eq_readWord _ macroSelector_noSilent,
    readWord_append]
  change
    (((readWord macroSelector.toPushdown.control macroSelector.start (stageWord l)).bind
      (fun c => readWord macroSelector.toPushdown.control c w)).map
      (fun c => macroSelector.keep c.state c.top)).getD false = _
  rw [← boundaryConfig_nil, stage_resets [] l (by simp [reducedMirrorStack])]
  rfl

/-- Splitting off a reflected stage commutes with the concrete selector. -/
theorem macroSelectedWord_stage_append (l : List Macro) (w : Word) :
    selectedWord macroSelector.decision (stageWord l ++ w) =
      selectedWord macroSelector.decision (stageWord l) ++
        selectedWord macroSelector.decision w := by
  exact indexedSelection_append_restart _ _ _ (macroDecision_stage_restart l)

/-- Finite concatenations of reflected stages select stage by stage. -/
theorem macroSelectedWord_stages (ls : List (List Macro)) :
    selectedWord macroSelector.decision (ls.flatMap stageWord) =
      ls.flatMap (fun l => selectedWord macroSelector.decision (stageWord l)) := by
  induction ls with
  | nil => rfl
  | cons l ls ih =>
    rw [List.flatMap_cons, List.flatMap_cons, macroSelectedWord_stage_append, ih]

/-- A concrete selected prefix stays a prefix when more input arrives. -/
theorem macroSelectedWord_prefix (u v : Word) (h : u <+: v) :
    selectedWord macroSelector.decision u <+: selectedWord macroSelector.decision v :=
  indexedSelection_prefix macroSelector.decision u v h

end Agafonov.Algthermo.Storage.ContextFreeSelection
