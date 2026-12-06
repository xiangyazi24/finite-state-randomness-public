module
public import Agafonov.Algthermo.MirrorSelectionMachine
@[expose] public section

/-! The concrete real-time selector emits the macro-level selected word
on every reflected stage, as required in Theorem 8.3. -/

namespace Agafonov.Algthermo.Pushdown

open Agafonov Agafonov.Algthermo.Storage Agafonov.Algthermo.Storage.ContextFreeSelection
noncomputable section

private abbrev SelectorConfig := macroSelector.toPushdown.Config

private def findSelected (c : Option SelectorConfig) : Word → Word
  | [] => []
  | a :: w =>
    (if (c.map (fun d => macroSelector.keep d.state d.top)).getD false then [a] else []) ++
      findSelected (c.bind (fun d => macroSelector.toPushdown.control.advance d (some a))) w

private theorem findSelected_indexed (c : Option SelectorConfig) (w : Word) :
    findSelected c w =
      (List.ofFn fun i : Fin w.length =>
        if ((c.bind (fun d => readWord macroSelector.toPushdown.control d (w.take i.val))).map
            (fun d => macroSelector.keep d.state d.top)).getD false
        then some (w.get i) else none).filterMap id := by
  induction w generalizing c with
  | nil => rfl
  | cons a w ih =>
    rw [findSelected, ih, List.ofFn_succ]
    simp only [Fin.val_zero, List.take_zero, List.get_cons_zero, Fin.val_succ,
      List.take_succ_cons, readWord, Option.bind_assoc]
    have H : c.bind (fun d => some d) = c := by cases c <;> rfl
    rw [H]
    split <;> rfl

private theorem keep_pack (q : MirrorMacroState 3) (s : List Macro) :
    macroSelector.keep (packConfig q s).state (packConfig q s).top =
      (decide (q.1 = 0) && keepStack s) := by
  cases s <;>
    simp only [macroSelector, packConfig, keepStack, Equiv.symm_apply_apply]

private theorem findSelected_some_cons (c : SelectorConfig) (a : Bit) (w : Word) :
    findSelected (some c) (a :: w) =
      (if macroSelector.keep c.state c.top then [a] else []) ++
        findSelected (macroSelector.toPushdown.control.advance c (some a)) w := rfl

private theorem findSelected_macro_cons (s : List Macro) (a : Macro) (w : Word) :
    findSelected (some (boundaryConfig s)) (List.ofFn a ++ w) =
      (if keepStack s then [a 0] else []) ++
        findSelected (some (boundaryConfig (mirrorMacroStep macroWordReverse a s).1)) w := by
  rw [ofFn_three]
  change findSelected (some (packConfig (0, fun _ => 0) s)) (a 0 :: a 1 :: a 2 :: w) = _
  rw [findSelected_some_cons, keep_pack, advance_pack_continue _ _ _ _ (by decide)]
  rw [findSelected_some_cons, keep_pack, advance_pack_continue _ _ _ _ (by decide)]
  rw [findSelected_some_cons, keep_pack, advance_pack_finish _ _ _ _ (by decide)]
  change (if keepStack s then [a 0] else []) ++ ([] ++ ([] ++
    findSelected (some (boundaryConfig (mirrorMacroStep macroWordReverse
      (Function.update (Function.update (Function.update (fun _ : Fin 3 => (0 : Bit))
        (0 : Fin 3) (a 0)) 1 (a 1)) 2 (a 2)) s).1)) w)) = _
  simp only [updated_macro, List.nil_append]

private theorem findSelected_macros (s l : List Macro) :
    findSelected (some (boundaryConfig s)) (macroWord l) = macroSelected s l := by
  induction l generalizing s with
  | nil => rfl
  | cons a l ih =>
    change findSelected (some (boundaryConfig s)) (List.ofFn a ++ macroWord l) = _
    rw [findSelected_macro_cons, ih]
    rfl

/-- The concrete selector emits the same letters as the macro-level expression
on a reflected stage, including the decision taken before each macro. -/
theorem macroSelectedWord_eq_stageOutput (l : List Macro) :
    selectedWord macroSelector.decision (stageWord l) = stageOutput l := by
  have hSilent : ∀ c, macroSelector.toPushdown.control.silent c = false := by
    intro c
    change (macroSelector.table c.state c.top none).isSome = false
    rw [macroSelector_contract.2.2.1]
    rfl
  have hDecision (v : Word) : macroSelector.decision v =
      ((readWord macroSelector.toPushdown.control macroSelector.start v).map
        (fun c => macroSelector.keep c.state c.top)).getD false := by
    unfold PushdownSelector.decision
    rw [macroSelector_contract.1, realtime_snapshot_eq_readWord _ hSilent]
    rfl
  have hStage : stageWord l = macroWord (l ++ reflectedMacros macroWordReverse l) := by
    unfold stageWord
    rw [← macroWord_reflected]
    exact List.flatMap_append.symm
  rw [hStage]
  unfold stageOutput selectedWord
  simp only [hDecision]
  rw [← boundaryConfig_nil]
  exact (findSelected_indexed (some (boundaryConfig []))
    (macroWord (l ++ reflectedMacros macroWordReverse l))).symm.trans
      (findSelected_macros _ _)

end
end Agafonov.Algthermo.Pushdown
