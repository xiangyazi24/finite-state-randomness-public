module
public import Agafonov.Algthermo.MirrorSelectionCounts
public import Agafonov.Algthermo.PushdownSelection
public import Agafonov.Algthermo.PushdownDimension
public import Mathlib.Tactic.FinCases
@[expose] public section

/-! The length-three selector reuses the reversal-macro machine.
The first read of a macro sees the old stack, and a complete macro
acts by exactly one push or inverse-matching pop. -/

namespace Agafonov.Algthermo.Storage.ContextFreeSelection

noncomputable section

def readWord {C : Type} (M : Control C) : C → Word → Option C
  | c, [] => some c
  | c, b :: w => (M.advance c (some b)).bind (fun d => readWord M d w)

theorem readWord_append {C : Type} (M : Control C) (c : C) (u v : Word) :
    readWord M c (u ++ v) = (readWord M c u).bind (fun d => readWord M d v) := by
  induction u generalizing c with
  | nil => rfl
  | cons a u ih =>
    simp only [List.cons_append, readWord, Option.bind_assoc]
    congr
    funext d
    exact ih d

private theorem trace_realtime {C : Type} (M : Control C)
    (hs : ∀ c, M.silent c = false) (w : Word) :
    ∀ n ≤ w.length, M.trace w n =
      (readWord M M.initial (w.take n)).map (fun c => (c,n)) := by
  intro n
  induction n with
  | zero => intro _; rfl
  | succ n ih =>
    intro hn
    have hlt : n < w.length := by omega
    rw [Control.trace, ih hlt.le, List.take_add_one, List.getElem?_eq_getElem hlt,
      readWord_append]
    simp only [Option.toList_some, Option.map]
    cases readWord M M.initial (List.take n w) with
    | none => rfl
    | some c =>
      simp only [Option.bind_some, hs, Bool.false_eq_true, ite_false, readWord]
      change (do
        let b ← w[n]?
        let d ← M.advance c (some b)
        pure (d,n+1)) = _
      rw [List.getElem?_eq_getElem hlt]
      change (M.advance c (some w[n])).bind (fun d => some (d,n+1)) = _
      cases M.advance c (some w[n]) <;> rfl

theorem realtime_snapshot_eq_readWord {C : Type} (M : Control C)
    (hSilent : ∀ c, M.silent c = false) (w : Word) :
    M.snapshot .early w w.length = readWord M M.initial w := by
  have E := trace_realtime M hSilent w w.length le_rfl
  rw [List.take_length] at E
  cases h : readWord M M.initial w with
  | none =>
    have hno : ¬ ∃ t, M.atSnapshot .early w w.length t := by
      rintro ⟨t,c,hc,_⟩
      have ht := M.trace_rank_eq_time_of_noSilent hSilent w t c w.length hc
      subst t
      rw [hc, h] at E
      cases E
    simp [Control.snapshot, Control.time, hno]
  | some c =>
    apply M.snapshot_eq_first_candidate (t := w.length)
    · simpa [h] using E
    · simp
    · rintro j ⟨d,hd,_⟩
      exact (M.trace_rank_eq_time_of_noSilent hSilent w j d w.length hd).le

def stateCode3 : MirrorMacroState 3 ≃ Fin (Fintype.card (MirrorMacroState 3)) :=
  Fintype.equivFin _

def symbolCode3 : MirrorMacroSymbol 3 ≃ Fin (Fintype.card (MirrorMacroSymbol 3)) :=
  Fintype.equivFin _

def macroSelector : PushdownSelector :=
  let G : PushdownGambler :=
    mirrorMacroGambler 3 (by decide) 0 (1/4 : ℚ) (by norm_num) (by norm_num) .early
  { toPushdown := G.toPushdown
    timing := .early
    start_late := by intro h; cases h
    initialized := ⟨G.start.state, G.start.top, 0, rfl⟩
    keep := fun q a =>
      let q' := stateCode3.symm q
      let a' := symbolCode3.symm a
      decide (q'.1 = 0) &&
        (match a' with
         | none => false
         | some v => decide (v (2 : Fin 3) = 0)) }

def packConfig (q : MirrorMacroState 3) (s : List Macro) :
    macroSelector.toPushdown.Config :=
  match s with
  | [] => ⟨stateCode3 q, symbolCode3 none, []⟩
  | a :: t => ⟨stateCode3 q, symbolCode3 (some a),
      t.map (fun b => symbolCode3 (some b)) ++ [symbolCode3 none]⟩

def boundaryConfig (s : List Macro) : macroSelector.toPushdown.Config :=
  packConfig (0, fun _ => 0) s

theorem boundaryConfig_nil : boundaryConfig [] = macroSelector.start := rfl

theorem macroSelector_contract :
    macroSelector.timing = .early ∧ macroSelector.start.tail = [] ∧
    (∀ q a, macroSelector.table q a none = none) ∧
    (∀ w, macroSelector.toPushdown.control.Defined .early w) := by
  refine ⟨rfl, rfl, fun _ _ => rfl, ?_⟩
  exact mirrorMacroGambler_defined 3 (by decide) 0 (1/4 : ℚ) (by norm_num) (by norm_num) .early

private def packedTop (s : List Macro) : MirrorMacroSymbol 3 := s.head?
private def packedTail (s : List Macro) : List (Fin (Fintype.card (MirrorMacroSymbol 3))) :=
  match s with
  | [] => []
  | _ :: t => t.map (fun b => symbolCode3 (some b)) ++ [symbolCode3 none]

private def applyReplacement (M : Pushdown) (q : Fin M.states)
    (l t : List (Fin M.symbols)) : Option M.Config :=
  match l ++ t with
  | [] => none
  | a :: u => some ⟨q,a,u⟩

private def codeRun (q : MirrorMacroState 3) (a : MirrorMacroSymbol 3)
    (t : List (Fin (Fintype.card (MirrorMacroSymbol 3)))) (b : Bit) :
    Option macroSelector.toPushdown.Config :=
  let z := mirrorMacroTransition (k := 3) (by decide) q a b
  applyReplacement macroSelector.toPushdown (stateCode3 z.1) (z.2.map symbolCode3) t

private theorem advance_of_entry (M : Pushdown) (c : M.Config)
    (b : Bit) (q : Fin M.states) (l : List (Fin M.symbols))
    (ht : M.table c.state c.top (some b) = some (q,l)) :
    M.control.advance c (some b) = applyReplacement M q l c.tail := by
  exact congrArg
    (fun entry : Option (Fin M.states × List (Fin M.symbols)) => do
      let (q', replacement) ← entry
      applyReplacement M q' replacement c.tail) ht

private theorem advance_pack (q : MirrorMacroState 3) (s : List Macro) (b : Bit) :
    macroSelector.toPushdown.control.advance (packConfig q s) (some b) =
      codeRun q (packedTop s) (packedTail s) b := by
  have EqTop : (packConfig q s).top = symbolCode3 (packedTop s) := by cases s <;> rfl
  have EqTail : (packConfig q s).tail = packedTail s := by cases s <;> rfl
  have EqState : (packConfig q s).state = stateCode3 q := by cases s <;> rfl
  let cn := packConfig q s
  let z := mirrorMacroTransition (k := 3) (by decide)
    (stateCode3.symm cn.state) (symbolCode3.symm cn.top) b
  have tableEq : macroSelector.table cn.state cn.top (some b) =
      some (stateCode3 z.1, z.2.map symbolCode3) := rfl
  rw [advance_of_entry macroSelector.toPushdown (packConfig q s) b
    (stateCode3 z.1) (z.2.map symbolCode3) tableEq]
  have Ez : z = mirrorMacroTransition (k := 3) (by decide) q (packedTop s) b := by
    dsimp only [z,cn]
    rw [EqTop, EqState, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  rw [Ez, EqTail]
  rfl

theorem advance_pack_continue (i : Fin 3) (v : Macro) (s : List Macro) (b : Bit)
    (h : i.val + 1 < 3) :
    macroSelector.toPushdown.control.advance (packConfig (i,v) s) (some b) =
      some (packConfig (⟨i.val + 1,h⟩,Function.update v i b) s) := by
  rw [advance_pack, codeRun]
  simp only [mirrorMacroTransition, dite_eq_left h]
  cases s <;> rfl

theorem advance_pack_finish (i : Fin 3) (v : Macro) (s : List Macro) (b : Bit)
    (h : ¬ i.val + 1 < 3) :
    macroSelector.toPushdown.control.advance (packConfig (i,v) s) (some b) =
      some (boundaryConfig (mirrorMacroStep macroWordReverse (Function.update v i b) s).1) := by
  rw [advance_pack, codeRun]
  simp only [mirrorMacroTransition, dite_eq_right h]
  cases s with
  | nil => rfl
  | cons a s =>
    by_cases H : a = macroWordReverse (Function.update v i b)
    · have E : packedTop (a :: s) = some (macroWordReverse (Function.update v i b)) := by
        simpa [packedTop] using H
      rw [ite_eq_left E, mirrorMacroStep, ite_eq_left (show (a::s).head? = _ from E)]
      cases s <;> rfl
    · have E : packedTop (a :: s) ≠ some (macroWordReverse (Function.update v i b)) := by
        simpa [packedTop] using H
      rw [ite_eq_right E, mirrorMacroStep, ite_eq_right (show ¬(a::s).head? = _ from E)]
      rfl

theorem updated_macro (a : Macro) :
    Function.update (Function.update (Function.update (fun _ : Fin 3 => (0 : Bit))
      (0 : Fin 3) (a 0)) 1 (a 1)) 2 (a 2) = a := by
  funext i
  fin_cases i <;> simp [Function.update]

theorem ofFn_three (a : Macro) : List.ofFn a = [a 0, a 1, a 2] := rfl

theorem readWord_one_macro (s : List Macro) (a : Macro) :
    readWord macroSelector.toPushdown.control (boundaryConfig s) (List.ofFn a) =
      some (boundaryConfig (mirrorMacroStep macroWordReverse a s).1) := by
  rw [ofFn_three, boundaryConfig, readWord, advance_pack_continue _ _ _ _ (by decide)]
  simp only [Option.bind_some, readWord]
  rw [advance_pack_continue _ _ _ _ (by decide)]
  simp only [Option.bind_some]
  rw [advance_pack_finish _ _ _ _ (by decide)]
  change some (boundaryConfig (mirrorMacroStep macroWordReverse
    (Function.update (Function.update (Function.update (fun _ : Fin 3 => (0 : Bit))
      (0 : Fin 3) (a 0)) 1 (a 1)) 2 (a 2)) s).1) = _
  rw [updated_macro]

end
end Agafonov.Algthermo.Storage.ContextFreeSelection
