module
public import Agafonov.Algthermo.StorageGibbs.QueuePass
@[expose] public section

/-!
# Two-stack capture and transfer

The two-stack predictor in Theorem 7.6 of the half-barrier paper
alternates reverse and forward passes. The original first cell is
marked during capture so it identifies the end of every reverse pass.
-/

namespace Agafonov.Algthermo.StorageGibbs

open Algthermo.Storage

noncomputable section

/-- A replay cell also tracks whether it is the first captured bit. -/
abbrev ReplayCell := QueueCell × Bool

/-- Every ordinary pass either captures, reverses the stack, or moves
the bits back to their original orientation. -/
inductive ReplayPhase
  | seedFirst | seedLast | capture | backward (q : QueueMode) | forward (q : QueueMode)
  deriving DecidableEq, Fintype

/-- The flag tells which physical stack supplies the cells for the pass. -/
abbrev ReplayState := Bool × ReplayPhase

def replayStateCode : ReplayState ≃ Fin (Fintype.card ReplayState) := Fintype.equivFin _
def replayCellCode : ReplayCell ≃ Fin (Fintype.card ReplayCell) := Fintype.equivFin _

/-- A dummy on a stack needs a capture position tag. -/
def stackClockCell (tag : PassTag) : ReplayCell := (queueClockCell tag, false)

/-- The local transition describes what to push onto the receiving
stack, whether to swap roles, and the next phase. -/
def stackPassStep (p : ReplayPhase) (a : Option ReplayCell) (empty : Bool) (b : Bit) :
    Bool × ReplayPhase × List ReplayCell :=
  match p with
  | .seedFirst => (false, .seedLast, [((b,.penultimate,false),true)])
  | .seedLast => (true, .backward .seek, [((b,.last,false),false)])
  | .capture =>
      let tag := (a.getD (stackClockCell .last)).1.2.1
      if tag = .last then (true, .backward .seek, [((b,tag,false),empty)])
      else (false, .capture, [((b,tag,false),empty)])
  | .backward q =>
      let cell := a.getD (stackClockCell .last)
      if cell.2 then (true, .forward q, [cell]) else (false, .backward q, [cell])
  | .forward q =>
      let cell := a.getD (stackClockCell .last)
      let (r, v) := queuePassStep q cell.1 b
      if q = .doubleClock then
        let out := if empty then [stackClockCell .penultimate, stackClockCell .last]
          else [stackClockCell .body, stackClockCell .body]
        if cell.1.2.1 = .last then (true, .capture, out) else (false, .forward q, out)
      else
        let out := v.map fun x => (x, cell.2)
        if cell.1.2.1 = .last then (true, .backward r, out) else (false, .forward r, out)

/-- Capture bets fairly, while both directions of replay bet on the
symbol at the source top. -/
def stackPassWager (p : ReplayPhase) (a : Option ReplayCell) : Wager :=
  match p with
  | .backward _ | .forward _ => certainWager (a.getD (stackClockCell .last)).1.1
  | _ => storageFairWager

/-- In each transfer the frozen two-stack table keeps the old receiving
top immediately below the newly pushed cells. -/
abbrev transferStackGambler : TwoStackGambler where
  states := Fintype.card ReplayState
  symbols := Fintype.card ReplayCell
  start := replayStateCode (false, .seedFirst)
  table := fun q l r b =>
    let (side, p) := replayStateCode.symm q
    let src := if side then r else l
    let dst := if side then l else r
    let (swap, p', out) := stackPassStep p (src.map replayCellCode.symm) dst.isNone b
    let q' := replayStateCode ((if swap then !side else side), p')
    let push := out.map replayCellCode ++ dst.toList
    if side then (q', push, []) else (q', [], push)
  bet := fun q l r =>
    let (side, p) := replayStateCode.symm q
    stackPassWager p ((if side then r else l).map replayCellCode.symm)

/-- Configurations are expressed in the current source/receiving order. -/
def stackPassConfig (side : Bool) (p : ReplayPhase) (src dst : List ReplayCell) :
    Fin transferStackGambler.states ×
      List (Fin transferStackGambler.symbols) × List (Fin transferStackGambler.symbols) :=
  (replayStateCode (side,p),
   (if side then dst else src).map replayCellCode,
   (if side then src else dst).map replayCellCode)

/-- The direction-neutral update is a single frozen two-stack transition. -/
theorem stackPass_advance (side : Bool) (p : ReplayPhase) (src dst : List ReplayCell) (b : Bit) :
    let (swap, p', out) := stackPassStep p src.head? dst.head?.isNone b
    transferStackGambler.control.advance (stackPassConfig side p src dst) (some b) =
      some (if swap then stackPassConfig (!side) p' (out ++ dst) src.tail
        else stackPassConfig side p' src.tail (out ++ dst)) := by
  cases side <;> cases src <;> cases dst <;>
    simp only [TwoStackGambler.control, transferStackGambler, stackPassConfig,
      Equiv.symm_apply_apply, List.map_nil, List.map_cons, List.head?_nil, List.head?_cons,
      Option.map_none, Option.map_some, Option.isNone_none, Option.isNone_some,
      Option.toList_none, Option.toList_some, List.tail_nil, List.tail_cons,
      Bool.false_eq_true, ite_false, ite_true, List.append_nil, List.map_append] <;>
    split <;> simp_all [List.append_assoc]

/-- The wager agrees with the direction-neutral pass description. -/
theorem stackPass_bet (side : Bool) (p : ReplayPhase) (src dst : List ReplayCell) :
    let c := stackPassConfig side p src dst
    transferStackGambler.bet c.1 c.2.1.head? c.2.2.head? = stackPassWager p src.head? := by
  cases side <;> cases src <;> simp [transferStackGambler, stackPassConfig]

end

end Agafonov.Algthermo.StorageGibbs
