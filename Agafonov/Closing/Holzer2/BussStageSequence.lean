module
public import Agafonov.Closing.Holzer2.BussControlCarry
public import Agafonov.Closing.Holzer2.BussControlResume
@[expose] public section

/-!
# A finite sequence of Buss stages with retained observations

Holzer (2002), Lemma 7, and Buss (1987), Sections 2–3.
Successive tape operations share a finite record of completed
observations and the same physical tape file.
-/

namespace Agafonov.Closing.Holzer2

open Agafonov.Holzer

noncomputable section

/-- A local routine with entry and exit functions for retained data. -/
structure BussStage (α : Type) (g t : ℕ) where
  /-- Number of local states. -/
  control : ℕ
  /-- Local transitions on the common tapes. -/
  routine : BussRoutine g t control
  /-- The local entry depends on the data from completed stages. -/
  enter : Option Bool → α → Fin control
  /-- The stopped control contributes a finite observation. -/
  finish : α → Fin control → α

/-- The data and tape placement at a boundary between stages. -/
structure BussStagePlacement (α : Type) (g t : ℕ) where
  /-- Already acquired finite observations. -/
  data : α
  /-- Current tape-head positions. -/
  heads : Fin (t + 2) → ℕ
  /-- Current tapes. -/
  cells : Fin (t + 2) → ℕ → Option (Bool ⊕ Fin g)

variable {g t : ℕ} {α : Type} [Fintype α]

/-- Enter a local stage from the given tape placement and data. -/
def bussStageEntry (S : BussStage α g t) (candidate : Option Bool)
    (before : BussStagePlacement α g t) : HolzerLogtimeConfig S.routine.toMachine :=
  ⟨S.enter candidate before.data, before.heads, before.cells⟩

/-- Carry the stage result and its tape placement to the next stage. -/
def bussStageExit (S : BussStage α g t) (data : α) (z : HolzerLogtimeConfig S.routine.toMachine) :
    BussStagePlacement α g t :=
  ⟨S.finish data z.state, z.head, z.cells⟩

/-- An execution of a fixed stage sequence, at absolute times. Each
local run ends blocked and is followed by one dispatch. -/
inductive BussStagesRun (w : List Bool) (candidate : Option Bool) :
    List (BussStage α g t) → ℕ → BussStagePlacement α g t → ℕ → BussStagePlacement α g t → Prop
  | nil (time : ℕ) (s : BussStagePlacement α g t) : BussStagesRun w candidate [] time s 0 s
  | cons {S : BussStage α g t} {ss : List (BussStage α g t)} {time first rest : ℕ}
      {before after : BussStagePlacement α g t} {mid : HolzerLogtimeConfig S.routine.toMachine}
      (run : bussContinue S.routine.toMachine w time (some (bussStageEntry S candidate before)) first = some mid)
      (blocked : holzerLogtimeAction S.routine.toMachine w (time + first) mid = none)
      (tail : BussStagesRun w candidate ss (time + first + 1) (bussStageExit S before.data mid) rest after) :
      BussStagesRun w candidate (S :: ss) time before (first + 1 + rest) after

omit [Fintype α] in
/-- Concatenate two stage executions at their common tape placement. -/
theorem BussStagesRun.append {w : List Bool} {candidate : Option Bool}
    {ss ts : List (BussStage α g t)} {time a : ℕ} {before middle : BussStagePlacement α g t}
    (h : BussStagesRun w candidate ss time before a middle) :
    ∀ {b : ℕ} {after : BussStagePlacement α g t},
      BussStagesRun w candidate ts (time + a) middle b after →
      BussStagesRun w candidate (ss ++ ts) time before (a + b) after := by
  induction h with
  | nil time s =>
      intro b after hn
      simpa only [Nat.add_zero, Nat.zero_add, List.nil_append] using hn
  | @cons S ss time first rest before middle mid run block tail ih =>
      intro b after hn
      have hrest := ih (by simpa only [Nat.add_assoc] using hn)
      simpa only [List.cons_append, Nat.add_assoc] using (BussStagesRun.cons run block hrest)

/-- Run a stage on selected finite data while retaining the rest of
the surrounding data record. -/
def BussStage.withData {β : Type} (S : BussStage α g t) (get : β → α) (set : β → α → β) : BussStage β g t :=
  ⟨S.control, S.routine, fun b data => S.enter b (get data),
    fun data s => set data (S.finish (get data) s)⟩

omit [Fintype α] in
/-- Retain the surrounding data through the physical stage sequence.
The selected part of the stopped record is exactly the last update. -/
theorem BussStagesRun.withData {β : Type} {w : List Bool} {candidate : Option Bool}
    {ss : List (BussStage α g t)} {time steps : ℕ} {before after : BussStagePlacement α g t}
    (h : BussStagesRun w candidate ss time before steps after) (get : β → α) (set : β → α → β)
    (hget : ∀ record data, get (set record data) = data)
    (hwrite : ∀ record, set record (get record) = record)
    (hwrite_write : ∀ record a b, set (set record a) b = set record b) :
    ∀ record, get record = before.data →
      BussStagesRun w candidate (ss.map (fun S => S.withData get set)) time
        ⟨record, before.heads, before.cells⟩ steps ⟨set record after.data, after.heads, after.cells⟩ := by
  induction h with
  | nil time s =>
      intro record hr
      rw [← hr, hwrite]
      exact BussStagesRun.nil _ _
  | @cons S ss time first rest before after mid hrun hblock htail ih =>
      intro record hr
      let midData := set record (S.finish (get record) mid.state)
      have hm : get midData = (bussStageExit S before.data mid).data := by
        change get (set record (S.finish (get record) mid.state)) = S.finish before.data mid.state
        rw [hget, hr]
      have hrest := ih midData hm
      have hfirst : bussContinue S.routine.toMachine w time
          (some (bussStageEntry (S.withData get set) candidate ⟨record, before.heads, before.cells⟩))
          first = some mid := by
        change bussContinue S.routine.toMachine w time
          (some (⟨S.enter candidate (get record), before.heads, before.cells⟩ :
            HolzerLogtimeConfig S.routine.toMachine)) first = some mid
        rw [hr]
        exact hrun
      have hfull := BussStagesRun.cons
        (S := S.withData get set)
        (before := (⟨record, before.heads, before.cells⟩ : BussStagePlacement β g t))
        (mid := mid) hfirst hblock hrest
      simpa only [List.map_cons, midData, hwrite_write] using hfull

/-- A compiled sequence supplies a physical routine and its finite
entry and result functions. -/
structure BussStageSequence (α : Type) (g t : ℕ) where
  /-- Number of compiled states. -/
  control : ℕ
  /-- Local transitions for the complete sequence. -/
  routine : BussRoutine g t control
  /-- Entry control for the supplied data. -/
  enter : Option Bool → α → Fin control
  /-- Data returned at the stopped terminal stage. -/
  read : Fin control → Option α

def stageTerminal (seed : α) (accept : α → Bool) : BussStageSequence α g t :=
  let code := Fintype.equivFin α
  ⟨Fintype.card α, ⟨fun _ => code seed, fun q => accept (code.symm q), fun _ => false, fun _ _ _ => none⟩,
    fun _ s => code s, fun q => some (code.symm q)⟩

def stageHandoff (S : BussStage α g t) (G : BussStageSequence α g t)
    (candidate : Option Bool) (q : Fin (Fintype.card (α × Fin S.control))) : Fin G.control :=
  let data := bussCarryRead α S.control q
  G.enter candidate (S.finish data.1 data.2)

/-- Compile the stage sequence while retaining its finite observations
and its original candidate. -/
def bussStageSequence (seed : α) (accept : α → Bool) :
    List (BussStage α g t) → BussStageSequence α g t
  | [] => stageTerminal seed accept
  | S :: ss =>
      let G := bussStageSequence seed accept ss
      let F := S.routine.carry (fun _ => seed)
      let send := stageHandoff S G
      let M := bussControlCompose F G.routine send
      let enter := fun candidate data =>
        (bussControlComposeLeft F G.routine send candidate
          ⟨bussCarryState α S.control data (S.enter candidate data), fun _ => 0, fun _ _ => none⟩).state
      let read := fun q => (bussControlComposeRightState F G.routine send q).bind G.read
      ⟨M.control, BussRoutine.ofMachine M, enter, read⟩

/-- Interpret the initial data and physical tape file as a configuration
of the compiled sequence. -/
def bussStageSequenceEntry (G : BussStageSequence α g t) (candidate : Option Bool)
    (before : BussStagePlacement α g t) : HolzerLogtimeConfig G.routine.toMachine :=
  ⟨G.enter candidate before.data, before.heads, before.cells⟩

/-- The compiled sequence follows every verified sequence of local
 effects and returns its data, with the same tapes and exact duration. -/
theorem bussStageSequence_run (seed : α) (accept : α → Bool) (w : List Bool) (candidate : Option Bool)
    {ss : List (BussStage α g t)} {time steps : ℕ} {before after : BussStagePlacement α g t}
    (h : BussStagesRun w candidate ss time before steps after) :
    let G := bussStageSequence seed accept ss
    ∃ z, bussContinue G.routine.toMachine w time (some (bussStageSequenceEntry G candidate before)) steps =
        some z ∧ holzerLogtimeAction G.routine.toMachine w (time + steps) z = none ∧
      G.read z.state = some after.data ∧ G.routine.accept z.state = accept after.data ∧
      z.head = after.heads ∧ z.cells = after.cells := by
  induction h with
  | nil time s =>
      let G := bussStageSequence seed accept ([] : List (BussStage α g t))
      refine ⟨bussStageSequenceEntry G candidate s, rfl, rfl, ?_, ?_, rfl, rfl⟩
      · change some ((Fintype.equivFin α).symm (Fintype.equivFin α s.data)) = _
        rw [Equiv.symm_apply_apply]
      · change accept ((Fintype.equivFin α).symm (Fintype.equivFin α s.data)) = _
        rw [Equiv.symm_apply_apply]
  | @cons S ss time first rest before after mid hr hb _ ih =>
      let F := S.routine.carry (fun _ => seed)
      let G := bussStageSequence seed accept ss
      let send := stageHandoff S G
      let s := bussCarryConfig S.routine (fun _ => seed) before.data (bussStageEntry S candidate before)
      let v := bussCarryConfig S.routine (fun _ => seed) before.data mid
      obtain ⟨z, hz, hstop, hread, haccept, hh, hc⟩ := ih
      have hfirst : bussContinue F.toMachine w time (some s) first = some v := by
        have hlocal := bussCarry_continue S.routine (fun _ => seed) before.data w time first
          (some (bussStageEntry S candidate before))
        rw [hr] at hlocal
        exact hlocal
      have hblock : holzerLogtimeAction F.toMachine w (time + first) v = none :=
        (bussCarry_blocked S.routine (fun _ => seed) before.data w (time + first) mid).mpr hb
      have hentry : bussControlRestart G.routine send candidate v =
          bussStageSequenceEntry G candidate (bussStageExit S before.data mid) := by
        apply bussConfig_eq
        · change G.enter candidate (S.finish
              (bussCarryRead α S.control (bussCarryState α S.control before.data mid.state)).1
              (bussCarryRead α S.control (bussCarryState α S.control before.data mid.state)).2) = _
          rewrite [bussCarryRead_state]
          rfl
        · rfl
        · rfl
      rw [← hentry] at hz
      let out := bussControlComposeRight F G.routine send candidate z
      refine ⟨out, ?_, ?_, ?_, ?_, hh, hc⟩
      · exact bussControlCompose_continue F G.routine send w candidate time first rest s v z hfirst hblock hz
      · change holzerLogtimeAction (bussControlCompose F G.routine send) w
          (time + (first + 1 + rest)) out = none
        have h := bussControlComposeRight_blocked F G.routine send w candidate _ z hstop
        simpa only [Nat.add_assoc] using h
      · change (bussControlComposeRightState F G.routine send out.state).bind G.read = _
        rw [bussControlComposeRightState_config]
        exact hread
      · change (bussControlCompose F G.routine send).accept out.state = _
        rw [bussControlComposeRight_accept]
        exact haccept


end

end Agafonov.Closing.Holzer2
