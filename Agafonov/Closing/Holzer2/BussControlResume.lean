module
public import Agafonov.Closing.Holzer2.BussComposition
@[expose] public section

/-!
# Buss composition with a control-state handoff

A stationary dispatch passes the first routine's final control state and
the original output candidate to the second routine's start function.
The second routine inherits the tape cells and head positions.
-/

namespace Agafonov.Closing.Holzer2

open Agafonov.Holzer
open Agafonov.Holzer.Logspace

noncomputable section

variable {g t c d : ℕ}

abbrev ResumeStates (c d : ℕ) := Option Bool × (Fin c ⊕ Fin d)

def resumeCode (c d : ℕ) :
    ResumeStates c d ≃ Fin (Fintype.card (ResumeStates c d)) :=
  Fintype.equivFin _

def resumeTable (F : BussRoutine g t c) (G : BussRoutine g t d)
    (start : Option Bool → Fin c → Fin d) (control : ResumeStates c d)
    (seen : Fin (t + 2) → Option (Bool ⊕ Fin g)) (response : Option (Option Bool)) :
    Option (Fin (Fintype.card (ResumeStates c d)) ×
      (Fin (t + 2) → Option (Bool ⊕ Fin g) × Move)) :=
  match control.2 with
  | .inl s =>
      match F.next s seen response with
      | some (s', a) => some (resumeCode c d (control.1, .inl s'), a)
      | none => some (resumeCode c d (control.1, .inr (start control.1 s)),
          fun i => (seen i, .stay))
  | .inr s =>
      (G.next s seen response).map fun (s', a) => (resumeCode c d (control.1, .inr s'), a)

/-- Sequentially run two routines with matching tape interfaces. The dispatch
selects the second start state using the retained candidate and the stopped
first control. -/
abbrev bussControlCompose (F : BussRoutine g t c) (G : BussRoutine g t d)
    (start : Option Bool → Fin c → Fin d) : HolzerLogtimeMachine where
  control := Fintype.card (ResumeStates c d)
  alphabet := g
  tapes := t
  start := fun candidate => resumeCode c d (candidate, .inl (F.start candidate))
  accept := fun s =>
    match ((resumeCode c d).symm s).2 with
    | .inl _ => false
    | .inr q => G.accept q
  query := fun s =>
    match ((resumeCode c d).symm s).2 with
    | .inl q => F.query q
    | .inr q => G.query q
  next := fun s seen response => resumeTable F G start ((resumeCode c d).symm s) seen response

/-- Embed a first-stage configuration with the original candidate. -/
def bussControlComposeLeft (F : BussRoutine g t c) (G : BussRoutine g t d)
    (start : Option Bool → Fin c → Fin d) (candidate : Option Bool)
    (z : HolzerLogtimeConfig F.toMachine) : HolzerLogtimeConfig (bussControlCompose F G start) :=
  ⟨resumeCode c d (candidate, .inl z.state), z.head, z.cells⟩

/-- Embed a second-stage configuration with the original candidate. -/
def bussControlComposeRight (F : BussRoutine g t c) (G : BussRoutine g t d)
    (start : Option Bool → Fin c → Fin d) (candidate : Option Bool)
    (z : HolzerLogtimeConfig G.toMachine) : HolzerLogtimeConfig (bussControlCompose F G start) :=
  ⟨resumeCode c d (candidate, .inr z.state), z.head, z.cells⟩

/-- Retrieve a second-stage control value from the composed control. -/
def bussControlComposeRightState (F : BussRoutine g t c) (G : BussRoutine g t d)
    (start : Option Bool → Fin c → Fin d) (s : Fin (bussControlCompose F G start).control) :
    Option (Fin d) :=
  match ((resumeCode c d).symm s).2 with
  | .inl _ => none
  | .inr r => some r

/-- The second-stage embedding keeps the local routine's state. -/
theorem bussControlComposeRightState_config (F : BussRoutine g t c) (G : BussRoutine g t d)
    (start : Option Bool → Fin c → Fin d) (candidate : Option Bool)
    (z : HolzerLogtimeConfig G.toMachine) :
    bussControlComposeRightState F G start (bussControlComposeRight F G start candidate z).state =
      some z.state := by
  simp [bussControlComposeRightState, bussControlComposeRight]

/-- Change control at dispatch while retaining the stopped configuration's
tapes and heads. -/
def bussControlRestart {F : BussRoutine g t c} (G : BussRoutine g t d)
    (start : Option Bool → Fin c → Fin d) (candidate : Option Bool)
    (z : HolzerLogtimeConfig F.toMachine) : HolzerLogtimeConfig G.toMachine :=
  ⟨start candidate z.state, z.head, z.cells⟩

/-- The composite takes its acceptance bit from the second control after
dispatch. -/
theorem bussControlComposeRight_accept (F : BussRoutine g t c) (G : BussRoutine g t d)
    (start : Option Bool → Fin c → Fin d) (candidate : Option Bool)
    (z : HolzerLogtimeConfig G.toMachine) :
    (bussControlCompose F G start).accept (bussControlComposeRight F G start candidate z).state =
      G.accept z.state := by
  change (match ((resumeCode c d).symm (resumeCode c d (candidate, .inr z.state))).2 with
    | .inl _ => false
    | .inr q => G.accept q) = _
  rewrite [Equiv.symm_apply_apply]
  rfl

private theorem controlLeft_action (F : BussRoutine g t c) (G : BussRoutine g t d)
    (start : Option Bool → Fin c → Fin d) (w : List Bool) (candidate : Option Bool) (time : ℕ)
    (z : HolzerLogtimeConfig F.toMachine) :
    holzerLogtimeAction (bussControlCompose F G start) w time
        (bussControlComposeLeft F G start candidate z) =
      match holzerLogtimeAction F.toMachine w time z with
      | some (s, a) => some (resumeCode c d (candidate, .inl s), a)
      | none => some (resumeCode c d (candidate, .inr (start candidate z.state)),
          fun i => (z.cells i (z.head i), .stay)) := by
  simp only [holzerLogtimeAction, bussControlCompose, bussControlComposeLeft, Equiv.symm_apply_apply,
    resumeTable, BussRoutine.toMachine]
  cases F.next z.state (fun i => z.cells i (z.head i))
      (if F.query z.state then some w[holzerLogtimeAddress time (z.cells 0)]? else none) with
  | none => rfl
  | some instruction =>
      cases instruction
      rfl

private theorem controlRight_action (F : BussRoutine g t c) (G : BussRoutine g t d)
    (start : Option Bool → Fin c → Fin d) (w : List Bool) (candidate : Option Bool) (time : ℕ)
    (z : HolzerLogtimeConfig G.toMachine) :
    holzerLogtimeAction (bussControlCompose F G start) w time
        (bussControlComposeRight F G start candidate z) =
      (holzerLogtimeAction G.toMachine w time z).map
        (fun (s, a) => (resumeCode c d (candidate, .inr s), a)) := by
  simp only [holzerLogtimeAction, bussControlCompose, bussControlComposeRight, Equiv.symm_apply_apply,
    resumeTable, BussRoutine.toMachine]

/-- A second-stage configuration with no local action is blocked in the
composed machine at the same absolute time. -/
theorem bussControlComposeRight_blocked (F : BussRoutine g t c) (G : BussRoutine g t d)
    (start : Option Bool → Fin c → Fin d) (w : List Bool) (candidate : Option Bool) (time : ℕ)
    (z : HolzerLogtimeConfig G.toMachine)
    (h : holzerLogtimeAction G.toMachine w time z = none) :
    holzerLogtimeAction (bussControlCompose F G start) w time
        (bussControlComposeRight F G start candidate z) = none := by
  rewrite [controlRight_action, h]
  rfl

private theorem controlLeft_step (F : BussRoutine g t c) (G : BussRoutine g t d)
    (start : Option Bool → Fin c → Fin d) (w : List Bool) (candidate : Option Bool) (time : ℕ)
    (z z' : HolzerLogtimeConfig F.toMachine) (h : bussStep F.toMachine w time z = some z') :
    bussStep (bussControlCompose F G start) w time (bussControlComposeLeft F G start candidate z) =
      some (bussControlComposeLeft F G start candidate z') := by
  cases ha : holzerLogtimeAction F.toMachine w time z with
  | none => simp [bussStep, ha] at h
  | some instruction =>
      obtain ⟨s, a⟩ := instruction
      have hz : bussWrite F.toMachine s a z = z' := by
        simpa only [bussStep, ha, Option.map_some, Option.some.injEq] using h
      subst z'
      rewrite [bussStep, controlLeft_action, ha]
      rfl

private theorem controlRight_step (F : BussRoutine g t c) (G : BussRoutine g t d)
    (start : Option Bool → Fin c → Fin d) (w : List Bool) (candidate : Option Bool) (time : ℕ)
    (z : HolzerLogtimeConfig G.toMachine) :
    bussStep (bussControlCompose F G start) w time (bussControlComposeRight F G start candidate z) =
      (bussStep G.toMachine w time z).map (bussControlComposeRight F G start candidate) := by
  simp only [bussStep, controlRight_action]
  cases holzerLogtimeAction G.toMachine w time z with
  | none => rfl
  | some instruction =>
      cases instruction
      rfl

private theorem controlDispatch_step (F : BussRoutine g t c) (G : BussRoutine g t d)
    (start : Option Bool → Fin c → Fin d) (w : List Bool) (candidate : Option Bool) (time : ℕ)
    (z : HolzerLogtimeConfig F.toMachine) (h : holzerLogtimeAction F.toMachine w time z = none) :
    bussStep (bussControlCompose F G start) w time (bussControlComposeLeft F G start candidate z) =
      some (bussControlComposeRight F G start candidate (bussControlRestart G start candidate z)) := by
  rewrite [bussStep, controlLeft_action, h]
  have hc : (fun i => Function.update (z.cells i) (z.head i) (z.cells i (z.head i))) = z.cells := by
    funext i
    exact Function.update_eq_self _ _
  exact congrArg (fun cells => some (⟨resumeCode c d (candidate, .inr (start candidate z.state)),
    z.head, cells⟩ : HolzerLogtimeConfig (bussControlCompose F G start))) hc

private theorem controlLeft_continue (F : BussRoutine g t c) (G : BussRoutine g t d)
    (start : Option Bool → Fin c → Fin d) (w : List Bool) (candidate : Option Bool)
    (offset : ℕ) (initial : HolzerLogtimeConfig F.toMachine) (steps : ℕ)
    (z : HolzerLogtimeConfig F.toMachine)
    (h : bussContinue F.toMachine w offset (some initial) steps = some z) :
    bussContinue (bussControlCompose F G start) w offset
        (some (bussControlComposeLeft F G start candidate initial)) steps =
      some (bussControlComposeLeft F G start candidate z) := by
  induction steps generalizing z with
  | zero =>
      change some initial = some z at h
      obtain rfl := Option.some.inj h
      rfl
  | succ steps ih =>
      rw [bussContinue] at h ⊢
      cases hp : bussContinue F.toMachine w offset (some initial) steps with
      | none => simp [hp] at h
      | some p =>
          have hs : bussStep F.toMachine w (offset + steps) p = some z := by
            simpa only [hp, Option.bind_some] using h
          rw [ih p hp, Option.bind_some]
          exact controlLeft_step F G start w candidate (offset + steps) p z hs

private theorem controlRight_continue (F : BussRoutine g t c) (G : BussRoutine g t d)
    (start : Option Bool → Fin c → Fin d) (w : List Bool) (candidate : Option Bool)
    (offset : ℕ) (initial : Option (HolzerLogtimeConfig G.toMachine)) (steps : ℕ) :
    bussContinue (bussControlCompose F G start) w offset
        (initial.map (bussControlComposeRight F G start candidate)) steps =
      (bussContinue G.toMachine w offset initial steps).map
        (bussControlComposeRight F G start candidate) := by
  induction steps with
  | zero => rfl
  | succ steps ih =>
      simp only [bussContinue, ih]
      cases bussContinue G.toMachine w offset initial steps with
      | none => rfl
      | some p => exact controlRight_step F G start w candidate (offset + steps) p

private theorem controlContinue_append (M : HolzerLogtimeMachine) (w : List Bool) (offset : ℕ)
    (initial : Option (HolzerLogtimeConfig M)) (a b : ℕ) :
    bussContinue M w offset initial (a + b) =
      bussContinue M w (offset + a) (bussContinue M w offset initial a) b := by
  induction b with
  | zero => rfl
  | succ b ih =>
      change (bussContinue M w offset initial (a + b)).bind (bussStep M w (offset + (a + b))) =
        (bussContinue M w (offset + a) (bussContinue M w offset initial a) b).bind
          (bussStep M w (offset + a + b))
      rw [ih, Nat.add_assoc]

/-- Starting with any first-stage configuration, the exact continuation
consists of the first execution, one stationary dispatch, and the second
execution beginning at the absolute time after dispatch. -/
theorem bussControlCompose_continue (F : BussRoutine g t c) (G : BussRoutine g t d)
    (start : Option Bool → Fin c → Fin d) (w : List Bool) (candidate : Option Bool)
    (offset firstSteps secondSteps : ℕ) (initial z : HolzerLogtimeConfig F.toMachine)
    (v : HolzerLogtimeConfig G.toMachine)
    (hfirst : bussContinue F.toMachine w offset (some initial) firstSteps = some z)
    (hblock : holzerLogtimeAction F.toMachine w (offset + firstSteps) z = none)
    (hsecond : bussContinue G.toMachine w (offset + firstSteps + 1)
      (some (bussControlRestart G start candidate z)) secondSteps = some v) :
    bussContinue (bussControlCompose F G start) w offset
        (some (bussControlComposeLeft F G start candidate initial))
        (firstSteps + 1 + secondSteps) =
      some (bussControlComposeRight F G start candidate v) := by
  have hprefix := controlLeft_continue F G start w candidate offset initial firstSteps z hfirst
  have hdispatch := controlDispatch_step F G start w candidate (offset + firstSteps) z hblock
  rw [controlContinue_append]
  rw [bussContinue, hprefix, Option.bind_some, hdispatch, ← Nat.add_assoc]
  change bussContinue (bussControlCompose F G start) w (offset + firstSteps + 1)
    ((some (bussControlRestart G start candidate z)).map
      (bussControlComposeRight F G start candidate)) secondSteps = _
  rewrite [controlRight_continue, hsecond]
  rfl

/-- From the standard input configuration, the composite reaches the
second routine's final configuration in exactly the stated steps. -/
theorem bussControlCompose_run (F : BussRoutine g t c) (G : BussRoutine g t d)
    (start : Option Bool → Fin c → Fin d) (w address : List Bool) (candidate : Option Bool)
    (firstSteps secondSteps : ℕ) (z : HolzerLogtimeConfig F.toMachine)
    (v : HolzerLogtimeConfig G.toMachine)
    (hfirst : holzerLogtimeRun F.toMachine w address candidate firstSteps = some z)
    (hblock : holzerLogtimeAction F.toMachine w firstSteps z = none)
    (hsecond : bussContinue G.toMachine w (firstSteps + 1)
      (some (bussControlRestart G start candidate z)) secondSteps = some v) :
    holzerLogtimeRun (bussControlCompose F G start) w address candidate
        (firstSteps + 1 + secondSteps) = some (bussControlComposeRight F G start candidate v) := by
  have hfirstRun := bussRun_append F.toMachine w address candidate 0 firstSteps
  rw [Nat.zero_add] at hfirstRun
  have h := bussControlCompose_continue F G start w candidate 0 firstSteps secondSteps
    (holzerLogtimeInitial F.toMachine address candidate) z v (hfirstRun.symm.trans hfirst)
    (by simpa only [Nat.zero_add] using hblock)
    (by simpa only [Nat.zero_add] using hsecond)
  have hrun := bussRun_append (bussControlCompose F G start) w address candidate 0
    (firstSteps + 1 + secondSteps)
  rw [Nat.zero_add] at hrun
  exact hrun.trans h


end

end Agafonov.Closing.Holzer2
