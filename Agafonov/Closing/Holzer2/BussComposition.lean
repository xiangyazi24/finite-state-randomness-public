module
public import Agafonov.Holzer.LogtimeAccessibility
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sum
@[expose] public section

/-!
# Sequential composition of Buss routines

Buss (1987), Sections 2–3. Two finite-control routines with a common
tape interface can share the tapes. The dispatch changes only control
and preserves the candidate output symbol. The second routine queries
using the time of the composed execution.
-/

namespace Agafonov.Closing.Holzer2

open Agafonov.Holzer
open Agafonov.Holzer.Logspace

/-- State, head positions, and tape contents determine a configuration. -/
theorem bussConfig_eq {M : HolzerLogtimeMachine} {a b : HolzerLogtimeConfig M}
    (hs : a.state = b.state) (hh : a.head = b.head) (hc : a.cells = b.cells) : a = b := by
  cases a
  cases b
  cases hs
  cases hh
  cases hc
  rfl

/-- The alphabet and the additional tape count are parameters, so
routines with the same interface can share the same physical tapes. -/
structure BussRoutine (g t c : ℕ) where
  start : Option Bool → Fin c
  accept : Fin c → Bool
  query : Fin c → Bool
  next : Fin c → (Fin (t + 2) → Option (Bool ⊕ Fin g)) →
    Option (Option Bool) →
    Option (Fin c × (Fin (t + 2) → Option (Bool ⊕ Fin g) × Move))

/-- Interpret a typed routine in the frozen machine model. -/
abbrev BussRoutine.toMachine {g t c : ℕ} (F : BussRoutine g t c) : HolzerLogtimeMachine :=
  ⟨c, g, t, F.start, F.accept, F.query, F.next⟩

/-- Recover the typed interface of an existing Buss machine. -/
def BussRoutine.ofMachine (M : HolzerLogtimeMachine) :
    BussRoutine M.alphabet M.tapes M.control :=
  ⟨M.start, M.accept, M.query, M.next⟩

/-- Interpreting the typed interface recovers the original machine. -/
@[simp] theorem BussRoutine.toMachine_ofMachine (M : HolzerLogtimeMachine) :
    (BussRoutine.ofMachine M).toMachine = M := by
  cases M
  rfl

/-- Apply an elementary action to the head positions and scanned
cells exactly as in the frozen run evaluator. -/
def bussWrite (M : HolzerLogtimeMachine) (s : Fin M.control)
    (a : Fin (M.tapes + 2) → Option (Bool ⊕ Fin M.alphabet) × Move)
    (c : HolzerLogtimeConfig M) : HolzerLogtimeConfig M :=
  ⟨s, fun i => (a i).2.apply (c.head i),
    fun i => Function.update (c.cells i) (c.head i) (a i).1⟩

/-- Take one local transition at a prescribed absolute time. -/
def bussStep (M : HolzerLogtimeMachine) (w : List Bool) (time : ℕ)
    (c : HolzerLogtimeConfig M) : Option (HolzerLogtimeConfig M) :=
  (holzerLogtimeAction M w time c).map fun (s, a) => bussWrite M s a c

/-- Continue from a supplied configuration, keeping the absolute time
offset in the random-access address evaluator. -/
def bussContinue (M : HolzerLogtimeMachine) (w : List Bool) (offset : ℕ)
    (initial : Option (HolzerLogtimeConfig M)) : ℕ → Option (HolzerLogtimeConfig M)
  | 0 => initial
  | s + 1 => (bussContinue M w offset initial s).bind (bussStep M w (offset + s))

/-- Isolate the first action while advancing the absolute time offset. -/
theorem bussContinue_first (M : HolzerLogtimeMachine) (w : List Bool) (time : ℕ)
    (initial : Option (HolzerLogtimeConfig M)) (steps : ℕ) :
    bussContinue M w time initial (steps + 1) =
      bussContinue M w (time + 1) (initial.bind (bussStep M w time)) steps := by
  induction steps with
  | zero => rfl
  | succ n ih =>
      change (bussContinue M w time initial (n + 1)).bind (bussStep M w (time + (n + 1))) =
        (bussContinue M w (time + 1) (initial.bind (bussStep M w time)) n).bind
          (bussStep M w (time + 1 + n))
      rw [ih, show time + (n + 1) = time + 1 + n by omega]

/-- One evaluator iteration executes the local action and advances time. -/
theorem bussRun_succ (M : HolzerLogtimeMachine) (w address : List Bool)
    (candidate : Option Bool) (t : ℕ) :
    holzerLogtimeRun M w address candidate (t + 1) =
      (holzerLogtimeRun M w address candidate t).bind (bussStep M w t) :=
  rfl

/-- Split the frozen evaluator into an initial run and an
absolute-time continuation. -/
theorem bussRun_append (M : HolzerLogtimeMachine) (w address : List Bool)
    (candidate : Option Bool) (t s : ℕ) :
    holzerLogtimeRun M w address candidate (t + s) =
      bussContinue M w t (holzerLogtimeRun M w address candidate t) s := by
  induction s with
  | zero => rfl
  | succ s ih =>
      rewrite [Nat.add_succ, bussRun_succ, ih]
      rfl

noncomputable section

variable {g t c d : ℕ}

abbrev ComposeStates (c d : ℕ) := Option Bool × (Fin c ⊕ Fin d)

def composeCode (c d : ℕ) :
    ComposeStates c d ≃ Fin (Fintype.card (ComposeStates c d)) :=
  Fintype.equivFin _

def composeTable (F : BussRoutine g t c) (G : BussRoutine g t d)
    (z : ComposeStates c d) (seen : Fin (t + 2) → Option (Bool ⊕ Fin g))
    (response : Option (Option Bool)) :
    Option (Fin (Fintype.card (ComposeStates c d)) ×
      (Fin (t + 2) → Option (Bool ⊕ Fin g) × Move)) :=
  match z.2 with
  | .inl s =>
      match F.next s seen response with
      | some (s', a) => some (composeCode c d (z.1, .inl s'), a)
      | none => some (composeCode c d (z.1, .inr (G.start z.1)), fun i => (seen i, .stay))
  | .inr s =>
      (G.next s seen response).map fun (s', a) => (composeCode c d (z.1, .inr s'), a)

/-- Execute F until it has no action, take one stationary dispatch
step, and then execute G with the original candidate in finite control. -/
abbrev bussCompose (F : BussRoutine g t c) (G : BussRoutine g t d) : HolzerLogtimeMachine where
  control := Fintype.card (ComposeStates c d)
  alphabet := g
  tapes := t
  start := fun candidate => composeCode c d (candidate, .inl (F.start candidate))
  accept := fun s =>
    match ((composeCode c d).symm s).2 with
    | .inl _ => false
    | .inr q => G.accept q
  query := fun s =>
    match ((composeCode c d).symm s).2 with
    | .inl q => F.query q
    | .inr q => G.query q
  next := fun s seen response => composeTable F G ((composeCode c d).symm s) seen response

/-- Enter F's part of the composed control, with the same heads and tapes. -/
def bussComposeLeft (F : BussRoutine g t c) (G : BussRoutine g t d)
    (candidate : Option Bool) (z : HolzerLogtimeConfig F.toMachine) :
    HolzerLogtimeConfig (bussCompose F G) :=
  ⟨composeCode c d (candidate, .inl z.state), z.head, z.cells⟩

/-- Enter G's part of the composed control, with the same heads and tapes. -/
def bussComposeRight (F : BussRoutine g t c) (G : BussRoutine g t d)
    (candidate : Option Bool) (z : HolzerLogtimeConfig G.toMachine) :
    HolzerLogtimeConfig (bussCompose F G) :=
  ⟨composeCode c d (candidate, .inr z.state), z.head, z.cells⟩

/-- Read the stopped control of the second routine from a composed state. -/
def bussComposeRightState (F : BussRoutine g t c) (G : BussRoutine g t d)
    (s : Fin (bussCompose F G).control) : Option (Fin d) :=
  match ((composeCode c d).symm s).2 with
  | .inl _ => none
  | .inr r => some r

/-- An embedded second-stage state retains its local control value. -/
theorem bussComposeRightState_config (F : BussRoutine g t c) (G : BussRoutine g t d)
    (candidate : Option Bool) (z : HolzerLogtimeConfig G.toMachine) :
    bussComposeRightState F G (bussComposeRight F G candidate z).state = some z.state := by
  simp [bussComposeRightState, bussComposeRight]

/-- Enter the second routine at its start state on the carried tape
contents and head positions. -/
def bussRestart {F : BussRoutine g t c} (G : BussRoutine g t d)
    (candidate : Option Bool) (z : HolzerLogtimeConfig F.toMachine) :
    HolzerLogtimeConfig G.toMachine :=
  ⟨G.start candidate, z.head, z.cells⟩

/-- The composed right control preserves the continuation's acceptance bit. -/
theorem bussComposeRight_accept (F : BussRoutine g t c) (G : BussRoutine g t d)
    (candidate : Option Bool) (z : HolzerLogtimeConfig G.toMachine) :
    (bussCompose F G).accept (bussComposeRight F G candidate z).state = G.accept z.state := by
  simp only [bussCompose, bussComposeRight, Equiv.symm_apply_apply]

private theorem bussComposeLeft_action (F : BussRoutine g t c) (G : BussRoutine g t d)
    (w : List Bool) (candidate : Option Bool) (time : ℕ)
    (z : HolzerLogtimeConfig F.toMachine) :
    holzerLogtimeAction (bussCompose F G) w time (bussComposeLeft F G candidate z) =
      match holzerLogtimeAction F.toMachine w time z with
      | some (s, a) => some (composeCode c d (candidate, .inl s), a)
      | none => some (composeCode c d (candidate, .inr (G.start candidate)),
          fun i => (z.cells i (z.head i), .stay)) := by
  simp only [holzerLogtimeAction, bussCompose, bussComposeLeft, Equiv.symm_apply_apply,
    composeTable, BussRoutine.toMachine]
  cases F.next z.state (fun i => z.cells i (z.head i))
      (if F.query z.state then some w[holzerLogtimeAddress time (z.cells 0)]? else none) with
  | none => rfl
  | some instruction =>
      cases instruction
      rfl

private theorem bussComposeRight_action (F : BussRoutine g t c) (G : BussRoutine g t d)
    (w : List Bool) (candidate : Option Bool) (time : ℕ)
    (z : HolzerLogtimeConfig G.toMachine) :
    holzerLogtimeAction (bussCompose F G) w time (bussComposeRight F G candidate z) =
      (holzerLogtimeAction G.toMachine w time z).map
        (fun (s, a) => (composeCode c d (candidate, .inr s), a)) := by
  simp only [holzerLogtimeAction, bussCompose, bussComposeRight, Equiv.symm_apply_apply,
    composeTable, BussRoutine.toMachine]

/-- A blocked second routine is blocked in the composed machine. -/
theorem bussComposeRight_blocked (F : BussRoutine g t c) (G : BussRoutine g t d)
    (w : List Bool) (candidate : Option Bool) (time : ℕ)
    (z : HolzerLogtimeConfig G.toMachine)
    (h : holzerLogtimeAction G.toMachine w time z = none) :
    holzerLogtimeAction (bussCompose F G) w time (bussComposeRight F G candidate z) =
      none := by
  rewrite [bussComposeRight_action, h]
  rfl

private theorem bussComposeLeft_step (F : BussRoutine g t c) (G : BussRoutine g t d)
    (w : List Bool) (candidate : Option Bool) (time : ℕ)
    (z z' : HolzerLogtimeConfig F.toMachine)
    (h : bussStep F.toMachine w time z = some z') :
    bussStep (bussCompose F G) w time (bussComposeLeft F G candidate z) =
      some (bussComposeLeft F G candidate z') := by
  cases ha : holzerLogtimeAction F.toMachine w time z with
  | none => simp [bussStep, ha] at h
  | some inst =>
      obtain ⟨s, a⟩ := inst
      have hz : bussWrite F.toMachine s a z = z' := by
        simpa only [bussStep, ha, Option.map_some, Option.some.injEq] using h
      subst z'
      rewrite [bussStep, bussComposeLeft_action, ha]
      rfl

private theorem bussComposeRight_step (F : BussRoutine g t c) (G : BussRoutine g t d)
    (w : List Bool) (candidate : Option Bool) (time : ℕ)
    (z : HolzerLogtimeConfig G.toMachine) :
    bussStep (bussCompose F G) w time (bussComposeRight F G candidate z) =
      (bussStep G.toMachine w time z).map (bussComposeRight F G candidate) := by
  simp only [bussStep, bussComposeRight_action]
  cases holzerLogtimeAction G.toMachine w time z with
  | none => rfl
  | some inst => cases inst; rfl

private theorem bussCompose_dispatch_step (F : BussRoutine g t c) (G : BussRoutine g t d)
    (w : List Bool) (candidate : Option Bool) (time : ℕ)
    (z : HolzerLogtimeConfig F.toMachine)
    (h : holzerLogtimeAction F.toMachine w time z = none) :
    bussStep (bussCompose F G) w time (bussComposeLeft F G candidate z) =
      some (bussComposeRight F G candidate (bussRestart G candidate z)) := by
  rw [bussStep, bussComposeLeft_action, h]
  have hc : (fun i => Function.update (z.cells i) (z.head i) (z.cells i (z.head i))) = z.cells := by
    funext i
    exact Function.update_eq_self _ _
  change some (⟨composeCode c d (candidate, .inr (G.start candidate)), z.head,
      fun i => Function.update (z.cells i) (z.head i) (z.cells i (z.head i))⟩ :
      HolzerLogtimeConfig (bussCompose F G)) =
    some (bussComposeRight F G candidate (bussRestart G candidate z))
  exact congrArg (fun cells => some (⟨composeCode c d (candidate, .inr (G.start candidate)),
    z.head, cells⟩ : HolzerLogtimeConfig (bussCompose F G))) hc

/-- Every prefix of F is an identical prefix of the composite, with
the candidate retained alongside F's state. -/
theorem bussComposeLeft_run (F : BussRoutine g t c) (G : BussRoutine g t d)
    (w address : List Bool) (candidate : Option Bool) (time : ℕ)
    (z : HolzerLogtimeConfig F.toMachine)
    (h : holzerLogtimeRun F.toMachine w address candidate time = some z) :
    holzerLogtimeRun (bussCompose F G) w address candidate time =
      some (bussComposeLeft F G candidate z) := by
  induction time generalizing z with
  | zero =>
      change some (holzerLogtimeInitial F.toMachine address candidate) = some z at h
      obtain rfl := Option.some.inj h
      rfl
  | succ time ih =>
      rw [bussRun_succ] at h ⊢
      cases hp : holzerLogtimeRun F.toMachine w address candidate time with
      | none => simp [hp] at h
      | some p =>
          have hs : bussStep F.toMachine w time p = some z := by
            simpa only [hp, Option.bind_some] using h
          rw [ih p hp, Option.bind_some]
          exact bussComposeLeft_step F G w candidate time p z hs

/-- The first stage's first blocked configuration is followed by
one dispatch to G, with all head positions and tape cells preserved. -/
theorem bussCompose_dispatch_run (F : BussRoutine g t c) (G : BussRoutine g t d)
    (w address : List Bool) (candidate : Option Bool) (time : ℕ)
    (z : HolzerLogtimeConfig F.toMachine)
    (hr : holzerLogtimeRun F.toMachine w address candidate time = some z)
    (hb : holzerLogtimeAction F.toMachine w time z = none) :
    holzerLogtimeRun (bussCompose F G) w address candidate (time + 1) =
      some (bussComposeRight F G candidate (bussRestart G candidate z)) := by
  rw [bussRun_succ, bussComposeLeft_run F G w address candidate time z hr, Option.bind_some]
  exact bussCompose_dispatch_step F G w candidate time z hb

/-- G's continuation and the composed continuation read the same
absolute-time random-access address at every step. -/
theorem bussComposeRight_continue (F : BussRoutine g t c) (G : BussRoutine g t d)
    (w : List Bool) (candidate : Option Bool) (offset : ℕ)
    (initial : Option (HolzerLogtimeConfig G.toMachine)) (steps : ℕ) :
    bussContinue (bussCompose F G) w offset (initial.map (bussComposeRight F G candidate))
        steps =
      (bussContinue G.toMachine w offset initial steps).map (bussComposeRight F G candidate) := by
  induction steps with
  | zero => rfl
  | succ steps ih =>
      simp only [bussContinue, ih]
      cases hp : bussContinue G.toMachine w offset initial steps with
      | none => rfl
      | some p => exact bussComposeRight_step F G w candidate (offset + steps) p

/-- Sequential execution has exactly the local steps of F, one
dispatch, and the local steps of G. The absolute time for G starts
after the dispatch, including the steps already spent by F. -/
theorem bussCompose_run (F : BussRoutine g t c) (G : BussRoutine g t d)
    (w address : List Bool) (candidate : Option Bool) (firstSteps secondSteps : ℕ)
    (z : HolzerLogtimeConfig F.toMachine) (v : HolzerLogtimeConfig G.toMachine)
    (hfirst : holzerLogtimeRun F.toMachine w address candidate firstSteps = some z)
    (hblock : holzerLogtimeAction F.toMachine w firstSteps z = none)
    (hsecond : bussContinue G.toMachine w (firstSteps + 1)
      (some (bussRestart G candidate z)) secondSteps = some v) :
    holzerLogtimeRun (bussCompose F G) w address candidate
        (firstSteps + 1 + secondSteps) =
      some (bussComposeRight F G candidate v) := by
  rw [bussRun_append, bussCompose_dispatch_run F G w address candidate firstSteps z hfirst hblock]
  change bussContinue (bussCompose F G) w (firstSteps + 1)
    ((some (bussRestart G candidate z)).map (bussComposeRight F G candidate))
      secondSteps = _
  rewrite [bussComposeRight_continue, hsecond]
  rfl


end

end Agafonov.Closing.Holzer2
