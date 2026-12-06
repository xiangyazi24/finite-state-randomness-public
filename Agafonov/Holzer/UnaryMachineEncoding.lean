module
public import Agafonov.Holzer.UnaryDiag
public import Agafonov.Holzer.Machine
public import Mathlib.Logic.Equiv.Defs
@[expose] public section

namespace Agafonov.Holzer.Diag

open Agafonov.Holzer
open Agafonov.Holzer.Sim

/-- The distinguished zero state exists because a machine has a start state. -/
def zeroState {k q : ℕ}
    (M : HolzerMachine (Fin 1) k q) : Fin q :=
  ⟨0, by have h := M.start.isLt; omega⟩

/-- Relabeling exchanges the designated start state and state zero. -/
def stateRelabel {k q : ℕ}
    (M : HolzerMachine (Fin 1) k q) : Fin q ≃ Fin q :=
  Equiv.swap M.start (zeroState M)

/-- The three numerical move codes, in left/stay/right order. -/
def encodeDir : HolzerDir → Fin 3
  | .left => ⟨0, by omega⟩
  | .stay => ⟨1, by omega⟩
  | .right => ⟨2, by omega⟩

/-- Decode a numerical move code. -/
def decodeDir (m : Fin 3) : HolzerDir :=
  if m.val = 0 then .left else if m.val = 1 then .stay else .right

/-- The letter code is one because the alphabet has exactly one symbol. -/
def encodeView {k : ℕ} (v : HolzerView (Fin 1) k) : Fin k → Fin 3 :=
  fun i =>
    match v i with
    | .left => 0
    | .letter _ => 1
    | .right => 2

/-- Decode the three table view symbols into the unary tape alphabet. -/
def decodeView {k : ℕ} (v : Fin k → Fin 3) : HolzerView (Fin 1) k :=
  fun i =>
    if (v i).val = 0 then .left
    else if (v i).val = 1 then .letter 0
    else .right

open Classical in
/-- Select the unique effective action when one exists. -/
noncomputable def enabledAction {k q : ℕ}
    (M : HolzerMachine (Fin 1) k q)
    (_hd : HolzerDeterministic M.instruction)
    (s : Fin q) (v : HolzerView (Fin 1) k) :
    Option (HolzerAction k q) :=
  if h : ∃ a, HolzerEnabled M.instruction s v a then
    some (Classical.choose h)
  else none

/-- Determinism makes the chosen enabled action equivalent to any enabled action. -/
theorem enabledAction_some_iff {k q : ℕ}
    (M : HolzerMachine (Fin 1) k q)
    (hd : HolzerDeterministic M.instruction)
    (s : Fin q) (v : HolzerView (Fin 1) k)
    (a : HolzerAction k q) :
    enabledAction M hd s v = some a ↔ HolzerEnabled M.instruction s v a := by
  classical
  unfold enabledAction
  by_cases h : ∃ b, HolzerEnabled M.instruction s v b
  · simp only [dite_eq_left h, Option.some.injEq]
    constructor
    · intro heq
      subst a
      exact Classical.choose_spec h
    · intro ha
      exact hd s v (Classical.choose h) a (Classical.choose_spec h) ha
  · simp only [dite_eq_right h]
    constructor
    · intro heq
      cases heq
    · intro ha
      exact (h ⟨a, ha⟩).elim

/-- The deterministic machine represented as a numerical table. -/
noncomputable def tabOf {k q : ℕ}
    (M : HolzerMachine (Fin 1) k q)
    (hd : HolzerDeterministic M.instruction) : Sim.Tab k where
  q := q
  act := fun s v =>
    if hs : s < q then
      match enabledAction M hd ((stateRelabel M).symm ⟨s, hs⟩)
          (decodeView v) with
      | none => none
      | some a =>
          some ((stateRelabel M a.1).val, fun i => encodeDir (a.2 i))
    else none
  fin := fun s =>
    if hs : s < q then
      decide ((stateRelabel M).symm ⟨s, hs⟩ ∈ M.final)
    else false

/-- The numerical table has a nonempty state set, closed transitions, and no
actions outside its state range (Holzer, 2002, §2). -/
theorem tabOf_ok {k q : ℕ}
    (M : HolzerMachine (Fin 1) k q)
    (hd : HolzerDeterministic M.instruction) :
    TabOk (tabOf M hd) := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · show 0 < q
    exact lt_of_le_of_lt (Nat.zero_le _) M.start.isLt
  · intro s v s' m hact
    by_cases hs : s < q
    · simp only [tabOf, dite_eq_left hs] at hact
      cases he : enabledAction M hd
          ((stateRelabel M).symm ⟨s, hs⟩) (decodeView v) with
      | none =>
          simp [he] at hact
      | some a =>
          simp only [he, Option.some.injEq, Prod.mk.injEq] at hact
          have hdest : (stateRelabel M a.1).val = s' := hact.1
          rw [← hdest]
          exact (stateRelabel M a.1).isLt
    · simp [tabOf, hs] at hact
  · intro s hs v
    have hs' : ¬ s < q := not_lt_of_ge hs
    simp [tabOf, hs']

/-- The converse machine starts at zero, accepts exactly the table's final
states, and uses a singleton raw instruction whenever the table has an action. -/
noncomputable def machineOf {k : ℕ}
    (t : Sim.Tab k) (ht : TabOk t) : HolzerMachine (Fin 1) k t.q where
  start := ⟨0, ht.1⟩
  final := Finset.univ.filter (fun s => t.fin s.val = true)
  instruction := fun s v =>
    match t.act s.val (encodeView v) with
    | none => ∅
    | some (s', m) =>
        if hs : s' < t.q then
          { (⟨s', hs⟩, fun i => decodeDir (m i)) }
        else ∅

/-- A singleton raw instruction has at most one enabled action; the legality
filter can only remove that action (Holzer, 2002, §2). -/
theorem machineOf_det {k : ℕ}
    (t : Sim.Tab k) (ht : TabOk t) :
    HolzerDeterministic (machineOf t ht).instruction := by
  classical
  intro s v a b ha hb
  change a ∈ (machineOf t ht).instruction s v ∧
      HolzerLegal v a.2 at ha
  change b ∈ (machineOf t ht).instruction s v ∧
      HolzerLegal v b.2 at hb
  rcases ha with ⟨ha, _⟩
  rcases hb with ⟨hb, _⟩
  cases hact : t.act s.val (encodeView v) with
  | none =>
      simp [machineOf, hact] at ha
  | some act =>
      have hdest : act.1 < t.q :=
        ht.2.1 s.val (encodeView v) act.1 act.2 hact
      simp [machineOf, hact, hdest] at ha hb
      exact ha.trans hb.symm

end Agafonov.Holzer.Diag
