module
public import Agafonov.Closing.Holzer2.BussRulerMove
public import Agafonov.Closing.Holzer2.BussControlResume
@[expose] public section

/-!
# Successive head movements using a shared Buss ruler

Holzer (2002), Lemma 7, and Buss (1987), Sections 2–3.
A sequence of head movements uses the restored ruler after every
dispatch. All stages share the original tapes.
-/

namespace Agafonov.Closing.Holzer2

open Agafonov.Holzer Agafonov.Holzer.Logspace

noncomputable section

/-- A target tape, a fixed additional distance, and a direction. -/
abbrev BussRulerMoveSpec (t : ℕ) := Fin (t + 2) × ℕ × Move

variable {t : ℕ}

abbrev rulerMoveRoutine (m : BussRulerMoveSpec t) :
    BussRoutine 1 t (bussRulerMove m.2.1 m.1 m.2.2).control :=
  BussRoutine.ofMachine (bussRulerMove m.2.1 m.1 m.2.2)

def rulerMovesControl : List (BussRulerMoveSpec t) → ℕ
  | [] => 1
  | m :: ms =>
      Fintype.card (Option Bool × (Fin (bussRulerMove m.2.1 m.1 m.2.2).control ⊕
        Fin (rulerMovesControl ms)))

def rulerMovesRoutine (ms : List (BussRulerMoveSpec t)) : BussRoutine 1 t (rulerMovesControl ms) :=
  match ms with
  | [] =>
      { start := fun _ => (0 : Fin 1)
        accept := fun _ => true
        query := fun _ => false
        next := fun _ _ _ => none }
  | m :: ms =>
      let tail := rulerMovesRoutine ms
      BussRoutine.ofMachine
        (bussControlCompose (rulerMoveRoutine m) tail (fun candidate _ => tail.start candidate))

/-- Execute the given head movements in order, with one dispatch after
each movement into the next routine or the stopped terminal control. -/
abbrev bussRulerMoves (ms : List (BussRulerMoveSpec t)) : HolzerLogtimeMachine :=
  (rulerMovesRoutine ms).toMachine

def rulerMoveHeads (e : ℕ) (heads : Fin (t + 2) → ℕ) (m : BussRulerMoveSpec t) :
    Fin (t + 2) → ℕ :=
  Function.update heads m.1 (bussRulerMovePosition m.2.2 (e + m.2.1) (heads m.1))

/-- The resulting head positions after all the movements. Left moves
stop at the origin, as in the local machine model. -/
def bussRulerMovesHeads (e : ℕ) (ms : List (BussRulerMoveSpec t)) (heads : Fin (t + 2) → ℕ) :
    Fin (t + 2) → ℕ :=
  ms.foldl (rulerMoveHeads e) heads

/-- Movements targeting other tapes leave the ruler head unchanged. -/
theorem bussRulerMovesHeads_zero (e : ℕ) (ms : List (BussRulerMoveSpec t))
    (heads : Fin (t + 2) → ℕ) (htarget : ∀ m ∈ ms, m.1 ≠ 0) :
    bussRulerMovesHeads e ms heads 0 = heads 0 := by
  induction ms generalizing heads with
  | nil => rfl
  | cons m ms ih =>
      change bussRulerMovesHeads e ms (rulerMoveHeads e heads m) 0 = heads 0
      rw [ih (rulerMoveHeads e heads m) (fun p hp => htarget p (List.mem_cons_of_mem m hp))]
      exact Function.update_of_ne (Ne.symm (htarget m List.mem_cons_self)) _ _

/-- For a leftward schedule, each tape moves back by the sum of the
requested distances for that tape, saturating at the origin. -/
theorem bussRulerMovesHeads_left (e : ℕ) (ms : List (Fin (t + 2) × ℕ))
    (heads : Fin (t + 2) → ℕ) (i : Fin (t + 2)) :
    bussRulerMovesHeads e (ms.map fun m => (m.1, m.2, Move.left)) heads i =
      heads i - (ms.map (fun m => if m.1 = i then e + m.2 else 0)).sum := by
  induction ms generalizing heads with
  | nil => simp [bussRulerMovesHeads]
  | cons m ms ih =>
      let v : BussRulerMoveSpec t := (m.1, m.2, Move.left)
      change bussRulerMovesHeads e (ms.map fun a => (a.1, a.2, Move.left))
        (rulerMoveHeads e heads v) i = _
      rw [ih]
      by_cases h : m.1 = i
      · subst i
        simp [rulerMoveHeads, v, bussRulerMovePosition, Nat.sub_sub]
      · simp [rulerMoveHeads, v, h, Ne.symm h]

/-- The number of local actions, including dispatches, of the sequence. -/
def bussRulerMovesSteps (e : ℕ) (ms : List (BussRulerMoveSpec t)) : ℕ :=
  (ms.map (fun m => 2 * e + m.2.1 + 6)).sum

/-- Start the movement sequence on the supplied head positions and cells. -/
def bussRulerMovesEntry (ms : List (BussRulerMoveSpec t)) (candidate : Option Bool)
    (heads : Fin (t + 2) → ℕ) (cells : Fin (t + 2) → ℕ → Option (Bool ⊕ Fin 1)) :
    HolzerLogtimeConfig (bussRulerMoves ms) :=
  ⟨(bussRulerMoves ms).start candidate, heads, cells⟩

/-- With the length ruler on tape zero, each stage moves its selected
head by the ruler exponent plus the fixed allowance. The whole sequence
takes the stated number of steps and leaves all cells unchanged. -/
theorem bussRulerMoves_run (ms : List (BussRulerMoveSpec t)) (w : List Bool) (time : ℕ)
    (candidate : Option Bool) (e : ℕ) (heads : Fin (t + 2) → ℕ)
    (cells : Fin (t + 2) → ℕ → Option (Bool ⊕ Fin 1))
    (htarget : ∀ m ∈ ms, m.1 ≠ 0) (hhead : heads 0 = e + 1)
    (hcell : cells 0 = bussRulerIndexTape e) :
    ∃ z : HolzerLogtimeConfig (bussRulerMoves ms),
      bussContinue (bussRulerMoves ms) w time (some (bussRulerMovesEntry ms candidate heads cells))
          (bussRulerMovesSteps e ms) = some z ∧
      holzerLogtimeAction (bussRulerMoves ms) w (time + bussRulerMovesSteps e ms) z = none ∧
      z.head = bussRulerMovesHeads e ms heads ∧ z.cells = cells := by
  induction ms generalizing time heads with
  | nil =>
      exact ⟨bussRulerMovesEntry [] candidate heads cells, rfl, rfl, rfl, rfl⟩
  | cons m ms ih =>
      let F := rulerMoveRoutine m
      let G := rulerMovesRoutine ms
      let handoff : Option Bool → Fin (bussRulerMove m.2.1 m.1 m.2.2).control →
          Fin (rulerMovesControl ms) := fun bit _ => G.start bit
      let n := 2 * e + m.2.1 + 5
      let moved := rulerMoveHeads e heads m
      let first : HolzerLogtimeConfig F.toMachine :=
        bussRulerMoveEntry m.2.1 m.1 m.2.2 heads cells
      let stopped : HolzerLogtimeConfig F.toMachine :=
        bussRulerMoveExit m.2.1 m.1 m.2.2 heads cells e
      have ht := htarget m List.mem_cons_self
      have hnew : moved 0 = e + 1 := by
        change Function.update heads m.1 (bussRulerMovePosition m.2.2 (e + m.2.1) (heads m.1)) 0 =
          e + 1
        rw [Function.update_of_ne (Ne.symm ht), hhead]
      have hfirst : bussContinue F.toMachine w time (some first) n = some stopped :=
        bussRulerMove_run m.2.1 m.1 m.2.2 w e heads cells hcell time ht hhead
      have hstop : holzerLogtimeAction F.toMachine w (time + n) stopped = none :=
        bussRulerMove_exit_blocked m.2.1 m.1 m.2.2 w e heads cells (time + n)
      obtain ⟨v, hv, hb, hh, hc⟩ := ih (time := time + n + 1) (heads := moved)
        (fun p hp => htarget p (List.mem_cons_of_mem m hp)) hnew
      have hsecond : bussContinue G.toMachine w (time + n + 1)
          (some (bussControlRestart G handoff candidate stopped)) (bussRulerMovesSteps e ms) =
          some v := hv
      let out := bussControlComposeRight F G handoff candidate v
      refine ⟨out, ?_, ?_, hh, hc⟩
      · change bussContinue (bussControlCompose F G handoff) w time
          (some (bussControlComposeLeft F G handoff candidate first))
          (n + 1 + bussRulerMovesSteps e ms) = some out
        exact bussControlCompose_continue F G handoff w candidate time n (bussRulerMovesSteps e ms)
          first stopped v hfirst hstop hsecond
      · change holzerLogtimeAction (bussControlCompose F G handoff) w
          (time + (n + 1 + bussRulerMovesSteps e ms)) out = none
        rw [show time + (n + 1 + bussRulerMovesSteps e ms) =
          time + n + 1 + bussRulerMovesSteps e ms by omega]
        exact bussControlComposeRight_blocked F G handoff w candidate _ v hb


end

end Agafonov.Closing.Holzer2
