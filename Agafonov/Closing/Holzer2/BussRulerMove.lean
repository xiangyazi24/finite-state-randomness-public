import Agafonov.Closing.Holzer2.BussComposition
import Agafonov.Closing.Holzer2.BussLengthRuler

/-!
# Moving a Buss tape head using the length ruler

A marked cell on tape zero pays for one target head movement. A fixed
tail in finite control supplies the remaining movements. The return
sweep restores the ruler head and preserves every tape.
-/

namespace Agafonov.Closing.Holzer2

open Agafonov.Holzer
open Agafonov.Holzer.Logspace

noncomputable section

/-- The result of repeating one elementary movement on a semi-infinite tape. -/
def bussRulerMovePosition (dir : Move) (steps p : ℕ) : ℕ :=
  match dir with
  | .left => p - steps
  | .stay => p
  | .right => p + steps

private theorem movePosition_step (dir : Move) (n p : ℕ) :
    bussRulerMovePosition dir n (dir.apply p) = bussRulerMovePosition dir (n + 1) p := by
  cases dir <;> simp only [bussRulerMovePosition, Move.apply] <;> omega

private theorem movePosition_add (dir : Move) (a b p : ℕ) :
    bussRulerMovePosition dir b (bussRulerMovePosition dir a p) =
      bussRulerMovePosition dir (a + b) p := by
  cases dir <;> simp only [bussRulerMovePosition] <;> omega

private abbrev MovePhase (C : ℕ) := Fin 4 ⊕ Fin (C + 1)

private def moveEnter {C : ℕ} : MovePhase C := .inl 0
private def moveScan {C : ℕ} : MovePhase C := .inl 1
private def moveRestore {C : ℕ} : MovePhase C := .inl 2
private def moveHalt {C : ℕ} : MovePhase C := .inl 3

private def moveTail (C j : ℕ) : MovePhase C :=
  .inr ⟨j % (C + 1), Nat.mod_lt _ (Nat.succ_pos C)⟩

private def moveCode (C : ℕ) : MovePhase C ≃ Fin (Fintype.card (MovePhase C)) :=
  Fintype.equivFin _

private abbrev MoveCell := Option (Bool ⊕ Fin 1)

private def moveCommand {C : ℕ} (dir : Move) (s : MovePhase C) (seen : MoveCell) :
    Option (MovePhase C × Move × Move) :=
  match s with
  | .inl p =>
      if p = 0 then some (moveScan, .left, .stay)
      else if p = 1 then
        if seen = some (.inl false) then some (moveScan, .left, dir)
        else some (moveTail C C, .stay, .stay)
      else if p = 2 then
        if seen = none then some (moveHalt, .stay, .stay)
        else some (moveRestore, .right, .stay)
      else none
  | .inr j =>
      if j.val = 0 then some (moveRestore, .stay, .stay)
      else some (moveTail C (j.val - 1), .stay, dir)

private def moveHeadAction {t : ℕ} (target : Fin (t + 2)) (rm tm : Move)
    (i : Fin (t + 2)) : Move :=
  if i = 0 then rm else if i = target then tm else .stay

/-- Local instructions for moving one chosen head using the ruler on tape zero. -/
abbrev bussRulerMove {t : ℕ} (C : ℕ) (target : Fin (t + 2)) (dir : Move) :
    HolzerLogtimeMachine where
  control := Fintype.card (MovePhase C)
  alphabet := 1
  tapes := t
  start := fun _ => moveCode C moveEnter
  accept := fun s => decide (s = moveCode C moveHalt)
  query := fun _ => false
  next := fun s seen _ => (moveCommand dir ((moveCode C).symm s) (seen 0)).map
    (fun (p, rm, tm) => (moveCode C p, fun i => (seen i, moveHeadAction target rm tm i)))

section

variable {t : ℕ} (C : ℕ) (target : Fin (t + 2)) (dir : Move)

private def moveAt (heads : Fin (t + 2) → ℕ) (cells : Fin (t + 2) → ℕ → MoveCell)
    (rp hp : ℕ) (p : MovePhase C) : HolzerLogtimeConfig (bussRulerMove C target dir) :=
  ⟨moveCode C p, fun i => if i = 0 then rp else if i = target then hp else heads i, cells⟩

/-- Start the routine on supplied tapes and head positions. -/
def bussRulerMoveEntry (heads : Fin (t + 2) → ℕ)
    (cells : Fin (t + 2) → ℕ → Option (Bool ⊕ Fin 1)) :
    HolzerLogtimeConfig (bussRulerMove C target dir) :=
  ⟨(bussRulerMove C target dir).start none, heads, cells⟩

/-- At exit, only the chosen head has moved. -/
def bussRulerMoveExit (heads : Fin (t + 2) → ℕ)
    (cells : Fin (t + 2) → ℕ → Option (Bool ⊕ Fin 1)) (e : ℕ) :
    HolzerLogtimeConfig (bussRulerMove C target dir) :=
  ⟨moveCode C moveHalt,
    Function.update heads target (bussRulerMovePosition dir (e + C) (heads target)), cells⟩

variable {C target dir}

private theorem moveStep (w : List Bool) (time e rp hp : ℕ)
    (heads : Fin (t + 2) → ℕ) (cells : Fin (t + 2) → ℕ → MoveCell)
    (hc : cells 0 = bussRulerIndexTape e) (s s' : MovePhase C) (rm tm : Move)
    (hs : moveCommand dir s (bussRulerIndexTape e rp) = some (s', rm, tm)) :
    bussStep (bussRulerMove C target dir) w time (moveAt C target dir heads cells rp hp s) =
      some (moveAt C target dir heads cells (rm.apply rp) (tm.apply hp) s') := by
  let z := moveAt C target dir heads cells rp hp s
  let seen : Fin (t + 2) → MoveCell := fun i => z.cells i (z.head i)
  change ((moveCommand dir ((moveCode C).symm (moveCode C s)) (seen 0)).map
    (fun (p, rm, tm) => (moveCode C p, fun i => (seen i, moveHeadAction target rm tm i)))).map
    (fun (p, a) => bussWrite (bussRulerMove C target dir) p a z) = _
  have hseen : seen 0 = bussRulerIndexTape e rp := by simp [seen, z, moveAt, hc]
  rw [Equiv.symm_apply_apply, hseen, hs]
  apply congrArg some
  have hh :
      (fun i => (moveHeadAction target rm tm i).apply (z.head i)) =
        (moveAt C target dir heads cells (rm.apply rp) (tm.apply hp) s').head := by
    funext i
    by_cases h₀ : i = 0
    · simp [h₀, z, moveAt, moveHeadAction]
    by_cases ht : i = target
    · subst i
      simp [h₀, z, moveAt, moveHeadAction]
    · simp [h₀, ht, z, moveAt, moveHeadAction, Move.apply]
  have hcell : (fun i => Function.update (z.cells i) (z.head i) (seen i)) = cells := by
    funext i
    exact Function.update_eq_self _ _
  exact congrArg₂ (fun h c => (⟨moveCode C s', h, c⟩ :
    HolzerLogtimeConfig (bussRulerMove C target dir))) hh hcell

private theorem moveFirst {M : HolzerLogtimeMachine} {w : List Bool} {time : ℕ}
    {z z' : HolzerLogtimeConfig M} (hs : bussStep M w time z = some z') (j : ℕ) :
    bussContinue M w time (some z) (j + 1) = bussContinue M w (time + 1) (some z') j := by
  induction j with
  | zero => exact hs
  | succ j ih =>
      change (bussContinue M w time (some z) (j + 1)).bind (bussStep M w (time + (j + 1))) =
        (bussContinue M w (time + 1) (some z') j).bind (bussStep M w (time + 1 + j))
      rw [ih, show time + (j + 1) = time + 1 + j by omega]

private theorem moveChain {M : HolzerLogtimeMachine} {w : List Bool} {time a b : ℕ}
    {z z' z'' : HolzerLogtimeConfig M}
    (ha : bussContinue M w time (some z) a = some z')
    (hb : bussContinue M w (time + a) (some z') b = some z'') :
    bussContinue M w time (some z) (a + b) = some z'' := by
  have split (j : ℕ) : bussContinue M w time (some z) (a + j) =
      bussContinue M w (time + a) (some z') j := by
    induction j with
    | zero => simpa only [Nat.add_zero, bussContinue] using ha
    | succ j ih =>
        change (bussContinue M w time (some z) (a + j)).bind (bussStep M w (time + (a + j))) =
          (bussContinue M w (time + a) (some z') j).bind (bussStep M w (time + a + j))
        rw [ih, Nat.add_assoc time a j]
  exact (split b).trans hb

variable (C target dir)
variable (w : List Bool) (e : ℕ) (heads : Fin (t + 2) → ℕ)
variable (cells : Fin (t + 2) → ℕ → MoveCell) (hc : cells 0 = bussRulerIndexTape e)
include hc

private theorem moveScan_run : ∀ j, j ≤ e → ∀ time hp,
    bussContinue (bussRulerMove C target dir) w time
        (some (moveAt C target dir heads cells j hp moveScan)) j =
      some (moveAt C target dir heads cells 0 (bussRulerMovePosition dir j hp) moveScan) := by
  intro j
  induction j with
  | zero => intro _ time hp; cases dir <;> simp [bussContinue, bussRulerMovePosition]
  | succ j ih =>
      intro hj time hp
      have hs := moveStep (C := C) (target := target) (dir := dir) w time e (j + 1) hp heads cells hc
        moveScan moveScan .left dir (by simp [moveCommand, moveScan, bussRulerIndexTape, hj])
      have hpos : Move.apply .left (j + 1) = j := by simp [Move.apply]
      rw [hpos] at hs
      rw [moveFirst hs j, ih (Nat.le_of_succ_le hj) (time + 1) (dir.apply hp), movePosition_step]

private theorem moveTail_run : ∀ j, j ≤ C → ∀ time hp,
    bussContinue (bussRulerMove C target dir) w time
        (some (moveAt C target dir heads cells 0 hp (moveTail C j))) (j + 1) =
      some (moveAt C target dir heads cells 0 (bussRulerMovePosition dir j hp) moveRestore) := by
  intro j
  induction j with
  | zero =>
      intro _ time hp
      have hs := moveStep (target := target) (dir := dir) w time e 0 hp heads cells hc
        (moveTail C 0) moveRestore .stay .stay (by simp [moveCommand, moveTail])
      cases dir <;> simpa [bussContinue, Move.apply, bussRulerMovePosition] using hs
  | succ j ih =>
      intro hj time hp
      have hfin := Nat.mod_eq_of_lt (Nat.lt_succ_of_le hj)
      have hs := moveStep (target := target) (dir := dir) w time e 0 hp heads cells hc
        (moveTail C (j + 1)) (moveTail C j) .stay dir (by
          simp [moveCommand, moveTail, hfin])
      rw [show Move.apply .stay 0 = 0 by rfl] at hs
      rw [moveFirst hs (j + 1), ih (Nat.le_of_succ_le hj) (time + 1) (dir.apply hp),
        movePosition_step]

private theorem moveRestore_run : ∀ j, j ≤ e + 1 → ∀ time hp,
    bussContinue (bussRulerMove C target dir) w time
        (some (moveAt C target dir heads cells (e + 1 - j) hp moveRestore)) (j + 1) =
      some (moveAt C target dir heads cells (e + 1) hp moveHalt) := by
  intro j
  induction j with
  | zero =>
      intro _ time hp
      have hs := moveStep (C := C) (target := target) (dir := dir) w time e (e + 1) hp
        heads cells hc moveRestore moveHalt .stay .stay (by
          simp [moveCommand, moveRestore, bussRulerIndexTape])
      simpa [bussContinue, Move.apply] using hs
  | succ j ih =>
      intro hj time hp
      let p := e + 1 - (j + 1)
      have hpₑ : p ≤ e := by dsimp [p]; omega
      have hnext : p + 1 = e + 1 - j := by dsimp [p]; omega
      have hs := moveStep (C := C) (target := target) (dir := dir) w time e p hp
        heads cells hc moveRestore moveRestore .right .stay (by
          by_cases hz : p = 0 <;> simp [moveCommand, moveRestore, bussRulerIndexTape, hpₑ, hz])
      have hs' : bussStep (bussRulerMove C target dir) w time
          (moveAt C target dir heads cells (e + 1 - (j + 1)) hp moveRestore) =
          some (moveAt C target dir heads cells (e + 1 - j) hp moveRestore) := by
        simpa only [Move.apply, hnext] using hs
      exact (moveFirst hs' (j + 1)).trans (ih (Nat.le_of_succ_le hj) (time + 1) hp)

/-- The routine moves the chosen head by `e + C`, restores the ruler, and
stops after exactly `2 * e + C + 5` local actions. -/
theorem bussRulerMove_run (time : ℕ) (ht : target ≠ 0) (hhead : heads 0 = e + 1) :
    bussContinue (bussRulerMove C target dir) w time
        (some (bussRulerMoveEntry C target dir heads cells)) (2 * e + C + 5) =
      some (bussRulerMoveExit C target dir heads cells e) := by
  let p := heads target
  have hin : moveAt C target dir heads cells (e + 1) p moveEnter =
      bussRulerMoveEntry C target dir heads cells := by
    unfold moveAt bussRulerMoveEntry
    congr 1
    funext i
    by_cases h₀ : i = 0
    · simp [h₀, hhead]
    by_cases hi : i = target
    · simp [hi, ht, p]
    · simp [h₀, hi]
  have hent : bussStep (bussRulerMove C target dir) w time
      (moveAt C target dir heads cells (e + 1) p moveEnter) =
      some (moveAt C target dir heads cells e p moveScan) := by
    simpa [Move.apply] using moveStep (C := C) (target := target) (dir := dir)
      w time e (e + 1) p heads cells hc moveEnter moveScan .left .stay rfl
  have h₁ := moveFirst hent (e + (1 + (C + 1) + (e + 1 + 1)))
  have h₂ := moveScan_run C target dir w e heads cells hc e le_rfl (time + 1) p
  let q := bussRulerMovePosition dir e p
  have hsw : bussStep (bussRulerMove C target dir) w (time + 1 + e)
      (moveAt C target dir heads cells 0 q moveScan) =
      some (moveAt C target dir heads cells 0 q (moveTail C C)) := by
    simpa only [Move.apply] using moveStep (target := target) (dir := dir)
      w (time + 1 + e) e 0 q heads cells hc moveScan (moveTail C C) .stay .stay
      (by simp [moveCommand, moveScan, bussRulerIndexTape])
  have h₄ := moveTail_run C target dir w e heads cells hc C le_rfl (time + 1 + e + 1) q
  have h₅ := moveRestore_run C target dir w e heads cells hc (e + 1) le_rfl
    (time + 1 + e + 1 + (C + 1)) (bussRulerMovePosition dir C q)
  have hrest : bussContinue (bussRulerMove C target dir) w (time + 1 + e + 1)
      (some (moveAt C target dir heads cells 0 q (moveTail C C))) (C + 1 + (e + 1 + 1)) =
      some (moveAt C target dir heads cells (e + 1)
        (bussRulerMovePosition dir C q) moveHalt) :=
    moveChain h₄ (by simpa only [Nat.sub_self] using h₅)
  have hscan : bussContinue (bussRulerMove C target dir) w (time + 1 + e)
      (some (moveAt C target dir heads cells 0 q moveScan)) (1 + (C + 1) + (e + 1 + 1)) =
      some (moveAt C target dir heads cells (e + 1)
        (bussRulerMovePosition dir C q) moveHalt) := by
    rw [show 1 + (C + 1) + (e + 1 + 1) = (C + 1 + (e + 1 + 1)) + 1 by omega]
    exact (moveFirst hsw _).trans hrest
  have hall := h₁.trans (moveChain h₂ hscan)
  rw [show 2 * e + C + 5 = e + (1 + (C + 1) + (e + 1 + 1)) + 1 by omega]
  have hout : moveAt C target dir heads cells (e + 1) (bussRulerMovePosition dir C q) moveHalt =
      bussRulerMoveExit C target dir heads cells e := by
    unfold q
    rw [movePosition_add]
    unfold moveAt bussRulerMoveExit
    congr 1
    funext i
    by_cases h₀ : i = 0
    · simp [h₀, hhead, Function.update_of_ne (Ne.symm ht)]
    by_cases hi : i = target
    · simp [hi, ht, p]
    · simp [h₀, hi]
  simpa only [hin, hout] using hall

omit hc

/-- The exit control has no local instruction. -/
theorem bussRulerMove_exit_blocked (time : ℕ) :
    holzerLogtimeAction (bussRulerMove C target dir) w time
      (bussRulerMoveExit C target dir heads cells e) = none := by
  simp [holzerLogtimeAction, bussRulerMoveExit, bussRulerMove, Equiv.symm_apply_apply,
    moveCommand, moveHalt]


end

end

end Agafonov.Closing.Holzer2
