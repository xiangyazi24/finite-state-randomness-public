module
public import Agafonov.Closing.Holzer2.BussDecrement
@[expose] public section

/-!
# In-place predecessor of an LSB-first Buss field

A pass propagates a borrow from the origin to the first blank of the
chosen tape. Each step writes one bit, and the final control stores
the underflow flag.
-/

namespace Agafonov.Closing.Holzer2

open Agafonov.Holzer Agafonov.Holzer.Logspace

noncomputable section

/-- Propagate an incoming borrow through a fixed-width, LSB-first word. -/
def bussFieldBorrow : List Bool → Bool → List Bool × Bool
  | [], borrow => ([], borrow)
  | b :: bits, borrow =>
      let d := bussBorrowDigit b borrow
      let out := bussFieldBorrow bits d.2
      (d.1 :: out.1, out.2)

/-- A pass without an incoming borrow leaves the word unchanged. -/
theorem bussFieldBorrow_no_borrow (bits : List Bool) : bussFieldBorrow bits false = (bits, false) := by
  induction bits with
  | nil => rfl
  | cons b bits ih => cases b <;> simp [bussFieldBorrow, bussBorrowDigit, ih]

private def fieldBorrowAcc (acc : List Bool × Bool) (b : Bool) : List Bool × Bool :=
  let d := bussBorrowDigit b acc.2
  (d.1 :: acc.1, d.2)

private theorem fieldBorrow_fold (bits written : List Bool) (borrow : Bool) :
    bits.foldl fieldBorrowAcc (written, borrow) =
      ((bussFieldBorrow bits borrow).1.reverse ++ written, (bussFieldBorrow bits borrow).2) := by
  induction bits generalizing written borrow with
  | nil => rfl
  | cons b bits ih =>
      simpa only [List.foldl_cons, fieldBorrowAcc, bussFieldBorrow, List.reverse_cons,
        List.append_assoc, List.singleton_append] using
          ih ((bussBorrowDigit b borrow).1 :: written) (bussBorrowDigit b borrow).2

private theorem fieldBorrow_reverse (bits : List Bool) (borrow : Bool) :
    bussBorrow bits.reverse [] borrow =
      ((bussFieldBorrow bits borrow).1.reverse, (bussFieldBorrow bits borrow).2) := by
  unfold bussBorrow
  rw [List.reverse_reverse]
  change bits.foldl fieldBorrowAcc ([], borrow) = _
  simpa only [List.append_nil] using fieldBorrow_fold bits [] borrow

/-- The LSB-first result keeps its width and decrements the numeric value.
Underflow occurs exactly when the input value is zero. -/
theorem bussFieldBorrow_predecessor (bits : List Bool) :
    let out := bussFieldBorrow bits true
    out.1.length = bits.length ∧
      (out.2 = true ↔ bussBinaryValue bits.reverse = 0) ∧
      (out.2 = false → bussBinaryValue out.1.reverse + 1 = bussBinaryValue bits.reverse) := by
  have hlen := (bussBorrow_spec bits.reverse true).1
  have hv := bussBorrow_predecessor bits.reverse
  rw [fieldBorrow_reverse] at hlen hv
  exact ⟨by simpa only [List.length_reverse] using hlen, hv⟩

/-- A conditional borrow pass always retains the supplied field width. -/
theorem bussFieldBorrow_length (bits : List Bool) (borrow : Bool) :
    (bussFieldBorrow bits borrow).1.length = bits.length := by
  cases borrow with
  | false => simp [bussFieldBorrow_no_borrow]
  | true => exact (bussFieldBorrow_predecessor bits).1

def fieldPredCode : Bool × Bool ≃ Fin (Fintype.card (Bool × Bool)) :=
  Fintype.equivFin _

abbrev FieldCell := Option (Bool ⊕ Fin 1)

def fieldPredAction {t : ℕ} (target : Fin (t + 2))
    (seen : Fin (t + 2) → FieldCell) (digit : Bool) (i : Fin (t + 2)) : FieldCell × Move :=
  if i = target then (some (.inl digit), .right) else (seen i, .stay)

/-- This instruction table writes each digit in place and halts at the first blank. -/
abbrev bussFieldPredecessor {t : ℕ} (target : Fin (t + 2)) : HolzerLogtimeMachine where
  control := Fintype.card (Bool × Bool)
  alphabet := 1
  tapes := t
  start := fun _ => fieldPredCode (false, true)
  accept := fun s => let p := fieldPredCode.symm s; p.1 && !p.2
  query := fun _ => false
  next := fun s seen _ =>
    let p := fieldPredCode.symm s
    if p.1 then none else
      match seen target with
      | some (.inl b) =>
          let d := bussBorrowDigit b p.2
          some (fieldPredCode (false, d.2), fieldPredAction target seen d.1)
      | _ => some (fieldPredCode (true, p.2), fun i => (seen i, .stay))

/-- Set the selected tape to an LSB-first word and copy all other heads and tapes. -/
def bussFieldPredecessorConfig {t : ℕ} (target : Fin (t + 2))
    (idle : HolzerLogtimeConfig (bussFieldPredecessor target))
    (bits : List Bool) (p : ℕ) (halted borrow : Bool) :
    HolzerLogtimeConfig (bussFieldPredecessor target) :=
  ⟨fieldPredCode (halted, borrow), fun i => if i = target then p else idle.head i,
    fun i => if i = target then fun k => bits[k]?.map Sum.inl else idle.cells i⟩

/-- Read the borrow bit retained by the exit state. -/
def bussFieldPredecessorBorrow {t : ℕ} (target : Fin (t + 2))
    (z : HolzerLogtimeConfig (bussFieldPredecessor target)) : Bool :=
  (fieldPredCode.symm z.state).2

/-- Set the incoming borrow for an in-place field pass. -/
def bussFieldPredecessorStart (borrow : Bool) : Fin (Fintype.card (Bool × Bool)) :=
  fieldPredCode (false, borrow)

private theorem fieldPred_update (written rest : List Bool) (b d : Bool) :
    Function.update (fun p => (written ++ b :: rest)[p]?.map (Sum.inl : Bool → Bool ⊕ Fin 1))
        written.length (some (.inl d)) =
      fun p => (written ++ d :: rest)[p]?.map Sum.inl := by
  funext p
  rcases lt_trichotomy p written.length with hp | rfl | hp
  · rw [Function.update_of_ne hp.ne, List.getElem?_append_left hp, List.getElem?_append_left hp]
  · rw [Function.update_self, List.getElem?_append_right le_rfl, Nat.sub_self]
    rfl
  · rw [Function.update_of_ne hp.ne', List.getElem?_append_right hp.le,
      List.getElem?_append_right hp.le]
    obtain ⟨i, hi⟩ : ∃ i, p - written.length = i + 1 := ⟨p - written.length - 1, by omega⟩
    rw [hi]
    rfl

section

variable {t : ℕ} (target : Fin (t + 2)) (w : List Bool)
variable (idle : HolzerLogtimeConfig (bussFieldPredecessor target))

private theorem fieldPred_step (time : ℕ) (written rest : List Bool) (b borrow : Bool) :
    let d := bussBorrowDigit b borrow
    bussStep (bussFieldPredecessor target) w time
      (bussFieldPredecessorConfig target idle (written ++ b :: rest) written.length false borrow) =
      some (bussFieldPredecessorConfig target idle (written ++ d.1 :: rest)
        (written.length + 1) false d.2) := by
  let z := bussFieldPredecessorConfig target idle (written ++ b :: rest) written.length false borrow
  let seen (i : Fin (t + 2)) := z.cells i (z.head i)
  have hb : seen target = some (.inl b) := by
    simp only [seen, z, bussFieldPredecessorConfig, eq_self, ite_true]
    rewrite [List.getElem?_append_right le_rfl, Nat.sub_self]
    rfl
  unfold bussStep holzerLogtimeAction
  change ((bussFieldPredecessor target).next (fieldPredCode (false, borrow)) seen none).map _ = _
  simp only [bussFieldPredecessor, Equiv.symm_apply_apply, Bool.false_eq_true, ite_false, hb,
    Option.map_some]
  apply congrArg some
  refine bussConfig_eq ?_ ?_ ?_
  · rfl
  · funext i
    by_cases hi : i = target <;>
      simp [bussWrite, bussFieldPredecessorConfig, fieldPredAction, Move.apply, hi]
  · funext i
    by_cases hi : i = target
    · subst i
      simpa only [bussWrite, fieldPredAction, z, bussFieldPredecessorConfig, eq_self, ite_true] using
        fieldPred_update written rest b (bussBorrowDigit b borrow).1
    · simp only [bussWrite, fieldPredAction, ite_eq_right hi]
      have hz : Function.update (z.cells i) (z.head i) (seen i) = z.cells i :=
        Function.update_eq_self _ _
      simpa only [z, seen, bussFieldPredecessorConfig, ite_eq_right hi] using hz

private theorem fieldPred_halt (time : ℕ) (bits : List Bool) (borrow : Bool) :
    bussStep (bussFieldPredecessor target) w time
        (bussFieldPredecessorConfig target idle bits bits.length false borrow) =
      some (bussFieldPredecessorConfig target idle bits bits.length true borrow) := by
  let z := bussFieldPredecessorConfig target idle bits bits.length false borrow
  let seen (i : Fin (t + 2)) := z.cells i (z.head i)
  have hb : seen target = none := by
    simp only [seen, z, bussFieldPredecessorConfig, eq_self, ite_true,
      List.getElem?_eq_none_iff.mpr le_rfl, Option.map_none]
  unfold bussStep holzerLogtimeAction
  change ((bussFieldPredecessor target).next (fieldPredCode (false, borrow)) seen none).map _ = _
  simp only [bussFieldPredecessor, Equiv.symm_apply_apply, Bool.false_eq_true, ite_false, hb,
    Option.map_some]
  apply congrArg some
  refine bussConfig_eq ?_ ?_ ?_
  · rfl
  · rfl
  · funext i
    exact Function.update_eq_self _ _

private theorem fieldPred_continue_first {M : HolzerLogtimeMachine} {time : ℕ}
    {z z' : HolzerLogtimeConfig M} (h : bussStep M w time z = some z') (n : ℕ) :
    bussContinue M w time (some z) (n + 1) =
      bussContinue M w (time + 1) (some z') n := by
  rw [bussContinue_first, Option.bind_some, h]

private theorem fieldPred_scan (bits written : List Bool) (borrow : Bool) (time : ℕ) :
    let out := bussFieldBorrow bits borrow
    bussContinue (bussFieldPredecessor target) w time
      (some (bussFieldPredecessorConfig target idle (written ++ bits) written.length false borrow))
      (bits.length + 1) =
      some (bussFieldPredecessorConfig target idle (written ++ out.1)
        (written ++ bits).length true out.2) := by
  induction bits generalizing written borrow time with
  | nil =>
      simpa only [List.append_nil, bussFieldBorrow, List.length_nil, bussContinue,
        Option.bind_some, Nat.add_zero] using
        fieldPred_halt target w idle time written borrow
  | cons b bits ih =>
      let d := bussBorrowDigit b borrow
      rw [List.length_cons, fieldPred_continue_first w
        (fieldPred_step target w idle time written bits b borrow) (bits.length + 1)]
      have h := ih (written ++ [d.1]) d.2 (time + 1)
      have hp : ((written ++ [d.1]) ++ bits).length = (written ++ b :: bits).length := by
        simp only [List.length_append, List.length_cons, List.length_nil]
        omega
      rw [hp] at h
      simpa only [bussFieldBorrow, List.length_append, List.length_singleton,
        List.append_assoc, List.singleton_append] using h

/-- Starting at the first bit, the pass writes the predecessor and advances to the
blank after the original width. Its final control is reached in one step per bit
plus one step at the blank. -/
theorem bussFieldPredecessor_run (bits : List Bool) (time : ℕ) :
    let out := bussFieldBorrow bits true
    bussContinue (bussFieldPredecessor target) w time
      (some (bussFieldPredecessorConfig target idle bits 0 false true)) (bits.length + 1) =
      some (bussFieldPredecessorConfig target idle out.1 bits.length true out.2) := by
  simpa only [List.nil_append, List.length_nil] using fieldPred_scan target w idle bits [] true time

/-- The same timed pass can retain the word when its initial
borrow is zero. -/
theorem bussFieldPredecessor_run_borrow (bits : List Bool) (time : ℕ) (borrow : Bool) :
    let out := bussFieldBorrow bits borrow
    bussContinue (bussFieldPredecessor target) w time
      (some (bussFieldPredecessorConfig target idle bits 0 false borrow)) (bits.length + 1) =
      some (bussFieldPredecessorConfig target idle out.1 bits.length true out.2) := by
  simpa only [List.nil_append, List.length_nil] using fieldPred_scan target w idle bits [] borrow time

/-- The pass blocks after reading its terminating blank for either
initial borrow. -/
theorem bussFieldPredecessor_blocked_borrow (bits : List Bool) (time : ℕ) (borrow : Bool) :
    let out := bussFieldBorrow bits borrow
    let z := bussFieldPredecessorConfig target idle out.1 bits.length true out.2
    holzerLogtimeAction (bussFieldPredecessor target) w time z = none := by
  simp [holzerLogtimeAction, bussFieldPredecessor, bussFieldPredecessorConfig]

/-- The pass preserves each unselected tape and its head. -/
theorem bussFieldPredecessor_frame (bits : List Bool) {i : Fin (t + 2)} (hi : i ≠ target) :
    let out := bussFieldBorrow bits true
    let z := bussFieldPredecessorConfig target idle out.1 bits.length true out.2
    z.head i = idle.head i ∧ z.cells i = idle.cells i := by
  simp [bussFieldPredecessorConfig, hi]

/-- The final state is blocked and exposes the underflow bit of the pass. -/
theorem bussFieldPredecessor_exit (bits : List Bool) (time : ℕ) :
    let out := bussFieldBorrow bits true
    let z := bussFieldPredecessorConfig target idle out.1 bits.length true out.2
    holzerLogtimeAction (bussFieldPredecessor target) w time z = none ∧
      bussFieldPredecessorBorrow target z = out.2 := by
  simp [holzerLogtimeAction, bussFieldPredecessor, bussFieldPredecessorConfig,
    bussFieldPredecessorBorrow]

end


end

end Agafonov.Closing.Holzer2
