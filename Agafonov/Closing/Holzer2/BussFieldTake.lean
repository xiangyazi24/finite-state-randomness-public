import Agafonov.Closing.Holzer2.BussComposition
import Agafonov.Closing.Holzer2.BussLengthRuler
import Mathlib.Tactic.FinCases

/-!
# A right-to-left field extraction pass on Buss tapes

Buss (1987), Sections 2–3, and Holzer (2002), Lemma 7. Tape four
contains the quotient, and tape five appends the extracted field in
least-significant-first order. Consumed digits are erased, so after
left saturation the erased origin supplies blank for zero filling.
Tape zero serves as a reusable ruler and is restored at exit.
-/

namespace Agafonov.Closing.Holzer2

open Agafonov.Holzer
open Agafonov.Holzer.Logspace

noncomputable section

/-- The low bits of an MSB-first quotient, with missing high bits
filled with zero. -/
def bussFieldBits (q : List Bool) (width : ℕ) : List Bool :=
  List.ofFn (fun i : Fin width => q.reverse[i.val]?.getD false)

/-- The first emitted bit is the last digit of the quotient, with
zero fill when the quotient is empty. -/
theorem bussFieldBits_succ (q : List Bool) (j : ℕ) :
    bussFieldBits q (j + 1) = q.getLast?.getD false :: bussFieldBits q.dropLast j := by
  induction q using List.reverseRecOn with
  | nil =>
      simp [bussFieldBits, List.ofFn_succ]
  | append_singleton q b _ih =>
      simp [bussFieldBits, List.ofFn_succ, List.reverse_append]

private theorem fieldDrop_take (q : List Bool) (j : ℕ) :
    q.dropLast.take (q.dropLast.length - j) = q.take (q.length - (j + 1)) := by
  rw [List.length_dropLast, List.dropLast_eq_take, List.take_take,
    min_eq_left (Nat.sub_le _ _)]
  congr 1
  omega

/-- Two successive extractions give the same bits as one pass of combined width. -/
theorem bussFieldBits_append (q : List Bool) (a b : ℕ) :
    bussFieldBits q (a + b) =
      bussFieldBits q a ++ bussFieldBits (q.take (q.length - a)) b := by
  induction a generalizing q with
  | zero => simp [bussFieldBits]
  | succ a ih =>
      rw [Nat.succ_add, bussFieldBits_succ, bussFieldBits_succ, List.cons_append, ih, fieldDrop_take]

private abbrev TakeState (C : ℕ) :=
  Fin 3 ⊕ (Bool × Fin (C + 1)) ⊕ Bool

private def takeEnter {C : ℕ} : TakeState C := .inl 0
private def takeRuler {C : ℕ} : TakeState C := .inl 1
private def takeRulerRead {C : ℕ} : TakeState C := .inl 2
private def takeTail {C : ℕ} (left : Fin (C + 1)) : TakeState C := .inr (.inl (false, left))
private def takeTailRead {C : ℕ} (left : Fin (C + 1)) : TakeState C := .inr (.inl (true, left))
private def takeRestore {C : ℕ} : TakeState C := .inr (.inr false)
private def takeExit {C : ℕ} : TakeState C := .inr (.inr true)

private def takeCode (C : ℕ) : TakeState C ≃ Fin (Fintype.card (TakeState C)) :=
  Fintype.equivFin _

private abbrev TakeCell := Option (Bool ⊕ Fin 1)

private structure TakeCommand (C : ℕ) where
  state : TakeState C
  rulerMove : Move
  quotientMove : Move
  emit : Option Bool

private def takeBit : TakeCell → Bool
  | some (.inl bit) => bit
  | _ => false

private def takeCommand {C : ℕ} (phase : TakeState C) (ruler quotient : TakeCell) :
    Option (TakeCommand C) :=
  match phase with
  | .inl s =>
      if s = 0 then some ⟨takeRuler, .left, .stay, none⟩
      else if s = 1 then
        if ruler = some (.inl false) then some ⟨takeRulerRead, .stay, .left, none⟩
        else some ⟨takeTail ⟨C, Nat.lt_succ_self C⟩, .stay, .stay, none⟩
      else some ⟨takeRuler, .left, .stay, some (takeBit quotient)⟩
  | .inr (.inl (read, left)) =>
      if read then some ⟨takeTail left, .stay, .stay, some (takeBit quotient)⟩
      else if left.val = 0 then some ⟨takeRestore, .right, .stay, none⟩
      else some ⟨takeTailRead ⟨left.val - 1, (Nat.sub_le left.val 1).trans_lt left.isLt⟩,
        .stay, .left, none⟩
  | .inr (.inr false) =>
      if ruler = none then some ⟨takeExit, .stay, .stay, none⟩
      else some ⟨takeRestore, .right, .stay, none⟩
  | .inr (.inr true) => none

private def takeActions {C : ℕ} (seen : Fin 6 → TakeCell) (cmd : TakeCommand C) :
    Fin 6 → TakeCell × Move :=
  fun i =>
    if i = 0 then (seen i, cmd.rulerMove)
    else if i = 4 then
      (if cmd.emit.isSome then none else seen i, cmd.quotientMove)
    else if i = 5 then
      match cmd.emit with
      | none => (seen i, .stay)
      | some b => (some (.inl b), .right)
    else (seen i, .stay)

/-- Actual local instructions for taking e+C low bits. The ruler
on tape zero determines e. -/
def bussFieldTake (C : ℕ) : HolzerLogtimeMachine where
  control := Fintype.card (TakeState C)
  alphabet := 1
  tapes := 4
  start := fun _ => takeCode C takeEnter
  accept := fun s => decide ((takeCode C).symm s = takeExit)
  query := fun _ => false
  next := fun s seen _ =>
    (takeCommand ((takeCode C).symm s) (seen 0) (seen 4)).map
      (fun cmd => (takeCode C cmd.state, takeActions seen cmd))

private def takeTape (bits : List Bool) (p : ℕ) : TakeCell :=
  bits[p]?.map Sum.inl

private def takeConfig (C : ℕ) (address q out : List Bool)
    (e mirror addrHead rp qp : ℕ) (phase : TakeState C) :
    HolzerLogtimeConfig (bussFieldTake C) :=
  ⟨takeCode C phase,
    fun i =>
      if i = 0 then rp else if i = 1 then addrHead else if i = 2 then e
      else if i = 3 then mirror else if i = 4 then qp else out.length,
    fun i =>
      if i = 0 then bussRulerIndexTape e else if i = 1 then takeTape address
      else if i = 2 then bussRulerCountTape e else if i = 3 then bussRulerMirrorTape
      else if i = 4 then takeTape q else takeTape out⟩

/-- The quotient and existing output heads start at the blanks after their words. -/
def bussFieldTakeEntryAppend (C : ℕ) (address quotient out : List Bool)
    (e mirror addrHead : ℕ) :
    HolzerLogtimeConfig (bussFieldTake C) :=
  takeConfig C address quotient out e mirror addrHead (e + 1) quotient.length takeEnter
/-- At exit, tape four contains the quotient prefix and tape five the extended output. -/
def bussFieldTakeExitAppend (C : ℕ) (address quotient out : List Bool)
    (e mirror addrHead : ℕ) :
    HolzerLogtimeConfig (bussFieldTake C) :=
  let rest := quotient.take (quotient.length - (e + C))
  takeConfig C address rest (out ++ bussFieldBits quotient (e + C)) e mirror addrHead
    (e + 1) rest.length takeExit
/-- Entry for extraction to an empty output tape. -/
def bussFieldTakeEntry (C : ℕ) (address quotient : List Bool) (e mirror addrHead : ℕ) :
    HolzerLogtimeConfig (bussFieldTake C) :=
  bussFieldTakeEntryAppend C address quotient [] e mirror addrHead
/-- Exit for extraction to an initially empty output tape. -/
def bussFieldTakeExit (C : ℕ) (address quotient : List Bool) (e mirror addrHead : ℕ) :
    HolzerLogtimeConfig (bussFieldTake C) :=
  bussFieldTakeExitAppend C address quotient [] e mirror addrHead

private theorem takeTape_append (q : List Bool) (b : Bool) :
    Function.update (takeTape q) q.length (some (.inl b)) = takeTape (q ++ [b]) := by
  funext i
  unfold takeTape
  rcases lt_trichotomy i q.length with hi | rfl | hi
  · rw [Function.update_of_ne hi.ne, List.getElem?_append_left hi]
  · rw [Function.update_self, List.getElem?_append_right le_rfl, Nat.sub_self]
    rfl
  · have hq : q[i]? = none := List.getElem?_eq_none_iff.mpr hi.le
    have hqb : (q ++ [b])[i]? = none := List.getElem?_eq_none_iff.mpr (by
      rw [List.length_append, List.length_singleton]; omega)
    rw [Function.update_of_ne (Ne.symm hi.ne), hq, hqb]

private theorem takeTape_erase (q : List Bool) :
    Function.update (takeTape q) (q.length - 1) none = takeTape q.dropLast := by
  induction q using List.reverseRecOn with
  | nil => exact Function.update_eq_self _ _
  | append_singleton q b _ih =>
      funext i
      rw [List.dropLast_concat, List.length_append, List.length_singleton, Nat.add_sub_cancel]
      unfold takeTape
      rcases lt_trichotomy i q.length with hi | rfl | hi
      · rw [Function.update_of_ne hi.ne, List.getElem?_append_left hi]
      · rw [Function.update_self, List.getElem?_eq_none_iff.mpr le_rfl]
        rfl
      · have hq : q[i]? = none := List.getElem?_eq_none_iff.mpr hi.le
        have hqb : (q ++ [b])[i]? = none := List.getElem?_eq_none_iff.mpr (by
          rw [List.length_append, List.length_singleton]; omega)
        rw [Function.update_of_ne (Ne.symm hi.ne), hq, hqb]

private theorem takeConfig_ext {C : ℕ} {p q : HolzerLogtimeConfig (bussFieldTake C)}
    (hs : p.state = q.state) (hh : p.head = q.head) (hc : p.cells = q.cells) : p = q := by
  cases p
  cases q
  cases hs
  cases hh
  cases hc
  rfl

private theorem takeStep {C : ℕ} (w address q out : List Bool) (time e mirror addrHead rp qp : ℕ)
    (phase : TakeState C) (cmd : TakeCommand C)
    (hcmd : takeCommand phase (bussRulerIndexTape e rp) (takeTape q qp) = some cmd)
    (hpos : cmd.emit.isSome = true → qp = q.length - 1) :
    bussStep (bussFieldTake C) w time (takeConfig C address q out e mirror addrHead rp qp phase) =
      some (takeConfig C address (if cmd.emit.isSome then q.dropLast else q)
        (out ++ cmd.emit.toList) e mirror addrHead (cmd.rulerMove.apply rp)
        (cmd.quotientMove.apply qp) cmd.state) := by
  let z := takeConfig C address q out e mirror addrHead rp qp phase
  let seen : Fin 6 → TakeCell := fun i => z.cells i (z.head i)
  change ((takeCommand ((takeCode C).symm (takeCode C phase))
    (bussRulerIndexTape e rp) (takeTape q qp)).map
      (fun cmd => (takeCode C cmd.state, takeActions seen cmd))).map
        (fun (s, a) => bussWrite (bussFieldTake C) s a z) = _
  rw [Equiv.symm_apply_apply, hcmd]
  apply congrArg some
  obtain ⟨phase', rm, qm, emit⟩ := cmd
  cases emit with
  | none =>
      simp only [Option.toList_none, List.append_nil]
      refine takeConfig_ext ?_ ?_ ?_
      · rfl
      · funext i
        fin_cases i <;> rfl
      · funext i
        fin_cases i <;> exact Function.update_eq_self _ _
  | some b =>
      have hp := hpos rfl
      refine takeConfig_ext ?_ ?_ ?_
      · rfl
      · funext i
        fin_cases i <;> first
          | rfl
          | change out.length + 1 = (out ++ [b]).length
            simp
      · funext i
        fin_cases i
        · exact Function.update_eq_self _ _
        · exact Function.update_eq_self _ _
        · exact Function.update_eq_self _ _
        · exact Function.update_eq_self _ _
        · change Function.update (takeTape q) qp none = takeTape q.dropLast
          rw [hp]
          exact takeTape_erase q
        · exact takeTape_append out b

private theorem takeContinue_step {M : HolzerLogtimeMachine} {w : List Bool} {t : ℕ}
    {z z' : HolzerLogtimeConfig M} (h : bussStep M w t z = some z') (s : ℕ) :
    bussContinue M w t (some z) (s + 1) = bussContinue M w (t + 1) (some z') s := by
  induction s with
  | zero => exact h
  | succ s ih =>
      change (bussContinue M w t (some z) (s + 1)).bind (bussStep M w (t + (s + 1))) =
        (bussContinue M w (t + 1) (some z') s).bind (bussStep M w (t + 1 + s))
      rw [ih, show t + (s + 1) = t + 1 + s by omega]

private theorem takeContinue_append (M : HolzerLogtimeMachine) (w : List Bool) (t : ℕ)
    (z : Option (HolzerLogtimeConfig M)) (a b : ℕ) :
    bussContinue M w t z (a + b) =
      bussContinue M w (t + a) (bussContinue M w t z a) b := by
  induction b with
  | zero => rfl
  | succ b ih =>
      change (bussContinue M w t z (a + b)).bind (bussStep M w (t + (a + b))) =
        (bussContinue M w (t + a) (bussContinue M w t z a) b).bind (bussStep M w (t + a + b))
      rw [ih, Nat.add_assoc t a b]

private theorem takeContinue_chain {M : HolzerLogtimeMachine} {w : List Bool} {t a b : ℕ}
    {p q r : HolzerLogtimeConfig M}
    (h : bussContinue M w t (some p) a = some q)
    (h' : bussContinue M w (t + a) (some q) b = some r) :
    bussContinue M w t (some p) (a + b) = some r := by
  rw [takeContinue_append, h, h']

private def takeAt (C : ℕ) (address : List Bool) (e mirror addrHead : ℕ)
    (q out : List Bool) (rp : ℕ) (phase : TakeState C) :
    HolzerLogtimeConfig (bussFieldTake C) :=
  takeConfig C address q out e mirror addrHead rp q.length phase

private theorem takeBit_last (q : List Bool) :
    takeBit (takeTape q (q.length - 1)) = q.getLast?.getD false := by
  rw [takeTape, ← List.getLast?_eq_getElem?]
  cases q.getLast? <;> rfl

private theorem takePair {C : ℕ} (w address q out : List Bool)
    (time e mirror addrHead rp : ℕ) (s sr s' : TakeState C) (mv : Move)
    (hprep : takeCommand s (bussRulerIndexTape e rp) (takeTape q q.length) =
      some ⟨sr, .stay, .left, none⟩)
    (hread : takeCommand sr (bussRulerIndexTape e rp) (takeTape q (q.length - 1)) =
      some ⟨s', mv, .stay, some (q.getLast?.getD false)⟩) :
    bussContinue (bussFieldTake C) w time (some (takeAt C address e mirror addrHead q out rp s)) 2 =
      some (takeAt C address e mirror addrHead q.dropLast (out ++ [q.getLast?.getD false])
        (mv.apply rp) s') := by
  have h₁ := takeStep w address q out time e mirror addrHead rp q.length s
    ⟨sr, .stay, .left, none⟩ hprep (by simp)
  have h₂ := takeStep w address q out (time + 1) e mirror addrHead rp (q.length - 1) sr
    ⟨s', mv, .stay, some (q.getLast?.getD false)⟩ hread (fun _ => rfl)
  have hh : (q.dropLast).length = q.length - 1 := List.length_dropLast
  have hs : bussStep (bussFieldTake C) w time (takeAt C address e mirror addrHead q out rp s) =
      some (takeConfig C address q out e mirror addrHead rp (q.length - 1) sr) := by
    simpa [takeAt, Move.apply] using h₁
  rw [takeContinue_step hs 1]
  simpa [takeAt, bussContinue, Move.apply, hh] using h₂

private theorem takePairs {C : ℕ} (w address : List Bool) (e mirror addrHead max : ℕ)
    (rp : ℕ → ℕ) (phase : ℕ → TakeState C)
    (hpair : ∀ j, j + 1 ≤ max → ∀ time q out,
      bussContinue (bussFieldTake C) w time
          (some (takeAt C address e mirror addrHead q out (rp (j + 1)) (phase (j + 1)))) 2 =
        some (takeAt C address e mirror addrHead q.dropLast
          (out ++ [q.getLast?.getD false]) (rp j) (phase j))) :
    ∀ j, j ≤ max → ∀ time q out,
      bussContinue (bussFieldTake C) w time
          (some (takeAt C address e mirror addrHead q out (rp j) (phase j))) (2 * j) =
        some (takeAt C address e mirror addrHead (q.take (q.length - j))
          (out ++ bussFieldBits q j) (rp 0) (phase 0)) := by
  intro j
  induction j with
  | zero => intro _ time q out; simp [bussContinue, bussFieldBits]
  | succ j ih =>
      intro hj time q out
      have hs := hpair j hj time q out
      have ht := ih (Nat.le_of_succ_le hj) (time + 2) q.dropLast (out ++ [q.getLast?.getD false])
      have hu := takeContinue_chain hs ht
      rw [show 2 * (j + 1) = 2 + 2 * j by omega]
      simpa only [fieldDrop_take, bussFieldBits_succ, List.append_assoc, List.cons_append,
        List.nil_append] using hu

private theorem takeRuler_run {C : ℕ} (w address q out : List Bool) (e mirror addrHead time : ℕ) :
    bussContinue (bussFieldTake C) w time
      (some (takeAt C address e mirror addrHead q out e takeRuler)) (2 * e) =
        some (takeAt C address e mirror addrHead (q.take (q.length - e))
          (out ++ bussFieldBits q e) 0 takeRuler) := by
  apply takePairs w address e mirror addrHead e id (fun _ => takeRuler) ?_ e le_rfl time q out
  intro j hj time q out
  have hmark : bussRulerIndexTape e (j + 1) = some (.inl false) := by
    simp [bussRulerIndexTape, hj]
  apply takePair w address q out time e mirror addrHead (j + 1)
    takeRuler takeRulerRead takeRuler .left
  · rw [hmark]
    rfl
  · change some (⟨takeRuler, .left, .stay, some (takeBit (takeTape q (q.length - 1)))⟩ :
      TakeCommand C) = _
    rw [takeBit_last]

private def takeTailPhase (C j : ℕ) : TakeState C :=
  takeTail ⟨j % (C + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩

private theorem takeTail_run (C : ℕ) (w address q out : List Bool) (e mirror addrHead time : ℕ) :
    bussContinue (bussFieldTake C) w time
      (some (takeAt C address e mirror addrHead q out 0 (takeTailPhase C C))) (2 * C) =
        some (takeAt C address e mirror addrHead (q.take (q.length - C))
          (out ++ bussFieldBits q C) 0 (takeTailPhase C 0)) := by
  apply takePairs w address e mirror addrHead C (fun _ => 0) (takeTailPhase C) ?_ C le_rfl time q out
  intro j hj time q out
  let jf : Fin (C + 1) := ⟨j, by omega⟩
  let jp : Fin (C + 1) := ⟨j + 1, Nat.succ_lt_succ hj⟩
  have hjf : takeTailPhase C j = takeTail jf := by
    unfold takeTailPhase
    congr 1
    exact Fin.ext (Nat.mod_eq_of_lt jf.isLt)
  have hjp : takeTailPhase C (j + 1) = takeTail jp := by
    unfold takeTailPhase
    congr 1
    exact Fin.ext (Nat.mod_eq_of_lt jp.isLt)
  rw [hjf, hjp]
  apply takePair w address q out time e mirror addrHead 0
    (takeTail jp) (takeTailRead jf) (takeTail jf) .stay
  · simp [takeCommand, takeTail, takeTailRead, jp, jf]
  · change some (⟨takeTail jf, .stay, .stay, some (takeBit (takeTape q (q.length - 1)))⟩ :
      TakeCommand C) = _
    rw [takeBit_last]

private theorem takeRestore_run {C : ℕ} (w address q out : List Bool) (e mirror addrHead : ℕ) :
    ∀ j : ℕ, j ≤ e + 1 → ∀ time,
      bussContinue (bussFieldTake C) w time
        (some (takeAt C address e mirror addrHead q out (e + 1 - j) takeRestore)) (j + 1) =
        some (takeAt C address e mirror addrHead q out (e + 1) takeExit) := by
  intro j
  induction j with
  | zero =>
      intro _ time
      have hmark : bussRulerIndexTape e (e + 1) = none := by
        simp [bussRulerIndexTape]
      have hs := takeStep (C := C) w address q out time e mirror addrHead (e + 1) q.length takeRestore
        ⟨takeExit, .stay, .stay, none⟩ (by rw [hmark]; rfl) (by simp)
      simpa [takeAt, bussContinue, Move.apply] using hs
  | succ j ih =>
      intro hj time
      let p := e + 1 - (j + 1)
      have hp : p ≤ e := by dsimp [p]; omega
      have hmark : bussRulerIndexTape e p ≠ none := by
        by_cases hz : p = 0 <;> simp [bussRulerIndexTape, hp, hz]
      have hs := takeStep (C := C) w address q out time e mirror addrHead p q.length takeRestore
        ⟨takeRestore, .right, .stay, none⟩ (by simp [takeCommand, takeRestore, hmark]) (by simp)
      have he : p + 1 = e + 1 - j := by dsimp [p]; omega
      have hs' : bussStep (bussFieldTake C) w time
          (takeAt C address e mirror addrHead q out p takeRestore) =
          some (takeAt C address e mirror addrHead q out (e + 1 - j) takeRestore) := by
        simpa [takeAt, Move.apply, he] using hs
      exact (takeContinue_step hs' (j + 1)).trans (ih (Nat.le_of_succ_le hj) (time + 1))

private theorem takeOne {C : ℕ} (w address q out : List Bool)
    (time e mirror addrHead rp : ℕ) (s s' : TakeState C) (mv : Move)
    (h : takeCommand s (bussRulerIndexTape e rp) (takeTape q q.length) =
      some ⟨s', mv, .stay, none⟩) :
    bussContinue (bussFieldTake C) w time
      (some (takeAt C address e mirror addrHead q out rp s)) 1 =
        some (takeAt C address e mirror addrHead q out (mv.apply rp) s') := by
  have hs := takeStep w address q out time e mirror addrHead rp q.length s
    ⟨s', mv, .stay, none⟩ h (by simp)
  simpa [takeAt, bussContinue, Move.apply] using hs

/-- The pass appends its field in two actions per digit, plus a ruler rewind and
four fixed actions. Its cost is independent of the preceding output length. -/
theorem bussFieldTake_append_run (C : ℕ) (w address q out : List Bool)
    (time e mirror addrHead : ℕ) :
    bussContinue (bussFieldTake C) w time
        (some (bussFieldTakeEntryAppend C address q out e mirror addrHead)) (3 * e + 2 * C + 4) =
      some (bussFieldTakeExitAppend C address q out e mirror addrHead) := by
  let p := q.take (q.length - e)
  let bits := out ++ bussFieldBits q e
  have hi : bussContinue (bussFieldTake C) w time
      (some (bussFieldTakeEntryAppend C address q out e mirror addrHead)) 1 =
        some (takeAt C address e mirror addrHead q out e takeRuler) := by
    simpa [bussFieldTakeEntryAppend, takeAt, Move.apply] using
      takeOne w address q out time e mirror addrHead (e + 1) takeEnter takeRuler .left rfl
  have h₁ := takeContinue_chain hi (takeRuler_run w address q out e mirror addrHead (time + 1))
  have hd := takeOne w address p bits (time + (1 + 2 * e)) e mirror addrHead 0 takeRuler
    (takeTailPhase C C) .stay (by
      simp [takeCommand, takeRuler, takeTailPhase, bussRulerIndexTape,
        Nat.mod_eq_of_lt (Nat.lt_succ_self C)])
  have h₂ := takeContinue_chain h₁ hd
  have h₃ := takeContinue_chain h₂
    (takeTail_run C w address p bits e mirror addrHead (time + (1 + 2 * e + 1)))
  let rest := p.take (p.length - C)
  let emitted := bits ++ bussFieldBits p C
  have hr := takeOne w address rest emitted (time + (1 + 2 * e + 1 + 2 * C))
    e mirror addrHead 0 (takeTailPhase C 0) takeRestore .right (by
      simp [takeCommand, takeTailPhase, takeTail])
  have h₄ := takeContinue_chain h₃ hr
  have hback := takeRestore_run (C := C) w address rest emitted e mirror addrHead e
    (Nat.le_succ e) (time + (1 + 2 * e + 1 + 2 * C + 1))
  rw [show e + 1 - e = 1 by omega] at hback
  have h₅ := takeContinue_chain h₄ hback
  rw [show 3 * e + 2 * C + 4 = 1 + 2 * e + 1 + 2 * C + 1 + (e + 1) by omega]
  have hp : p.length = q.length - e := by
    unfold p
    rw [List.length_take, min_eq_left (Nat.sub_le _ _)]
  have hrest : rest = q.take (q.length - (e + C)) := by
    change p.take (p.length - C) = q.take (q.length - (e + C))
    rw [hp]
    change (q.take (q.length - e)).take (q.length - e - C) = q.take (q.length - (e + C))
    rw [List.take_take, min_eq_left (Nat.sub_le _ _)]
    congr 1
    omega
  have hout : emitted = out ++ bussFieldBits q (e + C) := by
    unfold emitted bits p
    rw [bussFieldBits_append q e C, List.append_assoc]
  simpa only [Move.apply, Nat.add_zero, hrest, hout, takeAt, bussFieldTakeExitAppend] using h₅

/-- The field pass on an initially empty output tape. -/
theorem bussFieldTake_run (C : ℕ) (w address q : List Bool) (time e mirror addrHead : ℕ) :
    bussContinue (bussFieldTake C) w time
        (some (bussFieldTakeEntry C address q e mirror addrHead)) (3 * e + 2 * C + 4) =
      some (bussFieldTakeExit C address q e mirror addrHead) :=
  bussFieldTake_append_run C w address q [] time e mirror addrHead

/-- The ruler is restored and the quotient and field heads are at their right boundaries. -/
theorem bussFieldTakeExit_heads (C : ℕ) (address q : List Bool) (e mirror addrHead : ℕ) :
    let z := bussFieldTakeExit C address q e mirror addrHead
    z.head 0 = e + 1 ∧ z.head 4 = q.length - (e + C) ∧ z.head 5 = e + C := by
  change e + 1 = e + 1 ∧ (q.take (q.length - (e + C))).length = q.length - (e + C) ∧
    (bussFieldBits q (e + C)).length = e + C
  simp [bussFieldBits, List.length_take]

/-- The exit configuration has a blocked control state. -/
theorem bussFieldTake_exit_blocked_append (C : ℕ) (w address q out : List Bool)
    (time e mirror addrHead : ℕ) :
    holzerLogtimeAction (bussFieldTake C) w time
      (bussFieldTakeExitAppend C address q out e mirror addrHead) = none := by
  simp only [holzerLogtimeAction, bussFieldTakeExitAppend, takeConfig, bussFieldTake,
    Equiv.symm_apply_apply, takeExit, takeCommand, Option.map_none]

/-- The exit from an initially empty output tape is blocked. -/
theorem bussFieldTake_exit_blocked (C : ℕ) (w address q : List Bool) (time e mirror addrHead : ℕ) :
    holzerLogtimeAction (bussFieldTake C) w time (bussFieldTakeExit C address q e mirror addrHead) =
      none := by
  simp only [holzerLogtimeAction, bussFieldTakeExit, bussFieldTakeExitAppend, takeConfig, bussFieldTake,
    Equiv.symm_apply_apply, takeExit, takeCommand, Option.map_none]


end

end Agafonov.Closing.Holzer2
