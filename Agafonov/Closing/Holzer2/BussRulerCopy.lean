module
public import Agafonov.Closing.Holzer2.BussComposition
public import Agafonov.Closing.Holzer2.BussLengthRuler
@[expose] public section

/-!
# Copying a Buss field with the length ruler

Holzer (2002), Lemma 7, and Buss (1987), Sections 2–3.
Each zero on the ruler pays for one rightward copy, and two
additional copies are counted in finite control. The return sweep
restores the ruler head without changing any tape cells.
-/

namespace Agafonov.Closing.Holzer2

open Agafonov.Holzer Agafonov.Holzer.Logspace

abbrev CopyCell := Option (Bool ⊕ Fin 1)

def rulerCopyCommand (s : Fin 6) (seen : CopyCell) :
    Option (Fin 6 × Move × Bool) :=
  if s = 0 then some (1, .left, false)
  else if s = 1 then
    if seen = some (.inl false) then some (1, .left, true)
    else some (2, .stay, false)
  else if s = 2 then some (3, .stay, true)
  else if s = 3 then some (4, .stay, true)
  else if s = 4 then
    if seen = none then some (5, .stay, false) else some (4, .right, false)
  else none

def rulerCopyActions {t : ℕ} (src dst : Fin (t + 2))
    (seen : Fin (t + 2) → CopyCell) (rm : Move) (copy : Bool)
    (i : Fin (t + 2)) : CopyCell × Move :=
  if i = 0 then (seen i, rm)
  else if i = src then (seen i, if copy then .right else .stay)
  else if i = dst then
    (if copy then seen src else seen i, if copy then .right else .stay)
  else (seen i, .stay)

/-- Copy the ruler-width field between two chosen tapes, in tape order. -/
abbrev bussRulerCopy {t : ℕ} (src dst : Fin (t + 2)) : BussRoutine 1 t 6 where
  start := fun _ => 0
  accept := fun s => decide (s = 5)
  query := fun _ => false
  next := fun s seen _ => (rulerCopyCommand s (seen 0)).map
    (fun (p, rm, copy) => (p, rulerCopyActions src dst seen rm copy))

/-- Overwrite only the prefix occupied by the copied bits. -/
def bussRulerCopyOverlay (prior : ℕ → Option (Bool ⊕ Fin 1)) (written : List Bool)
    (i : ℕ) : Option (Bool ⊕ Fin 1) :=
  if i < written.length then written[i]?.map Sum.inl else prior i

private theorem rulerCopyOverlay_push (prior : ℕ → CopyCell) (written : List Bool)
    (b : Bool) :
    Function.update (bussRulerCopyOverlay prior written) written.length (some (.inl b)) =
      bussRulerCopyOverlay prior (written ++ [b]) := by
  funext i
  rcases lt_trichotomy i written.length with hi | rfl | hi
  · have hlt : i < (written ++ [b]).length := by
      rw [List.length_append, List.length_singleton]
      omega
    rw [Function.update_of_ne hi.ne, bussRulerCopyOverlay, ite_eq_left hi, bussRulerCopyOverlay,
      ite_eq_left hlt, List.getElem?_append_left hi]
  · have hlt : written.length < (written ++ [b]).length := by
      rw [List.length_append, List.length_singleton]
      omega
    rewrite [Function.update_self, bussRulerCopyOverlay, ite_eq_left hlt, List.getElem?_append_right le_rfl,
      Nat.sub_self]
    rfl
  · have hn : ¬ i < (written ++ [b]).length := by
      rw [List.length_append, List.length_singleton]
      omega
    rw [Function.update_of_ne hi.ne', bussRulerCopyOverlay, ite_eq_right (Nat.not_lt_of_ge hi.le),
      bussRulerCopyOverlay, ite_eq_right hn]

def rulerCopyAt {t : ℕ} (src dst : Fin (t + 2))
    (heads : Fin (t + 2) → ℕ) (cells : Fin (t + 2) → ℕ → CopyCell)
    (rp : ℕ) (written : List Bool) (s : Fin 6) :
    HolzerLogtimeConfig (bussRulerCopy src dst).toMachine :=
  ⟨s, fun i => if i = 0 then rp else if i = src then heads src + written.length
      else if i = dst then written.length else heads i,
    fun i => if i = dst then bussRulerCopyOverlay (cells dst) written else cells i⟩

/-- Enter on the supplied tapes with no head or cell changes. -/
def bussRulerCopyEntry {t : ℕ} (src dst : Fin (t + 2))
    (heads : Fin (t + 2) → ℕ) (cells : Fin (t + 2) → ℕ → Option (Bool ⊕ Fin 1)) :
    HolzerLogtimeConfig (bussRulerCopy src dst).toMachine :=
  ⟨0, heads, cells⟩

/-- The exit restores the ruler and records precisely the destination overlay. -/
def bussRulerCopyExit {t : ℕ} (src dst : Fin (t + 2))
    (heads : Fin (t + 2) → ℕ) (cells : Fin (t + 2) → ℕ → Option (Bool ⊕ Fin 1))
    (bits : List Bool) : HolzerLogtimeConfig (bussRulerCopy src dst).toMachine :=
  rulerCopyAt src dst heads cells (heads 0) bits 5

private theorem rulerCopyConfig_eq {M : HolzerLogtimeMachine} {z z' : HolzerLogtimeConfig M}
    (hs : z.state = z'.state) (hh : z.head = z'.head) (hc : z.cells = z'.cells) : z = z' := by
  cases z
  cases z'
  cases hs
  cases hh
  cases hc
  rfl

private def rulerCopySeen {M : HolzerLogtimeMachine} (z : HolzerLogtimeConfig M)
    (i : Fin (M.tapes + 2)) : Option (Bool ⊕ Fin M.alphabet) :=
  z.cells i (z.head i)

private theorem rulerCopyStep {t : ℕ} (src dst : Fin (t + 2))
    (hs : src ≠ 0) (hd : dst ≠ 0) (hsd : src ≠ dst)
    (w : List Bool) (time e rp : ℕ) (heads : Fin (t + 2) → ℕ)
    (cells : Fin (t + 2) → ℕ → CopyCell) (hc : cells 0 = bussRulerIndexTape e)
    (written : List Bool) (s s' : Fin 6) (rm : Move) (copy bit : Bool)
    (hcmd : rulerCopyCommand s (bussRulerIndexTape e rp) = some (s', rm, copy))
    (hbit : copy = true → cells src (heads src + written.length) = some (.inl bit)) :
    bussStep (bussRulerCopy src dst).toMachine w time (rulerCopyAt src dst heads cells rp written s) =
      some (rulerCopyAt src dst heads cells (rm.apply rp)
        (if copy then written ++ [bit] else written) s') := by
  let z := rulerCopyAt src dst heads cells rp written s
  let seen := rulerCopySeen z
  have hseen0 : seen 0 = bussRulerIndexTape e rp := by
    simp only [seen, rulerCopySeen, z, rulerCopyAt, ite_eq_right hd.symm, ite_true, hc]
  have hseenS (h : copy = true) : seen src = some (.inl bit) := by
    simpa only [seen, rulerCopySeen, z, rulerCopyAt, ite_eq_right hs, ite_eq_right hsd, ite_true] using hbit h
  have ha : holzerLogtimeAction (bussRulerCopy src dst).toMachine w time z =
      some (s', rulerCopyActions src dst seen rm copy) := by
    change (rulerCopyCommand s (seen 0)).map
        (fun (p, rm, copy) => (p, rulerCopyActions src dst seen rm copy)) = _
    rewrite [hseen0, hcmd]
    rfl
  rw [bussStep, ha]
  apply congrArg some
  change bussWrite (bussRulerCopy src dst).toMachine s' (rulerCopyActions src dst seen rm copy) z = _
  refine rulerCopyConfig_eq ?_ ?_ ?_
  · rfl
  · funext i
    by_cases h0 : i = 0
    · subst i
      simp only [bussWrite, rulerCopyActions, z, rulerCopyAt, ite_true]
    by_cases hsrc : i = src
    · subst i
      simp only [bussWrite, rulerCopyActions, z, rulerCopyAt, ite_eq_right hs, ite_true]
      cases copy with
      | false => rfl
      | true => simp only [ite_true, Move.apply, List.length_append, List.length_singleton, Nat.add_assoc]
    by_cases hdst : i = dst
    · subst i
      simp only [bussWrite, rulerCopyActions, z, rulerCopyAt, ite_eq_right hd, ite_eq_right hsd.symm, ite_true]
      cases copy with
      | false => rfl
      | true => simp only [ite_true, Move.apply, List.length_append, List.length_singleton]
    · simp only [bussWrite, rulerCopyActions, z, rulerCopyAt, ite_eq_right h0, ite_eq_right hsrc, ite_eq_right hdst,
        Move.apply]
  · funext i
    by_cases hi : i = dst
    · subst i
      simp only [bussWrite, z, rulerCopyAt, ite_eq_right hd, ite_eq_right hsd.symm, ite_true]
      cases copy with
      | false =>
        change Function.update (bussRulerCopyOverlay (cells dst) written) written.length
          ((rulerCopyActions src dst seen rm false dst).1) = bussRulerCopyOverlay (cells dst) written
        rw [show (rulerCopyActions src dst seen rm false dst).1 = seen dst by
          simp only [rulerCopyActions, ite_eq_right hd, ite_eq_right hsd.symm, ite_true, Bool.false_eq_true, ite_false]]
        have hseenD : seen dst =
            bussRulerCopyOverlay (cells dst) written written.length := by
          simp [seen, rulerCopySeen, z, rulerCopyAt, hd, hsd.symm]
        rw [hseenD]
        exact Function.update_eq_self _ _
      | true =>
        change Function.update (bussRulerCopyOverlay (cells dst) written) written.length
          ((rulerCopyActions src dst seen rm true dst).1) =
          bussRulerCopyOverlay (cells dst) (written ++ [bit])
        rw [show (rulerCopyActions src dst seen rm true dst).1 = seen src by
          simp only [rulerCopyActions, ite_eq_right hd, ite_eq_right hsd.symm, ite_true], hseenS rfl]
        exact rulerCopyOverlay_push _ _ _
    · have hsame : (rulerCopyActions src dst seen rm copy i).1 = seen i := by
        by_cases h0 : i = 0
        · rw [rulerCopyActions, ite_eq_left h0]
        · by_cases hsrc : i = src
          · rw [rulerCopyActions, ite_eq_right h0, ite_eq_left hsrc]
          · rw [rulerCopyActions, ite_eq_right h0, ite_eq_right hsrc, ite_eq_right hi]
      have hcells : z.cells i = cells i := by
        change (if i = dst then bussRulerCopyOverlay (cells dst) written else cells i) = cells i
        rw [ite_eq_right hi]
      change Function.update (z.cells i) (z.head i) ((rulerCopyActions src dst seen rm copy i).1) =
        (if i = dst then bussRulerCopyOverlay (cells dst) (if copy then written ++ [bit] else written)
          else cells i)
      rw [hsame, ite_eq_right hi, ← hcells]
      exact Function.update_eq_self _ _

private theorem rulerCopyFirst {M : HolzerLogtimeMachine} {w : List Bool} {time : ℕ}
    {z z' : HolzerLogtimeConfig M} (h : bussStep M w time z = some z') (steps : ℕ) :
    bussContinue M w time (some z) (steps + 1) =
      bussContinue M w (time + 1) (some z') steps := by
  rw [bussContinue_first, Option.bind_some, h]

private theorem rulerCopyRead {t : ℕ} (src : Fin (t + 2))
    (heads : Fin (t + 2) → ℕ) (cells : Fin (t + 2) → ℕ → CopyCell)
    (bits written rest : List Bool) (b : Bool)
    (hsrc : ∀ i < bits.length, cells src (heads src + i) = bits[i]?.map Sum.inl)
    (hparts : bits = written ++ b :: rest) :
    cells src (heads src + written.length) = some (.inl b) := by
  have hlt : written.length < bits.length := by
    rw [hparts, List.length_append, List.length_cons]
    omega
  rewrite [hsrc _ hlt, hparts, List.getElem?_append_right le_rfl, Nat.sub_self]
  rfl

section

variable {t : ℕ} (src dst : Fin (t + 2)) (hs : src ≠ 0) (hd : dst ≠ 0)
    (hsd : src ≠ dst) (w : List Bool) (e : ℕ)
    (heads : Fin (t + 2) → ℕ) (cells : Fin (t + 2) → ℕ → CopyCell)
    (hc : cells 0 = bussRulerIndexTape e)

include hs hd hsd hc

private theorem rulerCopyRestore (written : List Bool) :
    ∀ j, j ≤ e + 1 → ∀ time,
      bussContinue (bussRulerCopy src dst).toMachine w time
        (some (rulerCopyAt src dst heads cells (e + 1 - j) written 4)) (j + 1) =
      some (rulerCopyAt src dst heads cells (e + 1) written 5) := by
  intro j
  induction j with
  | zero =>
    intro _ time
    have hblank : bussRulerIndexTape e (e + 1) = none := by
      rw [bussRulerIndexTape, ite_eq_right (Nat.succ_ne_zero e), ite_eq_right (by omega)]
    have ha := rulerCopyStep src dst hs hd hsd w time e (e + 1) heads cells hc
      written 4 5 .stay false false (by
        rewrite [hblank]
        rfl)
      (fun h => (Bool.false_ne_true h).elim)
    simpa only [bussContinue, Option.bind_some, Nat.add_zero, Nat.sub_zero, Move.apply,
      Bool.false_eq_true, ite_false] using ha
  | succ j ih =>
    intro hj time
    let p := e + 1 - (j + 1)
    have hpe : p ≤ e := by dsimp [p]; omega
    have hnext : p + 1 = e + 1 - j := by dsimp [p]; omega
    have hnonblank : bussRulerIndexTape e p ≠ none := by
      by_cases hzero : p = 0
      · rw [bussRulerIndexTape, ite_eq_left hzero]
        intro h
        cases h
      · rw [bussRulerIndexTape, ite_eq_right hzero, ite_eq_left hpe]
        intro h
        cases h
    have ha := rulerCopyStep src dst hs hd hsd w time e p heads cells hc
      written 4 4 .right false false (by simp [rulerCopyCommand, hnonblank])
      (fun h => (Bool.false_ne_true h).elim)
    have ha' : bussStep (bussRulerCopy src dst).toMachine w time
        (rulerCopyAt src dst heads cells (e + 1 - (j + 1)) written 4) =
      some (rulerCopyAt src dst heads cells (e + 1 - j) written 4) := by
        simpa only [Move.apply, hnext, Bool.false_eq_true, ite_false] using ha
    exact (rulerCopyFirst ha' (j + 1)).trans (ih (Nat.le_of_succ_le hj) (time + 1))

variable (bits : List Bool)
variable (hsrc : ∀ i < bits.length, cells src (heads src + i) = bits[i]?.map Sum.inl)

include hsrc

private theorem rulerCopyTail (written : List Bool) (a b : Bool) (time : ℕ)
    (hparts : bits = written ++ [a, b]) :
    bussContinue (bussRulerCopy src dst).toMachine w time
        (some (rulerCopyAt src dst heads cells 0 written 1)) (e + 5) =
      some (rulerCopyAt src dst heads cells (e + 1) bits 5) := by
  have hSwitch : bussStep (bussRulerCopy src dst).toMachine w time
      (rulerCopyAt src dst heads cells 0 written 1) =
      some (rulerCopyAt src dst heads cells 0 written 2) :=
    rulerCopyStep src dst hs hd hsd w time e 0 heads cells hc written 1 2 .stay false false
      rfl (fun h => (Bool.false_ne_true h).elim)
  have hfirst := rulerCopyRead src heads cells bits written [b] a hsrc hparts
  have hA : bussStep (bussRulerCopy src dst).toMachine w (time + 1)
      (rulerCopyAt src dst heads cells 0 written 2) =
      some (rulerCopyAt src dst heads cells 0 (written ++ [a]) 3) :=
    rulerCopyStep src dst hs hd hsd w (time + 1) e 0 heads cells hc written 2 3 .stay true a
      rfl (fun _ => hfirst)
  have hparts' : bits = (written ++ [a]) ++ [b] := by
    rw [List.append_assoc]
    exact hparts
  have hsecond := rulerCopyRead src heads cells bits (written ++ [a]) [] b hsrc hparts'
  have hB : bussStep (bussRulerCopy src dst).toMachine w (time + 1 + 1)
      (rulerCopyAt src dst heads cells 0 (written ++ [a]) 3) =
      some (rulerCopyAt src dst heads cells 0 (written ++ [a] ++ [b]) 4) :=
    rulerCopyStep src dst hs hd hsd w (time + 1 + 1) e 0 heads cells hc (written ++ [a]) 3 4
      .stay true b rfl (fun _ => hsecond)
  rw [show e + 5 = (e + 1 + 1) + 1 + 1 + 1 by omega, rulerCopyFirst hSwitch,
    rulerCopyFirst hA, rulerCopyFirst hB, ← hparts']
  simpa only [Nat.sub_self] using rulerCopyRestore src dst hs hd hsd w e heads cells hc bits
    (e + 1) le_rfl (time + 1 + 1 + 1)

private theorem rulerCopyScan : ∀ j, j ≤ e → ∀ (time : ℕ) (written rest : List Bool),
    bits = written ++ rest → rest.length = j + 2 →
    bussContinue (bussRulerCopy src dst).toMachine w time
        (some (rulerCopyAt src dst heads cells j written 1)) (j + e + 5) =
      some (rulerCopyAt src dst heads cells (e + 1) bits 5) := by
  intro j
  induction j with
  | zero =>
    intro _ time written rest hparts hlen
    cases rest with
    | nil => simp at hlen
    | cons a rest =>
      cases rest with
      | nil => simp at hlen
      | cons b rest =>
        have hnil : rest = [] := by
          cases rest with
          | nil => rfl
          | cons c tail => simp at hlen
        subst rest
        simpa only [Nat.zero_add] using rulerCopyTail src dst hs hd hsd w e heads cells hc
          bits hsrc written a b time hparts
  | succ j ih =>
    intro hj time written rest hparts hlen
    cases rest with
    | nil => simp at hlen
    | cons bit rest =>
      have hbit := rulerCopyRead src heads cells bits written rest bit hsrc hparts
      have hseen : bussRulerIndexTape e (j + 1) = some (.inl false) := by
        rw [bussRulerIndexTape, ite_eq_right (Nat.succ_ne_zero j), ite_eq_left hj]
      have ha := rulerCopyStep src dst hs hd hsd w time e (j + 1) heads cells hc
        written 1 1 .left true bit (by
          rewrite [hseen]
          rfl) (fun _ => hbit)
      have ha' : bussStep (bussRulerCopy src dst).toMachine w time
          (rulerCopyAt src dst heads cells (j + 1) written 1) =
        some (rulerCopyAt src dst heads cells j (written ++ [bit]) 1) := by
        simpa only [Move.apply, Nat.add_sub_cancel, ite_true] using ha
      have hparts' : bits = (written ++ [bit]) ++ rest := by
        simpa only [List.append_assoc, List.cons_append, List.nil_append] using hparts
      have hlen' : rest.length = j + 2 := by
        simp only [List.length_cons] at hlen
        omega
      rw [show (j + 1) + e + 5 = (j + e + 5) + 1 by omega, rulerCopyFirst ha']
      exact ih (Nat.le_of_succ_le hj) (time + 1) (written ++ [bit]) rest hparts' hlen'

/-- A field of width `e + 2` is copied in order in exactly `2e + 6`
steps. Only its destination prefix is overwritten. -/
theorem bussRulerCopy_run (time : ℕ) (hhead : heads 0 = e + 1) (hdst : heads dst = 0)
    (hlen : bits.length = e + 2) :
    bussContinue (bussRulerCopy src dst).toMachine w time
      (some (bussRulerCopyEntry src dst heads cells)) (2 * e + 6) =
      some (bussRulerCopyExit src dst heads cells bits) := by
  have hin : rulerCopyAt src dst heads cells (e + 1) [] 0 =
      bussRulerCopyEntry src dst heads cells := by
    refine rulerCopyConfig_eq ?_ ?_ ?_
    · rfl
    · funext i
      by_cases h0 : i = 0
      · subst i
        simp [rulerCopyAt, bussRulerCopyEntry, hhead]
      · by_cases hS : i = src
        · subst i
          simp [rulerCopyAt, bussRulerCopyEntry, hs]
        · by_cases hD : i = dst
          · subst i
            simp [rulerCopyAt, bussRulerCopyEntry, hd, hsd.symm, hdst]
          · simp [rulerCopyAt, bussRulerCopyEntry, h0, hS, hD]
    · funext i
      by_cases hD : i = dst
      · subst i
        funext k
        simp [rulerCopyAt, bussRulerCopyEntry, bussRulerCopyOverlay]
      · simp [rulerCopyAt, bussRulerCopyEntry, hD]
  have he : bussStep (bussRulerCopy src dst).toMachine w time
      (rulerCopyAt src dst heads cells (e + 1) [] 0) =
      some (rulerCopyAt src dst heads cells e [] 1) := by
    simpa only [Move.apply, Nat.add_sub_cancel, Bool.false_eq_true, ite_false] using
      rulerCopyStep src dst hs hd hsd w time e (e + 1) heads cells hc [] 0 1 .left false false
        rfl (fun h => (Bool.false_ne_true h).elim)
  rw [← hin, show 2 * e + 6 = (e + e + 5) + 1 by omega, rulerCopyFirst he]
  simpa only [bussRulerCopyExit, hhead] using
    rulerCopyScan src dst hs hd hsd w e heads cells hc bits hsrc e le_rfl (time + 1) [] bits rfl hlen

end

/-- The finite exit control has no following transition. -/
theorem bussRulerCopy_exit_blocked {t : ℕ} (src dst : Fin (t + 2)) (w : List Bool) (time : ℕ)
    (heads : Fin (t + 2) → ℕ) (cells : Fin (t + 2) → ℕ → Option (Bool ⊕ Fin 1))
    (bits : List Bool) :
    holzerLogtimeAction (bussRulerCopy src dst).toMachine w time
      (bussRulerCopyExit src dst heads cells bits) = none := by
  rfl

/-- The ruler head is restored, both copying heads advance by the
field width, and only the destination prefix differs from the original. -/
theorem bussRulerCopy_exit_tapes {t : ℕ} (src dst : Fin (t + 2))
    (hs : src ≠ 0) (hd : dst ≠ 0) (hsd : src ≠ dst)
    (heads : Fin (t + 2) → ℕ) (cells : Fin (t + 2) → ℕ → Option (Bool ⊕ Fin 1))
    (bits : List Bool) :
    let z := bussRulerCopyExit src dst heads cells bits
    z.head 0 = heads 0 ∧ z.head src = heads src + bits.length ∧ z.head dst = bits.length ∧
      z.cells dst = bussRulerCopyOverlay (cells dst) bits ∧
      (∀ i, i ≠ src → i ≠ dst → z.head i = heads i) ∧
      ∀ i, i ≠ dst → z.cells i = cells i := by
  dsimp only [bussRulerCopyExit, rulerCopyAt]
  refine ⟨by simp, by simp [hs], by simp [hd, hsd.symm], by simp, ?_, ?_⟩
  · intro i hS hD
    by_cases h0 : i = 0
    · subst i
      simp
    · simp [h0, hS, hD]
  · intro i hi
    rw [ite_eq_right hi]


end Agafonov.Closing.Holzer2
