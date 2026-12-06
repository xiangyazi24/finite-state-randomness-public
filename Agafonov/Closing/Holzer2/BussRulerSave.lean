module
public import Agafonov.Closing.Holzer2.BussComposition
public import Agafonov.Closing.Holzer2.BussLengthRuler
@[expose] public section

/-!
# Saving the Buss length ruler on a work tape

Holzer (2002), Lemma 7, and Buss (1987), Sections 2–3.
The routine rewinds the ruler to its initial one and copies the
marked prefix to a fresh tape so the oracle tape can be reused.
-/

namespace Agafonov.Closing.Holzer2

open Agafonov.Holzer Agafonov.Holzer.Logspace

abbrev SaveCell := Option (Bool ⊕ Fin 1)

def rulerSaveCommand (phase : Fin 4) (seen : SaveCell) :
    Option (Fin 4 × Move × Bool) :=
  if phase = 0 then some (1, .left, false)
  else if phase = 1 then
    if seen = some (.inl true) then some (2, .stay, false)
    else some (1, .left, false)
  else if phase = 2 then
    if seen = none then some (3, .stay, false)
    else some (2, .right, true)
  else none

def rulerSaveActions {t : ℕ} (dst : Fin (t + 2))
    (seen : Fin (t + 2) → SaveCell) (move : Move) (copy : Bool) (i : Fin (t + 2)) :
    SaveCell × Move :=
  if i = 0 then (seen i, move)
  else if i = dst ∧ copy = true then (seen 0, .right)
  else (seen i, .stay)

/-- Save the ruler from tape zero onto the chosen work tape. -/
abbrev bussRulerSave {t : ℕ} (dst : Fin (t + 2)) : BussRoutine 1 t 4 where
  start := fun _ => 0
  accept := fun s => decide (s = 3)
  query := fun _ => false
  next := fun s seen _ => (rulerSaveCommand s (seen 0)).map
    (fun (p, move, copy) => (p, rulerSaveActions dst seen move copy))

private def rulerSavePrefix (e count i : ℕ) : SaveCell :=
  if i < count then bussRulerIndexTape e i else none

private theorem rulerSavePrefix_next (e count : ℕ) :
    Function.update (rulerSavePrefix e count) count (bussRulerIndexTape e count) =
      rulerSavePrefix e (count + 1) := by
  funext i
  by_cases he : i = count
  · subst i
    rw [Function.update_self, rulerSavePrefix, ite_eq_left (Nat.lt_succ_self count)]
  · rw [Function.update_of_ne he]
    have h : i < count + 1 ↔ i < count := by omega
    simp only [rulerSavePrefix, h]

private theorem rulerSavePrefix_all (e : ℕ) :
    rulerSavePrefix e (e + 1) = bussRulerIndexTape e := by
  funext i
  by_cases hi : i < e + 1
  · rw [rulerSavePrefix, ite_eq_left hi]
  · have hn : i ≠ 0 := by omega
    have hl : ¬ i ≤ e := by omega
    rw [rulerSavePrefix, ite_eq_right hi, bussRulerIndexTape, ite_eq_right hn, ite_eq_right hl]

private def rulerSaveAt {t : ℕ} (dst : Fin (t + 2))
    (heads : Fin (t + 2) → ℕ) (cells : Fin (t + 2) → ℕ → SaveCell)
    (e source count : ℕ) (s : Fin 4) : HolzerLogtimeConfig (bussRulerSave dst).toMachine :=
  ⟨s, fun i => if i = 0 then source else if i = dst then count else heads i,
    fun i => if i = dst then rulerSavePrefix e count else cells i⟩

/-- Enter with the supplied cells and head positions. -/
def bussRulerSaveEntry {t : ℕ} (dst : Fin (t + 2)) (heads : Fin (t + 2) → ℕ)
    (cells : Fin (t + 2) → ℕ → Option (Bool ⊕ Fin 1)) :
    HolzerLogtimeConfig (bussRulerSave dst).toMachine :=
  ⟨0, heads, cells⟩

/-- The copied ruler occupies the destination, with both heads at the
first blank. -/
def bussRulerSaveExit {t : ℕ} (dst : Fin (t + 2)) (heads : Fin (t + 2) → ℕ)
    (cells : Fin (t + 2) → ℕ → Option (Bool ⊕ Fin 1)) (e : ℕ) :
    HolzerLogtimeConfig (bussRulerSave dst).toMachine :=
  ⟨3, fun i => if i = 0 ∨ i = dst then e + 1 else heads i,
    fun i => if i = dst then bussRulerIndexTape e else cells i⟩

private theorem rulerSaveConfig_eq {M : HolzerLogtimeMachine} {c d : HolzerLogtimeConfig M}
    (hs : c.state = d.state) (hh : c.head = d.head) (hc : c.cells = d.cells) : c = d := by
  cases c
  cases d
  cases hs
  cases hh
  cases hc
  rfl

private theorem rulerSaveStep {t : ℕ} (dst : Fin (t + 2)) (hd : dst ≠ 0)
    (w : List Bool) (time e p j : ℕ)
    (heads : Fin (t + 2) → ℕ) (cells : Fin (t + 2) → ℕ → SaveCell)
    (hc : cells 0 = bussRulerIndexTape e) (s s' : Fin 4) (move : Move) (copy : Bool)
    (hcmd : rulerSaveCommand s (bussRulerIndexTape e p) = some (s', move, copy))
    (hpos : copy = true → p = j) :
    bussStep (bussRulerSave dst).toMachine w time (rulerSaveAt dst heads cells e p j s) =
      some (rulerSaveAt dst heads cells e (move.apply p) (j + copy.toNat) s') := by
  let z := rulerSaveAt dst heads cells e p j s
  let seen : Fin (t + 2) → SaveCell := fun i => z.cells i (z.head i)
  have hseen : seen 0 = bussRulerIndexTape e p := by
    simp only [seen, z, rulerSaveAt, ite_eq_right hd.symm, ite_true, hc]
  have ha : holzerLogtimeAction (bussRulerSave dst).toMachine w time z =
      some (s', rulerSaveActions dst seen move copy) := by
    change (rulerSaveCommand s (seen 0)).map
      (fun (phase, move, copy) => (phase, rulerSaveActions dst seen move copy)) = _
    rewrite [hseen, hcmd]
    rfl
  rw [bussStep, ha]
  apply congrArg some
  change bussWrite (bussRulerSave dst).toMachine s' (rulerSaveActions dst seen move copy) z = _
  refine rulerSaveConfig_eq ?_ ?_ ?_
  · rfl
  · funext i
    by_cases hz : i = 0
    · subst i
      simp only [bussWrite, rulerSaveActions, z, rulerSaveAt, ite_true]
    · by_cases hi : i = dst
      · subst i
        cases copy <;> simp [bussWrite, rulerSaveActions, z, rulerSaveAt, hd, Move.apply]
      · have hn : ¬ (i = dst ∧ copy = true) := fun h => hi h.1
        simp only [bussWrite, rulerSaveActions, z, rulerSaveAt, ite_eq_right hz, ite_eq_right hi, ite_eq_right hn, Move.apply]
  · funext i
    by_cases hi : i = dst
    · subst i
      simp only [bussWrite, z, rulerSaveAt, ite_eq_right hd, ite_true]
      cases copy with
      | false =>
        rw [show (rulerSaveActions dst seen move false dst).1 = seen dst by
          rw [rulerSaveActions, ite_eq_right hd, ite_eq_right (fun h => Bool.false_ne_true h.2)]]
        have hseenD : seen dst = rulerSavePrefix e j j := by
          simp [seen, z, rulerSaveAt, hd]
        rw [hseenD]
        exact Function.update_eq_self _ _
      | true =>
        rw [show (rulerSaveActions dst seen move true dst).1 = seen 0 by
          rw [rulerSaveActions, ite_eq_right hd, ite_eq_left (show dst = dst ∧ true = true from ⟨rfl, rfl⟩)],
          hseen, hpos rfl]
        exact rulerSavePrefix_next e j
    · have hstay : (rulerSaveActions dst seen move copy i).1 = seen i := by
        by_cases hz : i = 0
        · rw [rulerSaveActions, ite_eq_left hz]
        · have hn : ¬ (i = dst ∧ copy = true) := fun h => hi h.1
          rw [rulerSaveActions, ite_eq_right hz, ite_eq_right hn]
      have hcells : z.cells i = cells i := by
        change (if i = dst then rulerSavePrefix e j else cells i) = cells i
        rw [ite_eq_right hi]
      change Function.update (z.cells i) (z.head i) ((rulerSaveActions dst seen move copy i).1) =
        (if i = dst then rulerSavePrefix e (j + copy.toNat) else cells i)
      rw [hstay, ite_eq_right hi, ← hcells]
      exact Function.update_eq_self _ _

private theorem rulerSaveFirst {M : HolzerLogtimeMachine} {w : List Bool} {time : ℕ}
    {z z' : HolzerLogtimeConfig M} (h : bussStep M w time z = some z') (steps : ℕ) :
    bussContinue M w time (some z) (steps + 1) =
      bussContinue M w (time + 1) (some z') steps := by
  rw [bussContinue_first, Option.bind_some, h]

section

variable {t : ℕ} (dst : Fin (t + 2)) (hd : dst ≠ 0) (w : List Bool) (e : ℕ)
    (heads : Fin (t + 2) → ℕ) (cells : Fin (t + 2) → ℕ → SaveCell)
    (hc : cells 0 = bussRulerIndexTape e)

include hd hc

private theorem rulerSaveCopy_run : ∀ k, k ≤ e + 1 → ∀ time,
    bussContinue (bussRulerSave dst).toMachine w time
      (some (rulerSaveAt dst heads cells e (e + 1 - k) (e + 1 - k) 2)) (k + 1) =
    some (rulerSaveAt dst heads cells e (e + 1) (e + 1) 3) := by
  intro k
  induction k with
  | zero =>
    intro _ time
    have hblank : bussRulerIndexTape e (e + 1) = none := by
      rw [bussRulerIndexTape, ite_eq_right (Nat.succ_ne_zero e), ite_eq_right (by omega)]
    have ha := rulerSaveStep dst hd w time e (e + 1) (e + 1) heads cells hc
      2 3 .stay false (by
        rewrite [hblank]
        rfl) (fun h => (Bool.false_ne_true h).elim)
    simpa only [bussContinue, Option.bind_some, Nat.add_zero, Nat.sub_zero, Move.apply,
      Bool.toNat_false] using ha
  | succ k ih =>
    intro hk time
    let p := e + 1 - (k + 1)
    have hpe : p ≤ e := by dsimp [p]; omega
    have hnext : p + 1 = e + 1 - k := by dsimp [p]; omega
    have hnonblank : bussRulerIndexTape e p ≠ none := by
      by_cases hzero : p = 0
      · simp [bussRulerIndexTape, hzero]
      · simp [bussRulerIndexTape, hzero, hpe]
    have ha := rulerSaveStep dst hd w time e p p heads cells hc 2 2 .right true
      (by simp [rulerSaveCommand, hnonblank]) (fun _ => rfl)
    have ha' : bussStep (bussRulerSave dst).toMachine w time
        (rulerSaveAt dst heads cells e p p 2) =
        some (rulerSaveAt dst heads cells e (e + 1 - k) (e + 1 - k) 2) := by
      simpa only [Move.apply, Bool.toNat_true, hnext] using ha
    exact (rulerSaveFirst ha' (k + 1)).trans (ih (Nat.le_of_succ_le hk) (time + 1))

private theorem rulerSaveRewind_run : ∀ j, j ≤ e → ∀ time,
    bussContinue (bussRulerSave dst).toMachine w time
      (some (rulerSaveAt dst heads cells e j 0 1)) (j + e + 3) =
    some (rulerSaveAt dst heads cells e (e + 1) (e + 1) 3) := by
  intro j
  induction j with
  | zero =>
    intro _ time
    have ha : bussStep (bussRulerSave dst).toMachine w time
        (rulerSaveAt dst heads cells e 0 0 1) =
        some (rulerSaveAt dst heads cells e 0 0 2) :=
      rulerSaveStep dst hd w time e 0 0 heads cells hc 1 2 .stay false rfl
        (fun h => (Bool.false_ne_true h).elim)
    rw [show 0 + e + 3 = (e + 1 + 1) + 1 by omega, rulerSaveFirst ha]
    simpa only [Nat.sub_self] using
      rulerSaveCopy_run dst hd w e heads cells hc (e + 1) le_rfl (time + 1)
  | succ j ih =>
    intro hj time
    have hseen : bussRulerIndexTape e (j + 1) = some (.inl false) := by
      rw [bussRulerIndexTape, ite_eq_right (Nat.succ_ne_zero j), ite_eq_left hj]
    have ha : bussStep (bussRulerSave dst).toMachine w time
        (rulerSaveAt dst heads cells e (j + 1) 0 1) =
        some (rulerSaveAt dst heads cells e j 0 1) := by
      simpa only [Move.apply, Nat.add_sub_cancel, Bool.toNat_false, Nat.add_zero] using
        rulerSaveStep dst hd w time e (j + 1) 0 heads cells hc 1 1 .left false
          (by
            rewrite [hseen]
            rfl) (fun h => (Bool.false_ne_true h).elim)
    rw [show (j + 1) + e + 3 = (j + e + 3) + 1 by omega, rulerSaveFirst ha]
    exact ih (by omega) (time + 1)

/-- Saving a ruler of length (e+1) takes exactly (2e+4) steps. -/
theorem bussRulerSave_run (time : ℕ) (hhead : heads 0 = e + 1) (hdst : heads dst = 0)
    (hblank : cells dst = fun _ => none) :
    bussContinue (bussRulerSave dst).toMachine w time
      (some (bussRulerSaveEntry dst heads cells)) (2 * e + 4) =
    some (bussRulerSaveExit dst heads cells e) := by
  have hin : rulerSaveAt dst heads cells e (e + 1) 0 0 =
      bussRulerSaveEntry dst heads cells := by
    refine rulerSaveConfig_eq ?_ ?_ ?_
    · rfl
    · funext i
      by_cases hz : i = 0
      · subst i
        simp [rulerSaveAt, bussRulerSaveEntry, hhead]
      · by_cases hi : i = dst
        · subst i
          simp [rulerSaveAt, bussRulerSaveEntry, hd, hdst]
        · simp [rulerSaveAt, bussRulerSaveEntry, hz, hi]
    · funext i
      by_cases hi : i = dst
      · subst i
        funext k
        simp [rulerSaveAt, bussRulerSaveEntry, rulerSavePrefix, hblank]
      · simp [rulerSaveAt, bussRulerSaveEntry, hi]
  have hout : rulerSaveAt dst heads cells e (e + 1) (e + 1) 3 =
      bussRulerSaveExit dst heads cells e := by
    refine rulerSaveConfig_eq ?_ ?_ ?_
    · rfl
    · funext i
      by_cases hz : i = 0
      · simp [rulerSaveAt, bussRulerSaveExit, hz]
      · by_cases hi : i = dst
        · simp [rulerSaveAt, bussRulerSaveExit, hi]
        · simp [rulerSaveAt, bussRulerSaveExit, hz, hi]
    · simp only [rulerSaveAt, bussRulerSaveExit, rulerSavePrefix_all]
  have he : bussStep (bussRulerSave dst).toMachine w time
      (rulerSaveAt dst heads cells e (e + 1) 0 0) =
      some (rulerSaveAt dst heads cells e e 0 1) := by
    simpa only [Move.apply, Nat.add_sub_cancel, Bool.toNat_false, Nat.add_zero] using
      rulerSaveStep dst hd w time e (e + 1) 0 heads cells hc 0 1 .left false rfl
        (fun h => (Bool.false_ne_true h).elim)
  rw [← hin, ← hout, show 2 * e + 4 = (e + e + 3) + 1 by omega, rulerSaveFirst he]
  exact rulerSaveRewind_run dst hd w e heads cells hc e le_rfl (time + 1)

end

/-- The saved ruler configuration has no following transition. -/
theorem bussRulerSave_exit_blocked {t : ℕ} (dst : Fin (t + 2)) (w : List Bool) (time : ℕ)
    (heads : Fin (t + 2) → ℕ) (cells : Fin (t + 2) → ℕ → Option (Bool ⊕ Fin 1))
    (e : ℕ) :
    holzerLogtimeAction (bussRulerSave dst).toMachine w time
      (bussRulerSaveExit dst heads cells e) = none := by
  rfl

/-- The source and destination heads rest at the first blank.
The destination contains the ruler and each other tape retains its cells. -/
theorem bussRulerSave_exit_tapes {t : ℕ} (dst : Fin (t + 2)) (hd : dst ≠ 0)
    (heads : Fin (t + 2) → ℕ) (cells : Fin (t + 2) → ℕ → Option (Bool ⊕ Fin 1))
    (e : ℕ) :
    let z := bussRulerSaveExit dst heads cells e
    z.head 0 = e + 1 ∧ z.head dst = e + 1 ∧ z.cells 0 = cells 0 ∧
      z.cells dst = bussRulerIndexTape e ∧
      (∀ i, i ≠ 0 → i ≠ dst → z.head i = heads i) ∧
      ∀ i, i ≠ dst → z.cells i = cells i := by
  dsimp only [bussRulerSaveExit]
  refine ⟨by simp, by simp, by simp [hd.symm], by simp, ?_, ?_⟩
  · intro i hz hi
    simp [hz, hi]
  · intro i hi
    rw [ite_eq_right hi]


end Agafonov.Closing.Holzer2
