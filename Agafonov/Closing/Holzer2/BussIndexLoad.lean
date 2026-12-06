module
public import Agafonov.Closing.Holzer2.BussComposition
public import Agafonov.Closing.Holzer2.BussLengthRuler
public import Mathlib.Tactic.FinCases
@[expose] public section

/-! # Load a reversed field onto the random-access tape -/

namespace Agafonov.Closing.Holzer2

open Agafonov.Holzer Agafonov.Holzer.Logspace

abbrev IndexLoadCell := Option (Bool ⊕ Fin 1)
abbrev IndexLoadHeads := Fin 6 → ℕ
abbrev IndexLoadCells := Fin 6 → ℕ → IndexLoadCell

def indexLoadMoves (seen : Fin 6 → IndexLoadCell) (bit : Option Bool)
    (source target : Move) : Fin 6 → IndexLoadCell × Move :=
  fun i => if i = 0 then
      ((match bit with | some b => some (.inl b) | none => seen i), target)
    else (seen i, if i = 3 ∨ i = 4 then source else if i = 5 then target else .stay)

def indexLoadTable (state : Fin 3) (seen : Fin 6 → IndexLoadCell) :
    Option (Fin 3 × (Fin 6 → IndexLoadCell × Move)) :=
  if state = 0 then
    match seen 4 with
    | some (.inl b) => some (if seen 3 = some (.inr 0) then 1 else 0,
        indexLoadMoves seen (some b) .left .right)
    | _ => none
  else if state = 1 then some (2, indexLoadMoves seen none .stay .left)
  else none

/-- Read tape four leftward and write tape zero rightward. The origin mark
on tape three signals the last copy. The final step backs up tapes zero
and five onto the last digit. -/
abbrev bussIndexLoad : BussRoutine 1 4 3 where
  start := fun _ => 0
  accept := fun state => decide (state = 2)
  query := fun _ => false
  next := fun state seen _ => indexLoadTable state seen

def indexLoadConfig (heads : IndexLoadHeads) (cells : IndexLoadCells)
    (index : ℕ → IndexLoadCell) (p q : ℕ) (state : Fin 3) :
    HolzerLogtimeConfig bussIndexLoad.toMachine :=
  ⟨state, fun i => if i = 0 ∨ i = 5 then q else if i = 3 ∨ i = 4 then p else heads i,
    fun i => if i = 0 then index else cells i⟩

/-- Start with the source and old mirror heads at the last bit, and the
index and new mirror heads at the origin. -/
def bussIndexLoadEntry (heads : Fin 6 → ℕ) (cells : Fin 6 → ℕ → Option (Bool ⊕ Fin 1))
    (bits : List Bool) : HolzerLogtimeConfig bussIndexLoad.toMachine :=
  indexLoadConfig heads cells (cells 0) (bits.length - 1) 0 0

/-- The index holds the reversed source. The index and new mirror heads
are on the last digit. All tapes except the index retain their contents. -/
def bussIndexLoadExit (heads : Fin 6 → ℕ) (cells : Fin 6 → ℕ → Option (Bool ⊕ Fin 1))
    (bits : List Bool) : HolzerLogtimeConfig bussIndexLoad.toMachine :=
  indexLoadConfig heads cells (fun i => bits.reverse[i]?.map Sum.inl) 0 (bits.length - 1) 2

private theorem indexLoadConfig_eq {z v : HolzerLogtimeConfig bussIndexLoad.toMachine}
    (hs : z.state = v.state) (hh : z.head = v.head) (hc : z.cells = v.cells) : z = v := by
  cases z
  cases v
  cases hs
  cases hh
  cases hc
  rfl

private def indexLoadSeen (z : HolzerLogtimeConfig bussIndexLoad.toMachine) :
    Fin 6 → IndexLoadCell :=
  fun i => z.cells i (z.head i)

private theorem indexLoadWrite (heads : IndexLoadHeads) (cells : IndexLoadCells)
    (index : ℕ → IndexLoadCell) (p q : ℕ) (s s' : Fin 3) (bit : Option Bool) (src dst : Move) :
    let z := indexLoadConfig heads cells index p q s
    bussWrite bussIndexLoad.toMachine s' (indexLoadMoves (indexLoadSeen z) bit src dst) z =
      indexLoadConfig heads cells
        (match bit with
        | some b => Function.update index q (some (.inl b))
        | none => index)
        (src.apply p) (dst.apply q) s' := by
  refine indexLoadConfig_eq ?_ ?_ ?_
  · rfl
  · funext i
    fin_cases i <;> rfl
  · funext i
    fin_cases i
    · cases bit with
      | none => exact Function.update_eq_self _ _
      | some _ => rfl
    all_goals exact Function.update_eq_self _ _

private theorem indexLoadStep_copy (w : List Bool) (time : ℕ)
    (heads : IndexLoadHeads) (cells : IndexLoadCells) (index : ℕ → IndexLoadCell)
    (p q : ℕ) (b : Bool) (hbit : cells 4 p = some (.inl b))
    (hmirror : cells 3 = bussRulerMirrorTape) :
    bussStep bussIndexLoad.toMachine w time (indexLoadConfig heads cells index p q 0) =
      some (indexLoadConfig heads cells (Function.update index q (some (.inl b)))
        (p - 1) (q + 1) (if p = 0 then 1 else 0)) := by
  let z := indexLoadConfig heads cells index p q 0
  have hs : indexLoadSeen z 4 = some (.inl b) := hbit
  have hm : indexLoadSeen z 3 = some (.inr 0) ↔ p = 0 := by
    change cells 3 p = some (.inr 0) ↔ p = 0
    rw [hmirror]
    by_cases hp : p = 0 <;> simp [bussRulerMirrorTape, hp]
  have ha : holzerLogtimeAction bussIndexLoad.toMachine w time z =
      some (if p = 0 then 1 else 0, indexLoadMoves (indexLoadSeen z) (some b) .left .right) := by
    change indexLoadTable 0 (indexLoadSeen z) = _
    simp only [indexLoadTable, ite_true, hs, hm]
  change bussStep bussIndexLoad.toMachine w time z = _
  rewrite [bussStep, ha]
  exact congrArg some (indexLoadWrite heads cells index p q 0
    (if p = 0 then 1 else 0) (some b) .left .right)

private theorem indexLoadStep_retract (w : List Bool) (time : ℕ)
    (heads : IndexLoadHeads) (cells : IndexLoadCells) (index : ℕ → IndexLoadCell) (p q : ℕ) :
    bussStep bussIndexLoad.toMachine w time (indexLoadConfig heads cells index p q 1) =
      some (indexLoadConfig heads cells index p (q - 1) 2) := by
  exact congrArg some (indexLoadWrite heads cells index p q 1 2 none .stay .left)

private def indexLoadOverlay (prior : ℕ → IndexLoadCell) (written : List Bool)
    (i : ℕ) : IndexLoadCell :=
  if i < written.length then written[i]?.map Sum.inl else prior i

private theorem indexLoadOverlay_push (prior : ℕ → IndexLoadCell) (written : List Bool)
    (b : Bool) :
    Function.update (indexLoadOverlay prior written) written.length (some (.inl b)) =
      indexLoadOverlay prior (written ++ [b]) := by
  funext i
  rcases lt_trichotomy i written.length with hi | rfl | hi
  · have hlt : i < (written ++ [b]).length := by
      rw [List.length_append, List.length_singleton]
      omega
    rw [Function.update_of_ne hi.ne, indexLoadOverlay, ite_eq_left hi, indexLoadOverlay,
      ite_eq_left hlt, List.getElem?_append_left hi]
  · have hlt : written.length < (written ++ [b]).length := by
      rw [List.length_append, List.length_singleton]
      omega
    rewrite [Function.update_self, indexLoadOverlay, ite_eq_left hlt, List.getElem?_append_right le_rfl,
      Nat.sub_self]
    rfl
  · have hn : ¬ i < (written ++ [b]).length := by
      rw [List.length_append, List.length_singleton]
      omega
    rw [Function.update_of_ne (Ne.symm hi.ne), indexLoadOverlay, ite_eq_right (Nat.not_lt_of_ge hi.le),
      indexLoadOverlay, ite_eq_right hn]

private theorem indexLoadFirst (M : HolzerLogtimeMachine) (w : List Bool) (time : ℕ)
    (z z' : HolzerLogtimeConfig M) (h : bussStep M w time z = some z') (steps : ℕ) :
    bussContinue M w time (some z) (steps + 1) =
      bussContinue M w (time + 1) (some z') steps := by
  rw [bussContinue_first, Option.bind_some, h]

private theorem indexLoadCopy (w : List Bool) (time : ℕ) (heads : IndexLoadHeads)
    (cells : IndexLoadCells) (rest written : List Bool) (hne : rest ≠ [])
    (hsrc : ∀ p < rest.length, cells 4 p = rest[p]?.map Sum.inl)
    (hmirror : cells 3 = bussRulerMirrorTape) :
    bussContinue bussIndexLoad.toMachine w time
        (some (indexLoadConfig heads cells (indexLoadOverlay (cells 0) written)
          (rest.length - 1) written.length 0)) (rest.length + 1) =
      some (indexLoadConfig heads cells (indexLoadOverlay (cells 0) (written ++ rest.reverse))
        0 (written.length + rest.length - 1) 2) := by
  induction rest using List.reverseRecOn generalizing time written with
  | nil => exact (hne rfl).elim
  | append_singleton rest b ih =>
      have hlen : (rest ++ [b]).length = rest.length + 1 := by
        rw [List.length_append, List.length_singleton]
      have hlast := hsrc rest.length (by omega)
      rw [List.getElem?_append_right le_rfl, Nat.sub_self] at hlast
      have hb : cells 4 rest.length = some (.inl b) := hlast
      have htail (i : ℕ) (hi : i < rest.length) : cells 4 i = rest[i]?.map Sum.inl := by
        rw [hsrc i (by omega), List.getElem?_append_left hi]
      have hw : (written ++ [b]).length = written.length + 1 := by
        rw [List.length_append, List.length_singleton]
      have hs := indexLoadStep_copy w time heads cells (indexLoadOverlay (cells 0) written)
        rest.length written.length b hb hmirror
      rw [indexLoadOverlay_push, ← hw] at hs
      rw [hlen, Nat.add_sub_cancel, indexLoadFirst _ _ _ _ _ hs]
      rw [List.reverse_append, List.reverse_singleton, ← List.append_assoc]
      rw [show written.length + (rest.length + 1) - 1 =
        (written ++ [b]).length + rest.length - 1 by omega]
      by_cases hn : rest = []
      · subst rest
        simp only [List.reverse_nil, List.append_nil, List.length_nil, Nat.add_zero]
        change bussStep bussIndexLoad.toMachine w (time + 1)
          (indexLoadConfig heads cells (indexLoadOverlay (cells 0) (written ++ [b]))
            0 (written ++ [b]).length 1) = _
        exact indexLoadStep_retract w (time + 1) heads cells
          (indexLoadOverlay (cells 0) (written ++ [b])) 0 (written ++ [b]).length
      · have hpos : rest.length ≠ 0 := Nat.ne_of_gt (List.length_pos_iff.mpr hn)
        rw [ite_eq_right hpos]
        exact ih (time := time + 1) (written := written ++ [b]) hn htail

/-- A nonempty little-endian source is copied to an MSB-first query
address in one step per digit plus the final backward step. The original
query tape needs to be blank only beyond the field's width. -/
theorem bussIndexLoad_continue (w : List Bool) (time : ℕ) (heads : Fin 6 → ℕ)
    (cells : Fin 6 → ℕ → Option (Bool ⊕ Fin 1)) (bits : List Bool) (hne : bits ≠ [])
    (hsrc : ∀ p < bits.length, cells 4 p = bits[p]?.map Sum.inl)
    (hmirror : cells 3 = bussRulerMirrorTape) (hblank : ∀ p ≥ bits.length, cells 0 p = none) :
    bussContinue bussIndexLoad.toMachine w time (some (bussIndexLoadEntry heads cells bits))
        (bits.length + 1) = some (bussIndexLoadExit heads cells bits) := by
  have hstart : indexLoadOverlay (cells 0) [] = cells 0 := by
    funext i
    simp [indexLoadOverlay]
  have hfinish : indexLoadOverlay (cells 0) bits.reverse = fun i =>
      bits.reverse[i]?.map Sum.inl := by
    funext i
    by_cases hi : i < bits.reverse.length
    · rw [indexLoadOverlay, ite_eq_left hi]
    · have hge : bits.reverse.length ≤ i := Nat.le_of_not_gt hi
      have hb := hblank i (by simpa only [List.length_reverse] using hge)
      rewrite [indexLoadOverlay, ite_eq_right hi, hb, List.getElem?_eq_none_iff.mpr hge]
      rfl
  have h := indexLoadCopy w time heads cells bits [] hne hsrc hmirror
  rw [List.nil_append, List.length_nil, Nat.zero_add, hstart, hfinish] at h
  exact h

/-- The load exit has no transition. -/
theorem bussIndexLoad_exit_blocked (w : List Bool) (time : ℕ) (heads : Fin 6 → ℕ)
    (cells : Fin 6 → ℕ → Option (Bool ⊕ Fin 1)) (bits : List Bool) :
    holzerLogtimeAction bussIndexLoad.toMachine w time (bussIndexLoadExit heads cells bits) =
      none := by
  change indexLoadTable 2 (indexLoadSeen (bussIndexLoadExit heads cells bits)) = none
  rfl

/-- The destination and its new mirror are aligned; the original source
and original mirror have returned to the origin. -/
theorem bussIndexLoad_exit_tapes (heads : Fin 6 → ℕ)
    (cells : Fin 6 → ℕ → Option (Bool ⊕ Fin 1)) (bits : List Bool) :
    let z := bussIndexLoadExit heads cells bits
    z.head 0 = bits.length - 1 ∧ z.head 5 = bits.length - 1 ∧ z.head 3 = 0 ∧ z.head 4 = 0 ∧
    z.cells 0 = (fun i => bits.reverse[i]?.map Sum.inl) ∧
    ∀ i, i ≠ 0 → z.cells i = cells i := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, ?_⟩
  intro i hi
  change (if i = 0 then (fun p => bits.reverse[p]?.map Sum.inl) else cells i) = cells i
  rw [ite_eq_right hi]


end Agafonov.Closing.Holzer2
