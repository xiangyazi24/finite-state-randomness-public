module
public import Agafonov.Closing.Holzer2.BussLayerClock
@[expose] public section

/-!
# Finite dispatch for the dyadic token grammar

Holzer (2002), Lemma 7, and Buss (1987), Sections 2–3.
Testing zero, all ones, the high bit, and the lowest values of
fields suffices to identify literals and structural tokens.
-/

namespace Agafonov.Closing.Holzer2

open Agafonov.Holzer

/-- Fixed row outcomes and the optional displacement of the queried
target field. -/
inductive BussRowDispatch where
  | header
  | close
  | absent
  | edge (subtractOne : Bool)
  deriving Fintype

/-- A row is dispatched using only tests of its binary fields. -/
def bussRowDispatch (rowZero colZero delimiter colHigh lowerZero : Bool) : BussRowDispatch :=
  if rowZero && colZero then .header
  else if delimiter then .close
  else if !colHigh || (rowZero && lowerZero) then .edge rowZero
  else .absent

private theorem column_low_eq {B c : ℕ} (hc : c < 2 * B) (hhigh : B ≤ c) :
    c % B = c - B := by
  rw [Nat.mod_eq_sub_mod hhigh, Nat.mod_eq_of_lt (by omega : c - B < B)]

/-- The finite row decision selects exactly the token or edge
specified by the serialized row. -/
theorem bussRowDispatch_correct {B : ℕ} (_hB : 2 ≤ B) (edge : Fin B → Bool) (r c : ℕ)
    (hc : c < dyadicRowStride B) :
    (match bussRowDispatch (decide (r = 0)) (decide (c = 0))
        (decide (c = dyadicRowStride B - 1)) (decide (B ≤ c)) (decide (c % B = 0)) with
      | .header => LayerGapToken.layer
      | .close => .row
      | .absent => .zero
      | .edge shift => layerGapIndicator (dyadicEdgeAt edge (if shift then c - 1 else c))) =
      dyadicRowTokenAt edge r c := by
  change c < 2 * B at hc
  by_cases hr : r = 0
  · by_cases hz : c = 0
    · simp [bussRowDispatch, dyadicRowTokenAt, hr, hz]
    · by_cases hd : c = dyadicRowStride B - 1
      · have hn : dyadicRowStride B - 1 ≠ 0 := by rwa [← hd]
        simp [bussRowDispatch, dyadicRowTokenAt, hr, hd, hn]
      · by_cases hh : B ≤ c
        · have hlo := column_low_eq hc hh
          by_cases he : c = B
          · have hm : c % B = 0 := by rw [hlo, he, Nat.sub_self]
            simp [bussRowDispatch, dyadicRowTokenAt, hr, hz, hd, hh, hm]
          · have hm : c % B ≠ 0 := by rw [hlo]; omega
            have hl : ¬ c - 1 < B := by omega
            simp [bussRowDispatch, dyadicRowTokenAt, dyadicEdgeAt, layerGapIndicator, hr, hz, hd,
              hh, hm, hl]
        · simp [bussRowDispatch, dyadicRowTokenAt, hr, hz, hd, hh]
  · by_cases hd : c = dyadicRowStride B - 1
    · simp [bussRowDispatch, dyadicRowTokenAt, hr, hd]
    · by_cases hh : B ≤ c
      · have hl : ¬ c < B := Nat.not_lt_of_ge hh
        simp [bussRowDispatch, dyadicRowTokenAt, dyadicEdgeAt, layerGapIndicator, hr, hd, hh, hl]
      · simp [bussRowDispatch, dyadicRowTokenAt, hr, hd, hh]

/-- Select the terminal token using the row-zero test, the
highest column bit, and the low column field saturated at two. -/
def bussTerminalDispatch (rowZero colHigh : Bool) (low : Fin 3) : Option LayerGapToken :=
  if !rowZero then none
  else if colHigh then
    if low = 0 then some .reject else if low = 1 then some .endMark else none
  else
    if low = 0 then some .last else if low = 1 then some .accept else some .reject

/-- Termination tags and out-of-range offsets are identified by the
same finite dispatch, with the sole accepting tag in row zero. -/
theorem bussTerminalDispatch_correct {B : ℕ} (hB : 2 ≤ B) (r c : ℕ) (hc : c < 2 * B) :
    bussTerminalDispatch (decide (r = 0)) (decide (B ≤ c))
       ⟨min 2 (c % B), Nat.lt_succ_of_le (min_le_left _ _)⟩ =
    dyadicTerminalTokenAt (fun i : Fin B => decide (i.val = 0)) (r * (2 * B) + c) := by
  by_cases hr : r = 0
  · subst r
    simp only [Nat.zero_mul, Nat.zero_add, decide_true]
    by_cases hh : B ≤ c
    · have hlo : c % B = c - B := column_low_eq hc hh
      rw [hlo]
      by_cases he : c = B
      · subst c
        have hlt : B - 1 < B := by omega
        have hz : B - 1 ≠ 0 := by omega
        simp [bussTerminalDispatch, dyadicTerminalTokenAt, layerGapTag, hlt, hz, show B ≠ 0 by omega]
      · by_cases he' : c = B + 1
        · subst c
          have hsub : B + 1 - B = 1 := by omega
          simp [bussTerminalDispatch, dyadicTerminalTokenAt,
            show B ≤ B + 1 by omega, hsub, Fin.ext_iff]
        · have hl : 2 ≤ c - B := by omega
          have htag : ¬ c - 1 < B := by omega
          simp [bussTerminalDispatch, dyadicTerminalTokenAt, hh, min_eq_left hl,
            htag, he', show c ≠ 0 by omega, Fin.ext_iff]
    · have hl : c < B := by omega
      rw [Nat.mod_eq_of_lt hl]
      by_cases hz : c = 0
      · subst c
        simp [bussTerminalDispatch, dyadicTerminalTokenAt, show B ≠ 0 by omega]
      · have htag : c - 1 < B := by omega
        by_cases he : c = 1
        · subst c
          simp [bussTerminalDispatch, dyadicTerminalTokenAt, layerGapTag,
            show ¬ B ≤ 1 by omega, show 0 < B by omega, Fin.ext_iff]
        · have hb : 2 ≤ c := by omega
          have hone : c - 1 ≠ 0 := by omega
          simp [bussTerminalDispatch, dyadicTerminalTokenAt, layerGapTag, hh, min_eq_left hb, hz, htag, hone,
            Fin.ext_iff]
  · have hlarge : B + 1 < r * (2 * B) + c := by
      have hh := Nat.mul_le_mul_right (2 * B) (show 1 ≤ r by omega)
      rw [Nat.one_mul] at hh
      omega
    simp [bussTerminalDispatch, dyadicTerminalTokenAt, hr, show B ≠ 0 by omega,
      show ¬ r * (2 * B) + c - 1 < B by omega, show r * (2 * B) + c ≠ B + 1 by omega]

/-- The finite layer outcome distinguishes initialization, a macro phase,
the terminal layer, and offsets after the terminal layer. -/
inductive BussLayerDispatch where
  | init
  | phase (index : ℕ)
  | terminal
  | absent
  deriving DecidableEq

/-- The residue of the preceding layer from the current layer residue. -/
def bussPreviousPhase (H residue : ℕ) : ℕ :=
  if residue = 0 then H - 1 else residue - 1

/-- The four bounded-address tests suffice for the layer outcome. -/
def bussLayerDispatch (H high low residue : ℕ) : BussLayerDispatch :=
  if high = 0 ∧ low = 0 then .init
  else if high < H ∨ (high = H ∧ low = 0) then .phase (bussPreviousPhase H residue)
  else if high = H ∧ low = 1 then .terminal else .absent

/-- Subtracting one from a positive layer number performs one backward
step on its phase residue. -/
theorem bussPreviousPhase_correct {H l : ℕ} (hH : 0 < H) (hl : 0 < l) :
    bussPreviousPhase H (l % H) = (l - 1) % H := by
  have hsplit := Nat.div_add_mod l H
  by_cases hr : l % H = 0
  · have hq : 0 < l / H := by
      by_contra hn
      have hz : l / H = 0 := Nat.eq_zero_of_not_pos hn
      simp [hz, hr] at hsplit
      omega
    have hqeq : l / H = (l / H - 1) + 1 := by omega
    rw [hr, Nat.add_zero, hqeq, Nat.mul_add, Nat.mul_one] at hsplit
    have hshape : l - 1 = H - 1 + H * (l / H - 1) := by omega
    rw [bussPreviousPhase, ite_eq_left hr, hshape, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt (by omega)]
  · have hm := Nat.mod_lt l hH
    have hshape : l - 1 = l % H - 1 + H * (l / H) := by omega
    rw [bussPreviousPhase, ite_eq_right hr]
    conv_rhs => rw [hshape, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]

/-- The saturated high and low fields identify the numerical layer,
and the fixed-modulus scan identifies the macro phase. -/
theorem bussLayerDispatch_correct {B H l : ℕ} (hB : 2 ≤ B) (hH : 0 < H) :
    bussLayerDispatch H (min (H + 1) (l / B)) (min 2 (l % B)) (l % H) =
      if l = 0 then .init
      else if l < B * H + 1 then .phase ((l - 1) % H)
      else if l = B * H + 1 then .terminal else .absent := by
  have hBpos : 0 < B := by omega
  have hsplit := Nat.div_add_mod l B
  have hz : min (H + 1) (l / B) = 0 ∧ min 2 (l % B) = 0 ↔ l = 0 := by
    constructor
    · rintro ⟨ha, hb⟩
      have ha' : l / B = 0 := by omega
      have hb' : l % B = 0 := by omega
      simp [ha', hb'] at hsplit
      exact hsplit.symm
    · rintro rfl
      simp
  have ha : min (H + 1) (l / B) < H ∨
      (min (H + 1) (l / B) = H ∧ min 2 (l % B) = 0) ↔ l < B * H + 1 := by
    rw [dyadicLayerClock_lt (H := H) (l := l) hBpos]
    omega
  have ht : min (H + 1) (l / B) = H ∧ min 2 (l % B) = 1 ↔ l = B * H + 1 := by
    rw [dyadicLayerClock_eq (H := H) (l := l) hB]
    omega
  simp only [bussLayerDispatch, hz, ha, ht]
  by_cases hl : l = 0
  · simp only [ite_eq_left hl]
  · simp only [ite_eq_right hl, bussPreviousPhase_correct hH (Nat.pos_of_ne_zero hl)]

/-- Evaluate an ordinary row using its structural tests and a single
edge query at the selected target index. -/
def bussOrdinaryToken {B : ℕ} (edge : Fin B → Bool) (r c : ℕ) : LayerGapToken :=
  match bussRowDispatch (decide (r = 0)) (decide (c = 0))
    (decide (c = dyadicRowStride B - 1)) (decide (B ≤ c)) (decide (c % B = 0)) with
  | .header => .layer
  | .close => .row
  | .absent => .zero
  | .edge shift => layerGapIndicator (dyadicEdgeAt edge (if shift then c - 1 else c))

/-- Combine the finite layer, row, and column tests. The ordinary
case queries the selected graph edge and the terminal case reads a tag. -/
def bussDispatchedToken {B H : ℕ} (edge : Fin (B * H + 1) → Fin B → Fin B → Bool)
    (l r c : ℕ) : Option LayerGapToken :=
  let body := fun _ : Unit =>
    if hl : l < B * H + 1 then
      if hr : r < B then some (bussOrdinaryToken (edge ⟨l, hl⟩ ⟨r, hr⟩) r c) else none
    else none
  match bussLayerDispatch H (min (H + 1) (l / B)) (min 2 (l % B)) (l % H) with
  | .init | .phase _ => body ()
  | .terminal => bussTerminalDispatch (decide (r = 0)) (decide (B ≤ c))
      ⟨min 2 (c % B), Nat.lt_succ_of_le (min_le_left _ _)⟩
  | .absent => none

/-- The three extracted fields select exactly the token in the
dyadic grammar word, including the absence of a token after its end. -/
theorem bussDispatchedToken_correct {B H : ℕ} (hB : 2 ≤ B) (hH : 0 < H)
    (edge : Fin (B * H + 1) → Fin B → Fin B → Bool) (z : ℕ) :
    bussDispatchedToken edge (z / dyadicLayerStride B)
        (z % dyadicLayerStride B / dyadicRowStride B) (z % dyadicLayerStride B % dyadicRowStride B) =
      dyadicLayerTokenAt edge (fun i => decide (i.val = 0)) z := by
  let l := z / dyadicLayerStride B
  let t := z % dyadicLayerStride B
  let r := t / dyadicRowStride B
  let c := t % dyadicRowStride B
  let tag : Fin B → Bool := fun i => decide (i.val = 0)
  have hR : 0 < dyadicRowStride B := by unfold dyadicRowStride; omega
  have hS : 0 < dyadicLayerStride B := Nat.mul_pos (by omega) hR
  have hr : r < B := (Nat.div_lt_iff_lt_mul hR).mpr (Nat.mod_lt z hS)
  have hc : c < dyadicRowStride B := Nat.mod_lt t hR
  change bussDispatchedToken edge l r c = dyadicLayerTokenAt edge tag z
  unfold bussDispatchedToken
  rw [bussLayerDispatch_correct hB hH]
  by_cases hl : l < B * H + 1
  · have hb := bussRowDispatch_correct hB (edge ⟨l, hl⟩ ⟨r, hr⟩) r c hc
    change bussOrdinaryToken (edge ⟨l, hl⟩ ⟨r, hr⟩) r c = _ at hb
    have hz : dyadicLayerTokenAt edge tag z =
        some (dyadicRowTokenAt (edge ⟨l, hl⟩ ⟨r, hr⟩) r c) := by
      unfold dyadicLayerTokenAt
      rw [dite_eq_left hl, dite_eq_left hr]
    rw [hz]
    by_cases hzero : l = 0
    · rw [ite_eq_left hzero]
      rw [dite_eq_left hl, dite_eq_left hr, hb]
    · rw [ite_eq_right hzero, ite_eq_left hl]
      rw [dite_eq_left hl, dite_eq_left hr, hb]
  · have hzero : l ≠ 0 := by omega
    by_cases he : l = B * H + 1
    · rw [ite_eq_right hzero, ite_eq_right hl, ite_eq_left he]
      rw [dyadicTerminalClock_at he edge tag]
      have hshape : t = r * (2 * B) + c := (Nat.div_add_mod' t (dyadicRowStride B)).symm
      have hs := bussTerminalDispatch_correct hB r c hc
      exact hs.trans (congrArg (dyadicTerminalTokenAt tag) hshape.symm)
    · rw [ite_eq_right hzero, ite_eq_right hl, ite_eq_right he]
      exact (dyadicTerminalClock_past hB (show B * H + 1 < l by omega) edge tag).symm


end Agafonov.Closing.Holzer2
