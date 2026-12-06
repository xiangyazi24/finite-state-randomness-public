module
public import Agafonov.Closing.Holzer2.BussDyadicSymbolSpec
public import Agafonov.Closing.Holzer2.DyadicLocalEdges
@[expose] public section

/-!
# The dyadic reduction selects Boolean literals

Holzer (2002), Lemma 7. The width, layer phase, row, and column
depend only on the source length and the address. Every in-range
bit is a constant or a literal on that input.
-/

namespace Agafonov.Closing.Holzer2

open Agafonov.Holzer

noncomputable section

/-- The length-only literal, with an absent value beyond the word. -/
def bussDyadicLiteral {k q : ℕ} (M : HolzerMachine Bool k q) (det : Bool) (n i : ℕ) :
    Option (HolzerGapLiteral n) := by
  classical
  let B := dyadicConfigWidth k q n
  let H := layerGapMacroLength k q
  let z := i / 3
  let u : Fin 3 := ⟨i % 3, Nat.mod_lt _ (by decide)⟩
  let l := z / dyadicLayerStride B
  let r := z % dyadicLayerStride B / dyadicRowStride B
  let c := z % dyadicLayerStride B % dyadicRowStride B
  exact if hl : l < B * H + 1 then
    if hr : r < B then
      if r = 0 ∧ c = 0 then some (layerGapConstantBitLiteral n .layer u)
      else if c = dyadicRowStride B - 1 then some (layerGapConstantBitLiteral n .row u)
      else
        let j := if r = 0 then c - 1 else c
        if hj : j < B then
          let phase := bussDyadicPhase (n := n) (k := k) (q := q) ⟨l, hl⟩
          some (layerGapIndicatorBitLiteral (dyadicConfigEdgeLiteral M det phase ⟨r, hr⟩ ⟨j, hj⟩) u)
        else some (layerGapConstantBitLiteral n .zero u)
    else none
  else (dyadicTerminalTokenAt (fun j : Fin B => decide (j.val = 0)) (z - (B * H + 1) * dyadicLayerStride B)).map
    (fun token => layerGapConstantBitLiteral n token u)

private theorem constantBit_eq {n : ℕ} (x : Fin n → Bool) (u : Fin 3) (token : LayerGapToken) :
    (layerGapCode token)[u.val]? = some ((layerGapConstantBitLiteral n token u).eval x) := by
  cases token <;> fin_cases u <;> rfl

private theorem indicatorBit_eq {n : ℕ} (x : Fin n → Bool) (u : Fin 3) (a : HolzerGapLiteral n) :
    (layerGapCode (layerGapIndicator (a.eval x)))[u.val]? =
      some ((layerGapIndicatorBitLiteral a u).eval x) := by
  rw [layerGap_indicator_code]
  fin_cases u <;> rfl

/-- The literal evaluator supplies precisely the serialized symbol,
including the blank after the terminal token. -/
theorem bussDyadicLiteral_eval {k q : ℕ} (M : HolzerMachine Bool k q) (det : Bool)
    (w : List Bool) (i : ℕ) :
    (dyadicReductionWord M det w)[i]? =
      (bussDyadicLiteral M det w.length i).map (fun a => a.eval (HolzerBPInput w)) := by
  let B := dyadicConfigWidth k q w.length
  let H := layerGapMacroLength k q
  let z := i / 3
  let u : Fin 3 := ⟨i % 3, Nat.mod_lt _ (by decide)⟩
  let l := z / dyadicLayerStride B
  let r := z % dyadicLayerStride B / dyadicRowStride B
  let c := z % dyadicLayerStride B % dyadicRowStride B
  let j := if r = 0 then c - 1 else c
  have hB : 2 ≤ B := by
    dsimp [B]
    rw [dyadicConfigWidth_pow]
    exact Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ 1 + _ + _ by omega)
  have hH : 0 < H := by simp [H, layerGapMacroLength]
  have hi : 3 * z + u.val = i := Nat.div_add_mod i 3
  have hlk := bussDyadicSymbol_lookup M det w z u
  change (dyadicReductionWord M det w)[3 * z + u.val]? =
    (bussDispatchedToken (bussDyadicEdgeAt M det w)
      (z / dyadicLayerStride B) (z % dyadicLayerStride B / dyadicRowStride B)
      (z % dyadicLayerStride B % dyadicRowStride B)).bind
      (fun token => (layerGapCode token)[u.val]?) at hlk
  rw [hi, bussDispatchedToken_correct hB hH] at hlk
  rw [hlk]
  change (if hl : l < B * H + 1 then
      if hr : r < B then some (dyadicRowTokenAt
        (bussDyadicEdgeAt M det w ⟨l, hl⟩ ⟨r, hr⟩) r c)
      else none
    else dyadicTerminalTokenAt (fun m : Fin B => decide (m.val = 0))
      (z - (B * H + 1) * dyadicLayerStride B)).bind (fun token => (layerGapCode token)[u.val]?) =
    (if hl : l < B * H + 1 then
      if hr : r < B then
        if r = 0 ∧ c = 0 then some (layerGapConstantBitLiteral w.length .layer u)
        else if c = dyadicRowStride B - 1 then some (layerGapConstantBitLiteral w.length .row u)
        else if hj : j < B then
          some (layerGapIndicatorBitLiteral
            (dyadicConfigEdgeLiteral M det (bussDyadicPhase ⟨l, hl⟩) ⟨r, hr⟩ ⟨j, hj⟩) u)
        else some (layerGapConstantBitLiteral w.length .zero u)
      else none
    else (dyadicTerminalTokenAt (fun m : Fin B => decide (m.val = 0))
      (z - (B * H + 1) * dyadicLayerStride B)).map
        (fun token => layerGapConstantBitLiteral w.length token u)).map
      (fun a => a.eval (HolzerBPInput w))
  by_cases hl : l < B * H + 1
  · simp only [dite_eq_left hl]
    by_cases hr : r < B
    · simp only [dite_eq_left hr, dyadicRowTokenAt]
      change (some (if r = 0 ∧ c = 0 then LayerGapToken.layer
        else if c = dyadicRowStride B - 1 then LayerGapToken.row
        else layerGapIndicator
          (dyadicEdgeAt (bussDyadicEdgeAt M det w ⟨l, hl⟩ ⟨r, hr⟩) j))).bind
          (fun token => (layerGapCode token)[u.val]?) = _
      by_cases hx : r = 0 ∧ c = 0
      · simp only [ite_eq_left hx]
        exact constantBit_eq (HolzerBPInput w) u .layer
      by_cases hd : c = dyadicRowStride B - 1
      · simp only [ite_eq_right hx, ite_eq_left hd]
        exact constantBit_eq (HolzerBPInput w) u .row
      simp only [ite_eq_right hx, ite_eq_right hd]
      change (layerGapCode (layerGapIndicator
        (dyadicEdgeAt (bussDyadicEdgeAt M det w ⟨l, hl⟩ ⟨r, hr⟩) j)))[u.val]? = _
      change (layerGapCode (layerGapIndicator
        (if hj : j < B then bussDyadicEdgeAt M det w ⟨l, hl⟩ ⟨r, hr⟩ ⟨j, hj⟩
        else false)))[u.val]? = _
      by_cases hj : j < B
      · simp only [dite_eq_left hj]
        rw [bussDyadicEdgeAt, ← dyadicConfigEdgeLiteral_eval]
        exact indicatorBit_eq (HolzerBPInput w) u _
      · simp only [dite_eq_right hj]
        exact constantBit_eq (HolzerBPInput w) u .zero
    · simp only [dite_eq_right hr]
      rfl
  · simp only [dite_eq_right hl]
    cases dyadicTerminalTokenAt (fun m : Fin B => decide (m.val = 0))
        (z - (B * H + 1) * dyadicLayerStride B) with
    | none => rfl
    | some token => exact constantBit_eq (HolzerBPInput w) u token


end

end Agafonov.Closing.Holzer2
