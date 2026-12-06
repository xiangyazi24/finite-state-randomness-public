module
public import Agafonov.Closing.Holzer2.BussAddressPreparation
public import Agafonov.Closing.Holzer2.BussDyadicSymbolSpec
public import Agafonov.Closing.Holzer2.BussFieldFlags
@[expose] public section

/-!
# Decode observations and look up their dyadic code bit

Holzer (2002), Lemma 7, and Buss (1987), Sections 2–3. The four
extracted fields select a token or numbered edge. The remainder
selects one bit of that token's fixed code.
-/

namespace Agafonov.Closing.Holzer2

open Agafonov.Holzer

private theorem symbolAction_at_width {k q m B : ℕ} (hB : B = 2 ^ m) (hm : 0 < m)
    (col row : List Bool) (hlen : col.length = m + 1) (l : ℕ) (rem : Fin 3)
    (edges : Fin (B * layerGapMacroLength k q + 1) → Fin B → Fin B → Bool)
    (phases : LayerGapConfigPhase k q → Fin B → Fin B → Bool)
    (hr : bussLowValue row < B)
    (hedges : ∀ i phase,
      (if i.val = 0 then some .init
        else (layerGapMacroPhases k q)[(i.val - 1) % layerGapMacroLength k q]?) = some phase →
      edges i = phases phase) :
    bussSymbolActionBit (bussSymbolAction k q (min (layerGapMacroLength k q + 1) (l / B))
      (min 2 (l % B)) (l % layerGapMacroLength k q) (bussFieldMetadata col) (bussFieldMetadata row))
      rem (fun phase shift => dyadicEdgeAt (phases phase ⟨bussLowValue row, hr⟩)
        (if shift then bussLowValue col - 1 else bussLowValue col)) =
      (bussDispatchedToken edges l (bussLowValue row) (bussLowValue col)).bind
        (fun token => (layerGapCode token)[rem.val]?) := by
  subst B
  exact bussSymbolAction_correct hm col row hlen l rem edges phases hr hedges

/-- The extracted row is a valid bounded argument for the edge table. -/
theorem bussDyadicDispatch_rowBound (k q C p : ℕ) (w quotient : List Bool) (hk : 0 < k) :
    let e := bussRulerExponent w.length
    let out := bussAddressWordsTake e (bussDyadicAddressPasses k q (p + 1) (C + p))
      ⟨quotient, fun _ => []⟩
    bussLowValue (out.fields 1) < dyadicConfigWidth k q w.length := by
  let e := bussRulerExponent w.length
  let out := bussAddressWordsTake e (bussDyadicAddressPasses k q (p + 1) (C + p))
    ⟨quotient, fun _ => []⟩
  have hlen : (out.fields 1).length = k * e + bussDyadicWidthConstant k q :=
    (bussDyadicAddressPasses_lengths k q e (p + 1) (C + p) hk (Nat.succ_pos p) quotient).2.1
  have h := bussLowValue_lt (out.fields 1)
  rw [hlen, ← bussDyadicWidth_eq k q w.length] at h
  exact h

/-- The decoder observations select the requested bit of the dyadic
reduction word, including blank beyond its last token. -/
theorem bussDyadicDispatch_lookup {k q : ℕ} (M : HolzerMachine Bool k q) (det : Bool)
    (w quotient : List Bool) (C p : ℕ) (rem : Fin 3) (hk : 0 < k)
    (hwidth : quotient.length ≤ (p + 1) * bussRulerExponent w.length + (C + p)) :
    let H := layerGapMacroLength k q
    let e := bussRulerExponent w.length
    let out := bussAddressWordsTake e (bussDyadicAddressPasses k q (p + 1) (C + p))
      ⟨quotient, fun _ => []⟩
    let col := out.fields 0
    let row := out.fields 1
    let low := out.fields 2
    let high := out.fields 3
    let hr := bussDyadicDispatch_rowBound k q C p w quotient hk
    bussSymbolActionBit
        (bussSymbolAction k q (min (H + 1) (bussLowValue high)) (min 2 (bussLowValue low))
          (bussLowValue (low ++ high) % H) (bussFieldMetadata col) (bussFieldMetadata row)) rem
        (fun phase shift =>
          dyadicEdgeAt (dyadicConfigEdge (dyadicConfigEmbedding k q w.length) M det (HolzerBPInput w)
            phase ⟨bussLowValue row, hr⟩) (if shift then bussLowValue col - 1 else bussLowValue col)) =
      (dyadicReductionWord M det w)[3 * bussBinaryValue quotient + rem.val]? := by
  let e := bussRulerExponent w.length
  let m := k * e + bussDyadicWidthConstant k q
  let B := dyadicConfigWidth k q w.length
  let H := layerGapMacroLength k q
  let S := dyadicLayerStride B
  let R := dyadicRowStride B
  let out := bussAddressWordsTake e (bussDyadicAddressPasses k q (p + 1) (C + p))
    ⟨quotient, fun _ => []⟩
  let col := out.fields 0
  let row := out.fields 1
  let low := out.fields 2
  let high := out.fields 3
  let z := bussBinaryValue quotient
  let l := z / S
  let table : LayerGapConfigPhase k q → Fin B → Fin B → Bool :=
    dyadicConfigEdge (dyadicConfigEmbedding k q w.length) M det (HolzerBPInput w)
  have hB : B = 2 ^ m := bussDyadicWidth_eq k q w.length
  have hm : 0 < m := by dsimp [m, bussDyadicWidthConstant]; omega
  have hlen := bussDyadicAddressPasses_lengths k q e (p + 1) (C + p) hk (Nat.succ_pos p) quotient
  have hcolLen : col.length = m + 1 := hlen.1
  have hlowLen : low.length = m := hlen.2.2.1
  have hr : bussLowValue row < B := bussDyadicDispatch_rowBound k q C p w quotient hk
  have hparts := bussDyadicAddressPasses_layer k q e (p + 1) (C + p) hk
    (Nat.succ_pos p) quotient hwidth
  have hcol : bussLowValue col = z % dyadicLayerStride (2 ^ m) % dyadicRowStride (2 ^ m) := hparts.1
  have hrow : bussLowValue row = z % dyadicLayerStride (2 ^ m) / dyadicRowStride (2 ^ m) := hparts.2.1
  have hlo : bussLowValue low = z / dyadicLayerStride (2 ^ m) % 2 ^ m := hparts.2.2.1
  have hhi : bussLowValue high = z / dyadicLayerStride (2 ^ m) / 2 ^ m := hparts.2.2.2
  rw [← hB] at hcol hrow hlo hhi
  have hsum : bussLowValue (low ++ high) = l := by
    rw [bussLowValue_append, hlowLen, ← hB, hlo, hhi]
    exact Nat.mod_add_div l B
  have hact := symbolAction_at_width hB hm col row hcolLen l rem
    (bussDyadicEdgeAt M det w) table hr (bussDyadicEdgeAt_phase M det w)
  have hget := bussDyadicSymbol_lookup M det w z rem
  change (dyadicReductionWord M det w)[3 * z + rem.val]? =
    (bussDispatchedToken (bussDyadicEdgeAt M det w) l (z % S / R) (z % S % R)).bind
      (fun token => (layerGapCode token)[rem.val]?) at hget
  rw [← hrow, ← hcol] at hget
  change bussSymbolActionBit
      (bussSymbolAction k q (min (H + 1) (bussLowValue high)) (min 2 (bussLowValue low))
        (bussLowValue (low ++ high) % H) (bussFieldMetadata col) (bussFieldMetadata row)) rem
      (fun phase shift => dyadicEdgeAt (table phase ⟨bussLowValue row, hr⟩)
        (if shift then bussLowValue col - 1 else bussLowValue col)) = _
  rw [hhi, hlo, hsum]
  exact hact.trans hget.symm


end Agafonov.Closing.Holzer2
