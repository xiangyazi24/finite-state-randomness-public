module
public import Agafonov.Closing.Holzer2.BussRowColumnScans
public import Agafonov.Closing.Holzer2.BussTokenDispatch
@[expose] public section

/-!
# Numerical interpretation of dyadic column flags

Holzer (2002), Lemma 7, and Buss (1987), Sections 2–3.
The last bit tests the upper half of a row, and an all-one scan
locates its closing delimiter.
-/

namespace Agafonov.Closing.Holzer2

open Agafonov.Holzer

private theorem flags_all_ones (bits : List Bool) :
    bits.all id = decide (bussLowValue bits + 1 = 2 ^ bits.length) := by
  induction bits with
  | nil => rfl
  | cons b bits ih =>
      have hpower := bussLowValue_lt bits
      simp only [List.all_cons, ih, bussLowValue, List.length_cons, pow_succ', id_eq]
      cases b with
      | false =>
          have hb : ¬ 2 * bussLowValue bits + 1 = 2 * 2 ^ bits.length := by omega
          simp [hb]
      | true =>
          have hb : 1 + 2 * bussLowValue bits + 1 = 2 * 2 ^ bits.length ↔
              bussLowValue bits + 1 = 2 ^ bits.length := by omega
          simp [hb]

/-- For a column of width `m + 1`, the metadata is exactly the
structural row tests at width `2 ^ m`. -/
theorem bussFieldMetadata_dyadic (bits : List Bool) (m : ℕ) (hlen : bits.length = m + 1) :
    let s := bussFieldMetadata bits
    let c := bussLowValue bits
    s.isZero = decide (c = 0) ∧
    s.allOnes = decide (c = dyadicRowStride (2 ^ m) - 1) ∧
    s.high = decide (2 ^ m ≤ c) ∧
    s.lowZero = decide (c % 2 ^ m = 0) ∧
    s.lowValue = ⟨min 2 (c % 2 ^ m), Nat.lt_succ_of_le (min_le_left _ _)⟩ := by
  cases bits using List.reverseRecOn with
  | nil => simp at hlen
  | append_singleton low bit =>
      have hlength : low.length = m := by
        simp only [List.length_append, List.length_singleton] at hlen
        omega
      have hbound : bussLowValue low < 2 ^ m := by simpa only [hlength] using bussLowValue_lt low
      have hvalue : bussLowValue (low ++ [bit]) = bussLowValue low + 2 ^ m * bit.toNat := by
        rw [bussLowValue_append, hlength]
        cases bit <;> rfl
      have hmod : bussLowValue (low ++ [bit]) % 2 ^ m = bussLowValue low := by
        rw [hvalue, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hbound]
      obtain ⟨hz, hones, _, hlast, hlo, hv⟩ := bussFieldMetadata_spec (low ++ [bit])
      rw [flags_all_ones, hlen, ← dyadicRowStride_pow] at hones
      have hpositive : 0 < dyadicRowStride (2 ^ m) := by
        rw [dyadicRowStride_pow]
        exact Nat.two_pow_pos _
      have hdelimiter : bussLowValue (low ++ [bit]) + 1 = dyadicRowStride (2 ^ m) ↔
          bussLowValue (low ++ [bit]) = dyadicRowStride (2 ^ m) - 1 := by omega
      have hones' : (bussFieldMetadata (low ++ [bit])).allOnes =
          decide (bussLowValue (low ++ [bit]) = dyadicRowStride (2 ^ m) - 1) := by
        rw [hones]
        by_cases hp : bussLowValue (low ++ [bit]) + 1 = dyadicRowStride (2 ^ m)
        · rw [decide_eq_true hp, decide_eq_true (hdelimiter.mp hp)]
        · have hn := fun he => hp (hdelimiter.mpr he)
          rw [decide_eq_false hp, decide_eq_false hn]
      refine ⟨hz, hones', ?_, ?_, ?_⟩
      · rw [hlast, List.getLast?_concat, Option.getD_some, hvalue]
        cases bit with
        | false => simp [show ¬ 2 ^ m ≤ bussLowValue low from Nat.not_le_of_gt hbound]
        | true => simp [show 2 ^ m ≤ bussLowValue low + 2 ^ m by omega]
      · rw [hlo, List.dropLast_concat, hmod]
      · apply Fin.ext
        rw [hv, List.dropLast_concat, hmod]

/-- The actions at a decoded canonical address. A structural token
supplies its bit immediately, and an edge uses the selected microphase. -/
inductive BussSymbolAction (k q : ℕ) where
  | token (value : Option LayerGapToken)
  | edge (phase : LayerGapConfigPhase k q) (subtractOne : Bool)

/-- Within an active layer, classify the row cell or select its edge. -/
def bussBodyAction {k q : ℕ} (phase : LayerGapConfigPhase k q)
    (column row : BussFieldMetadata) : BussSymbolAction k q :=
  match bussRowDispatch row.isZero column.isZero column.allOnes column.high column.lowZero with
  | .header => .token (some .layer)
  | .close => .token (some .row)
  | .absent => .token (some .zero)
  | .edge shift => .edge phase shift

/-- Select the next computation from the capped layer tests and
the column and row metadata. -/
def bussSymbolAction (k q high low residue : ℕ) (column row : BussFieldMetadata) :
    BussSymbolAction k q :=
  match bussLayerDispatch (layerGapMacroLength k q) high low residue with
  | .init => bussBodyAction .init column row
  | .phase i =>
      match (layerGapMacroPhases k q)[i]? with
      | none => .token none
      | some phase => bussBodyAction phase column row
  | .terminal => .token (bussTerminalDispatch row.isZero column.high column.lowValue)
  | .absent => .token none

/-- Evaluate a structural token or the indicated graph edge and
return the selected bit of its three-bit code. -/
def bussSymbolActionBit {k q : ℕ} (action : BussSymbolAction k q) (rem : Fin 3)
    (edge : LayerGapConfigPhase k q → Bool → Bool) : Option Bool :=
  let value := match action with
    | .token value => value
    | .edge phase shift => some (layerGapIndicator (edge phase shift))
  value.bind (fun token => (layerGapCode token)[rem.val]?)

/-- On an active layer, the metadata determines a structural token
or the bit at the unique target field. -/
theorem bussBodyAction_correct {k q : ℕ} (phase : LayerGapConfigPhase k q)
    (col row : List Bool) (m : ℕ) (hlen : col.length = m + 1)
    (edge : Fin (2 ^ m) → Bool) (rem : Fin 3) :
    let r := bussLowValue row
    let c := bussLowValue col
    bussSymbolActionBit (bussBodyAction phase (bussFieldMetadata col) (bussFieldMetadata row)) rem
        (fun _ shift => dyadicEdgeAt edge (if shift then c - 1 else c)) =
      (layerGapCode (bussOrdinaryToken edge r c))[rem.val]? := by
  obtain ⟨hrow, _⟩ := bussFieldMetadata_spec row
  obtain ⟨hzero, hend, htop, hlo, _⟩ := bussFieldMetadata_dyadic col m hlen
  unfold bussBodyAction bussOrdinaryToken
  rw [hrow, hzero, hend, htop, hlo]
  dsimp only
  generalize bussRowDispatch (decide (bussLowValue row = 0)) (decide (bussLowValue col = 0))
    (decide (bussLowValue col = dyadicRowStride (2 ^ m) - 1))
    (decide (2 ^ m ≤ bussLowValue col)) (decide (bussLowValue col % 2 ^ m = 0)) = action
  cases action <;> rfl

private theorem bussBodyActionBit_phase {k q : ℕ} (phase : LayerGapConfigPhase k q)
    (column row : BussFieldMetadata) (rem : Fin 3) (edge : LayerGapConfigPhase k q → Bool → Bool) :
    bussSymbolActionBit (bussBodyAction phase column row) rem edge =
      bussSymbolActionBit (bussBodyAction phase column row) rem (fun _ => edge phase) := by
  unfold bussBodyAction
  generalize bussRowDispatch row.isZero column.isZero column.allOnes column.high column.lowZero = action
  cases action <;> rfl

/-- Reading the finite observations gives the exact code bit when
the supplied finite phase table supplies the numbered edges. -/
theorem bussSymbolAction_correct {k q m : ℕ} (hm : 0 < m)
    (col row : List Bool) (hlen : col.length = m + 1) (l : ℕ) (rem : Fin 3)
    (edges : Fin (2 ^ m * layerGapMacroLength k q + 1) → Fin (2 ^ m) → Fin (2 ^ m) → Bool)
    (phaseEdges : LayerGapConfigPhase k q → Fin (2 ^ m) → Fin (2 ^ m) → Bool)
    (hr : bussLowValue row < 2 ^ m)
    (hedges : ∀ i phase,
      (if i.val = 0 then some .init
        else (layerGapMacroPhases k q)[(i.val - 1) % layerGapMacroLength k q]?) = some phase →
      edges i = phaseEdges phase) :
    let B := 2 ^ m
    let H := layerGapMacroLength k q
    let r := bussLowValue row
    let c := bussLowValue col
    bussSymbolActionBit (bussSymbolAction k q (min (H + 1) (l / B)) (min 2 (l % B)) (l % H)
        (bussFieldMetadata col) (bussFieldMetadata row)) rem
        (fun phase shift => dyadicEdgeAt (phaseEdges phase ⟨r, hr⟩) (if shift then c - 1 else c)) =
      (bussDispatchedToken edges l r c).bind (fun token => (layerGapCode token)[rem.val]?) := by
  let B := 2 ^ m
  let H := layerGapMacroLength k q
  let r := bussLowValue row
  let c := bussLowValue col
  have hB : 2 ≤ B := Nat.pow_le_pow_right (by decide : 0 < 2) hm
  have hH : 0 < H := by simp [H, layerGapMacroLength]
  have hb (phase : LayerGapConfigPhase k q) :
      bussSymbolActionBit (bussBodyAction phase (bussFieldMetadata col) (bussFieldMetadata row)) rem
          (fun p shift => dyadicEdgeAt (phaseEdges p ⟨r, hr⟩) (if shift then c - 1 else c)) =
        (layerGapCode (bussOrdinaryToken (phaseEdges phase ⟨r, hr⟩) r c))[rem.val]? := by
    rw [bussBodyActionBit_phase]
    exact bussBodyAction_correct phase col row m hlen (phaseEdges phase ⟨r, hr⟩) rem
  obtain ⟨hrow, _⟩ := bussFieldMetadata_spec row
  obtain ⟨_, _, hhigh, _, hlow⟩ := bussFieldMetadata_dyadic col m hlen
  change bussSymbolActionBit (bussSymbolAction k q _ _ _ _ _) rem _ = _
  unfold bussSymbolAction bussDispatchedToken
  rw [bussLayerDispatch_correct hB hH]
  by_cases hzero : l = 0
  · have hl : l < B * H + 1 := by omega
    have he : edges ⟨l, hl⟩ = phaseEdges .init := hedges ⟨l, hl⟩ .init (ite_eq_left hzero)
    rw [ite_eq_left hzero]
    rw [dite_eq_left hl, dite_eq_left hr, he]
    exact hb .init
  · by_cases hl : l < B * H + 1
    · let i := (l - 1) % H
      have hi : i < (layerGapMacroPhases k q).length := by
        rw [layerGapMacroPhases_length]
        exact Nat.mod_lt _ hH
      let phase := (layerGapMacroPhases k q)[i]
      have hp : (layerGapMacroPhases k q)[i]? = some phase := List.getElem?_eq_getElem hi
      have he : edges ⟨l, hl⟩ = phaseEdges phase := hedges ⟨l, hl⟩ phase
        ((ite_eq_right hzero).trans hp)
      rw [ite_eq_right hzero, ite_eq_left hl]
      rw [dite_eq_left hl, dite_eq_left hr, he]
      change bussSymbolActionBit (match (layerGapMacroPhases k q)[i]? with
          | none => BussSymbolAction.token none
          | some p => bussBodyAction p _ _) rem _ = _
      rw [hp]
      exact hb phase
    · by_cases he : l = B * H + 1
      · simp only [ite_eq_right hzero, ite_eq_right hl, ite_eq_left he, bussSymbolActionBit, hrow, hhigh, hlow]
      · simp only [ite_eq_right hzero, ite_eq_right hl, ite_eq_right he, bussSymbolActionBit, Option.bind_none]


end Agafonov.Closing.Holzer2
