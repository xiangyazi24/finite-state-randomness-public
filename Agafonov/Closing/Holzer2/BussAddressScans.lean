import Agafonov.Closing.Holzer2.BussControlCarry
import Agafonov.Closing.Holzer2.BussControlResume
import Agafonov.Closing.Holzer2.BussLayerScans
import Agafonov.Closing.Holzer2.BussRowColumnScans

/-!
# Scan all four address fields

Holzer (2002), Lemma 7, and Buss (1987), Sections 2–3. The stopped
layer control is retained while the column and row fields are scanned.
-/

namespace Agafonov.Closing.Holzer2

open Agafonov.Holzer

noncomputable section

private abbrev addressLayerRoutine (H : ℕ) (hH : 0 < H) :
    BussRoutine 1 7 (bussLayerScan H hH).control :=
  BussRoutine.ofMachine (bussLayerScan H hH)

private abbrev addressPositionRoutine : BussRoutine 1 7 bussRowColumnScan.control :=
  BussRoutine.ofMachine bussRowColumnScan

private def addressCarryInitial (H : ℕ) (hH : 0 < H) (candidate : Option Bool) :
    Fin (bussLayerScan H hH).control :=
  (bussLayerScan H hH).start candidate

private abbrev addressCarryRoutine (H : ℕ) (hH : 0 < H) :
    BussRoutine 1 7 (Fintype.card (Fin (bussLayerScan H hH).control × Fin bussRowColumnScan.control)) :=
  addressPositionRoutine.carry (α := Fin (bussLayerScan H hH).control) (addressCarryInitial H hH)

private def addressHandoff (H : ℕ) (hH : 0 < H) (candidate : Option Bool)
    (s : Fin (bussLayerScan H hH).control) :
    Fin (Fintype.card (Fin (bussLayerScan H hH).control × Fin bussRowColumnScan.control)) :=
  bussCarryState (Fin (bussLayerScan H hH).control) bussRowColumnScan.control
    s (bussRowColumnScan.start candidate)

private def addressScansCarryConfig (H : ℕ) (hH : 0 < H)
    (z : HolzerLogtimeConfig (bussLayerScan H hH)) (v : HolzerLogtimeConfig bussRowColumnScan) :
    HolzerLogtimeConfig (addressCarryRoutine H hH).toMachine :=
  ⟨bussCarryState (Fin (bussLayerScan H hH).control) bussRowColumnScan.control
    z.state v.state, v.head, v.cells⟩

/-- Scan the layer fields, then scan the position fields while carrying
the full completed layer control. -/
abbrev bussAddressScans (H : ℕ) (hH : 0 < H) : HolzerLogtimeMachine :=
  bussControlCompose (addressLayerRoutine H hH) (addressCarryRoutine H hH) (addressHandoff H hH)

private def addressScanHeads (heads : Fin 9 → ℕ) : Fin 9 → ℕ :=
  Function.update (Function.update heads 5 0) 6 0

/-- Begin with the four field heads at their origins. -/
def bussAddressScansEntry (H : ℕ) (hH : 0 < H) (candidate : Option Bool)
    (heads : Fin 9 → ℕ) (cells : Fin 9 → ℕ → Option (Bool ⊕ Fin 1)) :
    HolzerLogtimeConfig (bussAddressScans H hH) :=
  bussControlComposeLeft (addressLayerRoutine H hH) (addressCarryRoutine H hH)
    (addressHandoff H hH) candidate (bussLayerScanEntry H hH candidate (addressScanHeads heads) cells)

/-- If each field head is already at its origin, entering the scans
changes only the finite control. -/
theorem bussAddressScansEntry_tapes (H : ℕ) (hH : 0 < H) (candidate : Option Bool)
    (heads : Fin 9 → ℕ) (cells : Fin 9 → ℕ → Option (Bool ⊕ Fin 1))
    (h₅ : heads 5 = 0) (h₆ : heads 6 = 0) (h₇ : heads 7 = 0) (h₈ : heads 8 = 0) :
    let z := bussAddressScansEntry H hH candidate heads cells
    z.head = heads ∧ z.cells = cells := by
  have h₅' : Function.update heads 5 0 = heads := by
    rw [← h₅]
    exact Function.update_eq_self _ _
  have h₆' : Function.update heads 6 0 = heads := by
    rw [← h₆]
    exact Function.update_eq_self _ _
  have h₇' : Function.update heads 7 0 = heads := by
    rw [← h₇]
    exact Function.update_eq_self _ _
  have h₈' : Function.update heads 8 0 = heads := by
    rw [← h₈]
    exact Function.update_eq_self _ _
  refine ⟨?_, rfl⟩
  change Function.update (Function.update (Function.update (Function.update heads 5 0) 6 0) 8 0) 7 0 = heads
  rw [h₅', h₆', h₈', h₇']

/-- The final control includes both completed scans and each field head
is on its terminating blank. -/
def bussAddressScansExit (H : ℕ) (hH : 0 < H) (candidate : Option Bool)
    (heads : Fin 9 → ℕ) (cells : Fin 9 → ℕ → Option (Bool ⊕ Fin 1))
    (column row low high : List Bool) : HolzerLogtimeConfig (bussAddressScans H hH) :=
  let z : HolzerLogtimeConfig (bussLayerScan H hH) :=
    bussLayerScanExit H hH candidate (addressScanHeads heads) cells low high
  let v : HolzerLogtimeConfig bussRowColumnScan :=
    bussRowColumnScanExit candidate z.head cells column row
  bussControlComposeRight (addressLayerRoutine H hH) (addressCarryRoutine H hH)
    (addressHandoff H hH) candidate (addressScansCarryConfig H hH z v)

/-- The scans preserve the ruler and tape contents, and position each
field head just beyond the digits it read. -/
theorem bussAddressScansExit_tapes (H : ℕ) (hH : 0 < H) (candidate : Option Bool)
    (heads : Fin 9 → ℕ) (cells : Fin 9 → ℕ → Option (Bool ⊕ Fin 1)) (column row low high : List Bool) :
    let z := bussAddressScansExit H hH candidate heads cells column row low high
    z.cells = cells ∧ z.head 0 = heads 0 ∧ z.head 5 = column.length ∧ z.head 6 = row.length ∧
      z.head 7 = low.length ∧ z.head 8 = high.length :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Count the four field widths, one terminating read per field, and one
dispatch between each pair of neighboring scans. -/
def bussAddressScansSteps (column row low high : List Bool) : ℕ :=
  (low.length + high.length + 3) + 1 + (column.length + row.length + 3)

private def addressScansRead (H : ℕ) (hH : 0 < H)
    (q : Fin (Fintype.card (Fin (bussLayerScan H hH).control × Fin bussRowColumnScan.control))) :
    Option ((ℕ × ℕ × ℕ) × (BussFieldMetadata × BussFieldMetadata)) :=
  let p := bussCarryRead (Fin (bussLayerScan H hH).control) bussRowColumnScan.control q
  (bussLayerScanResult H hH p.1).bind fun layer =>
    (bussRowColumnScanResult p.2).map fun position => (layer, position)

/-- Decode the low cutoff, high cutoff and residue, followed by the
column and row metadata. -/
def bussAddressScansResult (H : ℕ) (hH : 0 < H) (s : Fin (bussAddressScans H hH).control) :
    Option ((ℕ × ℕ × ℕ) × (BussFieldMetadata × BussFieldMetadata)) :=
  (bussControlComposeRightState (addressLayerRoutine H hH) (addressCarryRoutine H hH)
    (addressHandoff H hH) s).bind (addressScansRead H hH)

private theorem addressScansRead_state (H : ℕ) (hH : 0 < H)
    (a : Fin (bussLayerScan H hH).control) (b : Fin bussRowColumnScan.control) :
    addressScansRead H hH
      (bussCarryState (Fin (bussLayerScan H hH).control) bussRowColumnScan.control a b) =
      (bussLayerScanResult H hH a).bind (fun layer =>
        (bussRowColumnScanResult b).map (fun position => (layer, position))) := by
  unfold addressScansRead
  rw [bussCarryRead_state]

private theorem addressScansRead_config (H : ℕ) (hH : 0 < H) (candidate : Option Bool)
    (u : HolzerLogtimeConfig (addressCarryRoutine H hH).toMachine) :
    bussAddressScansResult H hH (bussControlComposeRight
      (addressLayerRoutine H hH) (addressCarryRoutine H hH) (addressHandoff H hH) candidate u).state =
      addressScansRead H hH u.state := by
  have hstate := bussControlComposeRightState_config
    (addressLayerRoutine H hH) (addressCarryRoutine H hH) (addressHandoff H hH) candidate u
  exact congrArg (fun (o : Option (Fin (Fintype.card
    (Fin (bussLayerScan H hH).control × Fin bussRowColumnScan.control)))) =>
    o.bind (addressScansRead H hH)) hstate

private def addressScansRestartAt (H : ℕ) (hH : 0 < H) (candidate : Option Bool)
    (z : HolzerLogtimeConfig (bussLayerScan H hH)) (heads : Fin 9 → ℕ) :
    HolzerLogtimeConfig (addressCarryRoutine H hH).toMachine :=
  addressScansCarryConfig H hH z
    ⟨bussRowColumnScan.start candidate, heads, z.cells⟩

private theorem addressScansRestart_left (H : ℕ) (hH : 0 < H) (candidate : Option Bool)
    (z : HolzerLogtimeConfig (bussLayerScan H hH)) :
    bussControlRestart (F := addressLayerRoutine H hH)
      (addressCarryRoutine H hH) (addressHandoff H hH) candidate z =
      addressScansRestartAt H hH candidate z z.head := rfl

private theorem rowColumn_entry_state (candidate : Option Bool)
    (heads : Fin 9 → ℕ) (cells : Fin 9 → ℕ → Option (Bool ⊕ Fin 1)) :
    (bussRowColumnScanEntry candidate heads cells).state = bussRowColumnScan.start candidate := rfl

private theorem rowColumn_entry_heads (candidate : Option Bool)
    (heads : Fin 9 → ℕ) (cells : Fin 9 → ℕ → Option (Bool ⊕ Fin 1)) :
    (bussRowColumnScanEntry candidate heads cells).head =
      Function.update (Function.update heads 6 0) 5 0 := rfl

private theorem rowColumn_entry_cells (candidate : Option Bool)
    (heads : Fin 9 → ℕ) (cells : Fin 9 → ℕ → Option (Bool ⊕ Fin 1)) :
    (bussRowColumnScanEntry candidate heads cells).cells = cells := rfl

private theorem rowColumn_entry_explicit (candidate : Option Bool)
    (heads : Fin 9 → ℕ) (cells : Fin 9 → ℕ → Option (Bool ⊕ Fin 1)) :
    bussRowColumnScanEntry candidate heads cells =
      (⟨bussRowColumnScan.start candidate, Function.update (Function.update heads 6 0) 5 0, cells⟩ :
        HolzerLogtimeConfig bussRowColumnScan) := by
  exact bussConfig_eq (M := bussRowColumnScan)
    (a := bussRowColumnScanEntry candidate heads cells)
    (b := ⟨bussRowColumnScan.start candidate, Function.update (Function.update heads 6 0) 5 0, cells⟩)
    (rowColumn_entry_state candidate heads cells) (rowColumn_entry_heads candidate heads cells)
    (rowColumn_entry_cells candidate heads cells)

private theorem addressScansRestart_right (H : ℕ) (hH : 0 < H) (candidate : Option Bool)
    (z : HolzerLogtimeConfig (bussLayerScan H hH)) :
    addressScansCarryConfig H hH z (bussRowColumnScanEntry candidate z.head z.cells) =
      addressScansRestartAt H hH candidate z (Function.update (Function.update z.head 6 0) 5 0) := by
  exact congrArg (addressScansCarryConfig H hH z)
    (rowColumn_entry_explicit candidate z.head z.cells)

private theorem addressScansRestart (H : ℕ) (hH : 0 < H) (candidate : Option Bool)
    (z : HolzerLogtimeConfig (bussLayerScan H hH))
    (h5 : z.head 5 = 0) (h6 : z.head 6 = 0) :
    bussControlRestart (F := addressLayerRoutine H hH)
      (addressCarryRoutine H hH) (addressHandoff H hH) candidate z =
      addressScansCarryConfig H hH z (bussRowColumnScanEntry candidate z.head z.cells) := by
  have hh5 : Function.update z.head 5 0 = z.head := by
    rw [← h5]
    exact Function.update_eq_self _ _
  have hh6 : Function.update z.head 6 0 = z.head := by
    rw [← h6]
    exact Function.update_eq_self _ _
  have hh : z.head = Function.update (Function.update z.head 6 0) 5 0 := by
    rw [hh6, hh5]
  calc
    _ = addressScansRestartAt H hH candidate z z.head :=
      addressScansRestart_left H hH candidate z
    _ = addressScansRestartAt H hH candidate z (Function.update (Function.update z.head 6 0) 5 0) :=
      congrArg (addressScansRestartAt H hH candidate z) hh
    _ = _ := (addressScansRestart_right H hH candidate z).symm

private theorem addressScansLayerHeads (H : ℕ) (hH : 0 < H) (candidate : Option Bool)
    (heads : Fin 9 → ℕ) (cells : Fin 9 → ℕ → Option (Bool ⊕ Fin 1)) (low high : List Bool) :
    let z := bussLayerScanExit H hH candidate (addressScanHeads heads) cells low high
    z.head 5 = 0 ∧ z.head 6 = 0 := by
  let moved := Function.update (Function.update
    (Function.update (addressScanHeads heads) 8 0) 7 low.length) 8 high.length
  refine ⟨?_, ?_⟩
  · change moved 5 = 0
    simp only [moved, addressScanHeads, Function.update_of_ne (by decide : (5 : Fin 9) ≠ 8),
      Function.update_of_ne (by decide : (5 : Fin 9) ≠ 7),
      Function.update_of_ne (by decide : (5 : Fin 9) ≠ 6), Function.update_self]
  · change moved 6 = 0
    simp only [moved, addressScanHeads, Function.update_of_ne (by decide : (6 : Fin 9) ≠ 8),
      Function.update_of_ne (by decide : (6 : Fin 9) ≠ 7), Function.update_self]

private theorem addressScansCarry_continue (H : ℕ) (hH : 0 < H) (w : List Bool) (time steps : ℕ)
    (z : HolzerLogtimeConfig (bussLayerScan H hH)) (v₀ v : HolzerLogtimeConfig bussRowColumnScan)
    (hr : bussContinue bussRowColumnScan w time (some v₀) steps = some v) :
    bussContinue (addressCarryRoutine H hH).toMachine w time
      (some (addressScansCarryConfig H hH z v₀)) steps =
      some (addressScansCarryConfig H hH z v) := by
  let carry (s : HolzerLogtimeConfig bussRowColumnScan) :
      HolzerLogtimeConfig (addressCarryRoutine H hH).toMachine :=
    addressScansCarryConfig H hH z s
  have hc : bussContinue (addressCarryRoutine H hH).toMachine w time
      (some (carry v₀)) steps =
      (bussContinue bussRowColumnScan w time (some v₀) steps).map carry :=
    bussCarry_continue (α := Fin (bussLayerScan H hH).control)
      addressPositionRoutine (addressCarryInitial H hH) z.state w time steps (some v₀)
  have hm := congrArg (fun (o : Option (HolzerLogtimeConfig bussRowColumnScan)) => o.map carry) hr
  exact hc.trans hm

/-- From the four field origins, execute exactly the four widths plus
seven steps, reaching the configuration that carries both results. -/
theorem bussAddressScans_continue (H : ℕ) (hH : 0 < H) (w : List Bool) (time : ℕ)
    (candidate : Option Bool) (heads : Fin 9 → ℕ) (cells : Fin 9 → ℕ → Option (Bool ⊕ Fin 1))
    (column row low high : List Bool)
    (hcolumn : ∀ k ≤ column.length, cells 5 k = column[k]?.map Sum.inl)
    (hrow : ∀ k ≤ row.length, cells 6 k = row[k]?.map Sum.inl)
    (hlow : ∀ k ≤ low.length, cells 7 k = low[k]?.map Sum.inl)
    (hhigh : ∀ k ≤ high.length, cells 8 k = high[k]?.map Sum.inl) :
    bussContinue (bussAddressScans H hH) w time
        (some (bussAddressScansEntry H hH candidate heads cells))
        (bussAddressScansSteps column row low high) =
      some (bussAddressScansExit H hH candidate heads cells column row low high) := by
  let a := low.length + high.length + 3
  let b := column.length + row.length + 3
  let z₀ := bussLayerScanEntry H hH candidate (addressScanHeads heads) cells
  let z := bussLayerScanExit H hH candidate (addressScanHeads heads) cells low high
  let v₀ := bussRowColumnScanEntry candidate z.head cells
  let v := bussRowColumnScanExit candidate z.head cells column row
  have hfirst : bussContinue (bussLayerScan H hH) w time (some z₀) a = some z :=
    bussLayerScan_continue H hH w time candidate (addressScanHeads heads) cells low high hlow hhigh
  have hstop : holzerLogtimeAction (bussLayerScan H hH) w (time + a) z = none :=
    bussLayerScanExit_blocked H hH w (time + a) candidate (addressScanHeads heads) cells low high
  have hrun : bussContinue bussRowColumnScan w (time + a + 1) (some v₀) b = some v :=
    bussRowColumnScan_continue w (time + a + 1) candidate z.head cells column row hcolumn hrow
  obtain ⟨h5, h6⟩ := addressScansLayerHeads H hH candidate heads cells low high
  have hrestart : bussControlRestart (F := addressLayerRoutine H hH)
      (addressCarryRoutine H hH) (addressHandoff H hH) candidate z =
        addressScansCarryConfig H hH z v₀ :=
    addressScansRestart H hH candidate z h5 h6
  have hsecond : bussContinue (addressCarryRoutine H hH).toMachine w (time + a + 1)
      (some (bussControlRestart (F := addressLayerRoutine H hH)
        (addressCarryRoutine H hH) (addressHandoff H hH) candidate z)) b =
      some (addressScansCarryConfig H hH z v) := by
    have he := congrArg (fun (u : HolzerLogtimeConfig (addressCarryRoutine H hH).toMachine) =>
      bussContinue (addressCarryRoutine H hH).toMachine w (time + a + 1) (some u) b) hrestart
    exact he.trans (addressScansCarry_continue H hH w (time + a + 1) b z v₀ v hrun)
  exact bussControlCompose_continue (addressLayerRoutine H hH) (addressCarryRoutine H hH)
    (addressHandoff H hH) w candidate time a b z₀ z
    (addressScansCarryConfig H hH z v)
    hfirst hstop hsecond

/-- The combined exit has no further local action. -/
theorem bussAddressScansExit_blocked (H : ℕ) (hH : 0 < H) (w : List Bool) (time : ℕ)
    (candidate : Option Bool) (heads : Fin 9 → ℕ) (cells : Fin 9 → ℕ → Option (Bool ⊕ Fin 1))
    (column row low high : List Bool) :
    holzerLogtimeAction (bussAddressScans H hH) w time
      (bussAddressScansExit H hH candidate heads cells column row low high) = none := by
  let z := bussLayerScanExit H hH candidate (addressScanHeads heads) cells low high
  let v := bussRowColumnScanExit candidate z.head cells column row
  exact bussControlComposeRight_blocked (addressLayerRoutine H hH) (addressCarryRoutine H hH)
    (addressHandoff H hH) w candidate time
    (addressScansCarryConfig H hH z v)
    ((bussCarry_blocked (α := Fin (bussLayerScan H hH).control)
      addressPositionRoutine (addressCarryInitial H hH) z.state w time v).2
      (bussRowColumnScanExit_blocked w time candidate z.head cells column row))

/-- The combined exit recovers the exact layer results and the two
position metadata records. -/
theorem bussAddressScansExit_result (H : ℕ) (hH : 0 < H) (candidate : Option Bool)
    (heads : Fin 9 → ℕ) (cells : Fin 9 → ℕ → Option (Bool ⊕ Fin 1)) (column row low high : List Bool) :
    bussAddressScansResult H hH
        (bussAddressScansExit H hH candidate heads cells column row low high).state =
      some ((min 2 (bussLowValue low), min (H + 1) (bussLowValue high),
        bussLowValue (low ++ high) % H), (bussFieldMetadata column, bussFieldMetadata row)) := by
  let z := bussLayerScanExit H hH candidate (addressScanHeads heads) cells low high
  let v := bussRowColumnScanExit candidate z.head cells column row
  let u : HolzerLogtimeConfig (addressCarryRoutine H hH).toMachine :=
    addressScansCarryConfig H hH z v
  calc
    _ = addressScansRead H hH u.state := addressScansRead_config H hH candidate u
    _ = (bussLayerScanResult H hH z.state).bind (fun layer =>
        (bussRowColumnScanResult v.state).map (fun position => (layer, position))) :=
      addressScansRead_state H hH z.state v.state
    _ = _ := by
      rw [show bussLayerScanResult H hH z.state = _ from
        bussLayerScanExit_result H hH candidate (addressScanHeads heads) cells low high]
      rewrite [show bussRowColumnScanResult v.state = _ from
        bussRowColumnScanExit_result candidate z.head cells column row]
      rfl


end

end Agafonov.Closing.Holzer2
