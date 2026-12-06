module
public import Agafonov.Closing.Holzer2.BussAddressPreparation
public import Agafonov.Closing.Holzer2.BussAddressScans
@[expose] public section

/-!
# Decode the capped quotient on the shared tape file

Holzer (2002), Lemma 7, and Buss (1987), Sections 2–3.
After extraction and rewind, the same four tapes supply the two
position fields and the two layer fields to their finite scanners.
-/

namespace Agafonov.Closing.Holzer2

open Agafonov.Holzer

noncomputable section

abbrev extractRoutine (ops : List (Fin 4 × List ℕ)) :
    BussRoutine 1 7 (bussAddressExtract ops).control :=
  BussRoutine.ofMachine (bussAddressExtract ops)

abbrev scanRoutine (H : ℕ) (hH : 0 < H) :
    BussRoutine 1 7 (bussAddressScans H hH).control :=
  BussRoutine.ofMachine (bussAddressScans H hH)

def sendToAddressScan (ops : List (Fin 4 × List ℕ)) (H : ℕ) (hH : 0 < H)
    (candidate : Option Bool) (_ : Fin (bussAddressExtract ops).control) :
    Fin (bussAddressScans H hH).control :=
  (bussAddressScans H hH).start candidate

/-- Decode the four address fields on the tapes provided by the cap. -/
abbrev bussAddressDecode (ops : List (Fin 4 × List ℕ)) (H : ℕ) (hH : 0 < H) : HolzerLogtimeMachine :=
  bussControlCompose (extractRoutine ops) (scanRoutine H hH) (sendToAddressScan ops H hH)

/-- Start extraction at the capped address, keeping the candidate
available for the subsequent scans. -/
def bussAddressDecodeEntry (ops : List (Fin 4 × List ℕ)) (H : ℕ) (hH : 0 < H)
    (candidate : Option Bool) (address quotient : List Bool) (e mirror addrHead : ℕ) :
    HolzerLogtimeConfig (bussAddressDecode ops H hH) :=
  bussControlComposeLeft (extractRoutine ops) (scanRoutine H hH) (sendToAddressScan ops H hH)
    candidate (bussAddressExtractEntry ops address quotient e mirror addrHead)

/-- The address decoder starts on the actual tape placement produced
by the capped addressing sweep. -/
theorem bussAddressDecodeEntry_capped (ops : List (Fin 4 × List ℕ)) (H : ℕ) (hH : 0 < H)
    (F C : ℕ) (candidate : Option Bool) (address quotient : List Bool) (e mirror : ℕ)
    (rem : Fin 3) (overflow : Bool) :
    let z := bussCappedPrefixExit F C (T := 7) (by decide) candidate address quotient e mirror rem overflow
    let v := bussAddressDecodeEntry ops H hH candidate address quotient e mirror quotient.length
    z.head = v.head ∧ z.cells = v.cells :=
  bussAddressPreparationEntry_capped ops F C candidate address quotient e mirror rem overflow

/-- Recover the layer cutoffs, phase residue, and position flags from
the stopped address decoder. -/
def bussAddressDecodeResult (ops : List (Fin 4 × List ℕ)) (H : ℕ) (hH : 0 < H)
    (s : Fin (bussAddressDecode ops H hH).control) :
    Option ((ℕ × ℕ × ℕ) × (BussFieldMetadata × BussFieldMetadata)) :=
  (bussControlComposeRightState (extractRoutine ops) (scanRoutine H hH) (sendToAddressScan ops H hH) s).bind
    (bussAddressScansResult H hH)

private theorem addressDecode_scanEntry (H : ℕ) (hH : 0 < H) (candidate : Option Bool)
    (heads : Fin 9 → ℕ) (cells : Fin 9 → ℕ → Option (Bool ⊕ Fin 1))
    (h₅ : heads 5 = 0) (h₆ : heads 6 = 0) (h₇ : heads 7 = 0) (h₈ : heads 8 = 0) :
    bussAddressScansEntry H hH candidate heads cells =
      (⟨(bussAddressScans H hH).start candidate, heads, cells⟩ :
        HolzerLogtimeConfig (bussAddressScans H hH)) := by
  obtain ⟨hh, hc⟩ := bussAddressScansEntry_tapes H hH candidate heads cells h₅ h₆ h₇ h₈
  exact bussConfig_eq (M := bussAddressScans H hH)
    (a := bussAddressScansEntry H hH candidate heads cells)
    (b := ⟨(bussAddressScans H hH).start candidate, heads, cells⟩) rfl hh hc

private theorem addressDecode_scan (H : ℕ) (hH : 0 < H) (w : List Bool)
    (candidate : Option Bool) (time e : ℕ) (heads : Fin 9 → ℕ)
    (cells : Fin 9 → ℕ → Option (Bool ⊕ Fin 1)) (out : BussAddressWords)
    (hhead : heads 0 = e + 1) (hcells : cells 0 = bussRulerIndexTape e)
    (hfields : ∀ i : Fin 4, heads (bussAddressFieldPosition i) = 0 ∧
      cells (bussAddressFieldPosition i) = fun p => (out.fields i)[p]?.map Sum.inl) :
    let col := out.fields 0
    let row := out.fields 1
    let low := out.fields 2
    let high := out.fields 3
    let b := bussAddressScansSteps col row low high
    let M := bussAddressScans H hH
    let v := bussAddressScansExit H hH candidate heads cells col row low high
    bussContinue M w time (some ⟨M.start candidate, heads, cells⟩) b = some v ∧
      holzerLogtimeAction M w (time + b) v = none ∧
      bussAddressScansResult H hH v.state =
        some ((min 2 (bussLowValue low), min (H + 1) (bussLowValue high), bussLowValue (low ++ high) % H),
          (bussFieldMetadata col, bussFieldMetadata row)) ∧
      v.head 0 = e + 1 ∧ v.cells 0 = bussRulerIndexTape e ∧
      ∀ i : Fin 4, v.head (bussAddressFieldPosition i) = (out.fields i).length ∧
        v.cells (bussAddressFieldPosition i) = fun p => (out.fields i)[p]?.map Sum.inl := by
  let col := out.fields 0
  let row := out.fields 1
  let low := out.fields 2
  let high := out.fields 3
  let b := bussAddressScansSteps col row low high
  let M := bussAddressScans H hH
  let v := bussAddressScansExit H hH candidate heads cells col row low high
  let s : HolzerLogtimeConfig M := ⟨M.start candidate, heads, cells⟩
  have hentry : bussAddressScansEntry H hH candidate heads cells = s :=
    addressDecode_scanEntry H hH candidate heads cells
      (hfields 0).1 (hfields 1).1 (hfields 2).1 (hfields 3).1
  have hr := bussAddressScans_continue H hH w time candidate heads cells col row low high
    (fun i _ => congrFun (hfields 0).2 i) (fun i _ => congrFun (hfields 1).2 i)
    (fun i _ => congrFun (hfields 2).2 i) (fun i _ => congrFun (hfields 3).2 i)
  have he := congrArg (fun u : HolzerLogtimeConfig M =>
    bussContinue M w time (some u) b) hentry
  have hrun : bussContinue M w time (some s) b = some v := he.symm.trans hr
  have hstop := bussAddressScansExit_blocked H hH w (time + b) candidate heads cells col row low high
  have hresult := bussAddressScansExit_result H hH candidate heads cells col row low high
  obtain ⟨hc, hzero, h₅, h₆, h₇, h₈⟩ := bussAddressScansExit_tapes H hH candidate heads cells
    col row low high
  refine ⟨hrun, hstop, hresult, hzero.trans hhead, (congrFun hc 0).trans hcells, ?_⟩
  intro i
  refine ⟨?_, (congrFun hc (bussAddressFieldPosition i)).trans (hfields i).2⟩
  fin_cases i
  · exact h₅
  · exact h₆
  · exact h₇
  · exact h₈

private def addressDecodeExecution {c d : ℕ} {α : Type}
    (F : BussRoutine 1 7 c) (G : BussRoutine 1 7 d)
    (send : Option Bool → Fin c → Fin d) (candidate : Option Bool)
    (w : List Bool) (time a b e : ℕ) (out : BussAddressWords)
    (initial : HolzerLogtimeConfig F.toMachine) (observe : Fin d → Option α)
    (result : α) : Prop :=
    let M := bussControlCompose F G send
    ∃ z, bussContinue M w time (some (bussControlComposeLeft F G send candidate initial))
        (a + 1 + b) = some z ∧
      holzerLogtimeAction M w (time + (a + 1 + b)) z = none ∧
      (bussControlComposeRightState F G send z.state).bind observe = some result ∧
      z.head 0 = e + 1 ∧ z.cells 0 = bussRulerIndexTape e ∧
      ∀ i : Fin 4, z.head (bussAddressFieldPosition i) = (out.fields i).length ∧
        z.cells (bussAddressFieldPosition i) = fun p => (out.fields i)[p]?.map Sum.inl

private theorem addressDecode_compose {c d : ℕ} {α : Type}
    (F : BussRoutine 1 7 c) (G : BussRoutine 1 7 d)
    (send : Option Bool → Fin c → Fin d) (candidate : Option Bool)
    (w : List Bool) (time a b e : ℕ) (out : BussAddressWords)
    (initial mid : HolzerLogtimeConfig F.toMachine) (v : HolzerLogtimeConfig G.toMachine)
    (observe : Fin d → Option α) (result : α)
    (hfirst : bussContinue F.toMachine w time (some initial) a = some mid)
    (hblocked : holzerLogtimeAction F.toMachine w (time + a) mid = none)
    (hstart : send candidate mid.state = G.start candidate)
    (hscan : bussContinue G.toMachine w (time + a + 1)
      (some ⟨G.start candidate, mid.head, mid.cells⟩) b = some v)
    (hstop : holzerLogtimeAction G.toMachine w (time + a + 1 + b) v = none)
    (hresult : observe v.state = some result)
    (hhead : v.head 0 = e + 1) (hcells : v.cells 0 = bussRulerIndexTape e)
    (hfields : ∀ i : Fin 4, v.head (bussAddressFieldPosition i) = (out.fields i).length ∧
      v.cells (bussAddressFieldPosition i) = fun p => (out.fields i)[p]?.map Sum.inl) :
    addressDecodeExecution F G send candidate w time a b e out initial observe result := by
  have hentry : bussControlRestart (F := F) G send candidate mid =
      (⟨G.start candidate, mid.head, mid.cells⟩ : HolzerLogtimeConfig G.toMachine) :=
    congrArg (fun s : Fin d => (⟨s, mid.head, mid.cells⟩ : HolzerLogtimeConfig G.toMachine)) hstart
  have hsecond : bussContinue G.toMachine w (time + a + 1)
      (some (bussControlRestart (F := F) G send candidate mid)) b = some v := by
    rw [hentry]
    exact hscan
  let z := bussControlComposeRight F G send candidate v
  have hs := bussControlComposeRightState_config F G send candidate v
  have hread : (bussControlComposeRightState F G send z.state).bind observe = some result :=
    (congrArg (fun o : Option (Fin d) => o.bind observe) hs).trans hresult
  have hlast := bussControlComposeRight_blocked F G send w candidate (time + a + 1 + b) v hstop
  refine ⟨z, bussControlCompose_continue F G send w candidate time a b initial mid v
    hfirst hblocked hsecond, ?_, hread, hhead, hcells, hfields⟩
  simpa only [Nat.add_assoc] using hlast

private def addressDecodeExecutionFor (ops : List (Fin 4 × List ℕ)) (H : ℕ) (hH : 0 < H)
    (w address quotient : List Bool) (candidate : Option Bool) (time e mirror addrHead : ℕ) : Prop :=
    let out := bussAddressWordsTake e ops ⟨quotient, fun _ => []⟩
    let col := out.fields 0
    let row := out.fields 1
    let low := out.fields 2
    let high := out.fields 3
    let a := bussAddressPreparationSteps e ops + 1 + bussRulerMovesSteps e (bussAddressRewind ops)
    let b := bussAddressScansSteps col row low high
    addressDecodeExecution (extractRoutine ops) (scanRoutine H hH) (sendToAddressScan ops H hH)
      candidate w time a b e out (bussAddressExtractEntry ops address quotient e mirror addrHead)
      (bussAddressScansResult H hH)
      ((min 2 (bussLowValue low), min (H + 1) (bussLowValue high), bussLowValue (low ++ high) % H),
        (bussFieldMetadata col, bussFieldMetadata row))

private theorem addressDecodeExecutionFor_iff (ops : List (Fin 4 × List ℕ)) (H : ℕ) (hH : 0 < H)
    (w address quotient : List Bool) (candidate : Option Bool) (time e mirror addrHead : ℕ) :
    addressDecodeExecutionFor ops H hH w address quotient candidate time e mirror addrHead ↔
    (let out := bussAddressWordsTake e ops ⟨quotient, fun _ => []⟩
    let col := out.fields 0
    let row := out.fields 1
    let low := out.fields 2
    let high := out.fields 3
    let a := bussAddressPreparationSteps e ops + 1 + bussRulerMovesSteps e (bussAddressRewind ops)
    let b := bussAddressScansSteps col row low high
    let M := bussAddressDecode ops H hH
    ∃ z, bussContinue M w time
        (some (bussAddressDecodeEntry ops H hH candidate address quotient e mirror addrHead))
        (a + 1 + b) = some z ∧
      holzerLogtimeAction M w (time + (a + 1 + b)) z = none ∧
      bussAddressDecodeResult ops H hH z.state =
        some ((min 2 (bussLowValue low), min (H + 1) (bussLowValue high), bussLowValue (low ++ high) % H),
          (bussFieldMetadata col, bussFieldMetadata row)) ∧
      z.head 0 = e + 1 ∧ z.cells 0 = bussRulerIndexTape e ∧
      ∀ i : Fin 4, z.head (bussAddressFieldPosition i) = (out.fields i).length ∧
        z.cells (bussAddressFieldPosition i) = fun p => (out.fields i)[p]?.map Sum.inl) := Iff.rfl

private def AddressExtractEvidence {c : ℕ} (F : BussRoutine 1 7 c) (w : List Bool)
    (time a e : ℕ) (out : BussAddressWords) (initial : HolzerLogtimeConfig F.toMachine) : Prop :=
  ∃ mid : HolzerLogtimeConfig F.toMachine,
    bussContinue F.toMachine w time (some initial) a = some mid ∧
    holzerLogtimeAction F.toMachine w (time + a) mid = none ∧
    mid.head 0 = e + 1 ∧ mid.cells 0 = bussRulerIndexTape e ∧
    ∀ i : Fin 4, mid.head (bussAddressFieldPosition i) = 0 ∧
      mid.cells (bussAddressFieldPosition i) = fun p => (out.fields i)[p]?.map Sum.inl

private def AddressScanEvidenceFor {α : Type} (M : HolzerLogtimeMachine)
    (w : List Bool) (candidate : Option Bool) (time b e : ℕ)
    (heads : Fin (M.tapes + 2) → ℕ) (cells : Fin (M.tapes + 2) → ℕ → Option (Bool ⊕ Fin M.alphabet))
    (out : BussAddressWords) (observe : Fin M.control → Option α) (result : α)
    (ruler : ℕ → Option (Bool ⊕ Fin M.alphabet)) (position : Fin 4 → Fin (M.tapes + 2)) : Prop :=
  ∃ v : HolzerLogtimeConfig M,
    bussContinue M w time (some ⟨M.start candidate, heads, cells⟩) b = some v ∧
    holzerLogtimeAction M w (time + b) v = none ∧
    observe v.state = some result ∧
    v.head 0 = e + 1 ∧ v.cells 0 = ruler ∧
    ∀ i : Fin 4, v.head (position i) = (out.fields i).length ∧
      v.cells (position i) = fun p => (out.fields i)[p]?.map Sum.inl

private def AddressScanEvidence {d : ℕ} {α : Type} (G : BussRoutine 1 7 d)
    (w : List Bool) (candidate : Option Bool) (time b e : ℕ)
    (heads : Fin 9 → ℕ) (cells : Fin 9 → ℕ → Option (Bool ⊕ Fin 1))
    (out : BussAddressWords) (observe : Fin d → Option α) (result : α) : Prop :=
  AddressScanEvidenceFor G.toMachine w candidate time b e heads cells out observe result
    (bussRulerIndexTape e) bussAddressFieldPosition

private theorem addressScanEvidence_intro {α : Type} (M : HolzerLogtimeMachine)
    (w : List Bool) (candidate : Option Bool) (time b e : ℕ)
    (heads : Fin (M.tapes + 2) → ℕ) (cells : Fin (M.tapes + 2) → ℕ → Option (Bool ⊕ Fin M.alphabet))
    (out : BussAddressWords) (observe : Fin M.control → Option α) (result : α)
    (ruler : ℕ → Option (Bool ⊕ Fin M.alphabet)) (position : Fin 4 → Fin (M.tapes + 2))
    (v : HolzerLogtimeConfig M)
    (hv : bussContinue M w time (some ⟨M.start candidate, heads, cells⟩) b = some v ∧
      holzerLogtimeAction M w (time + b) v = none ∧
      observe v.state = some result ∧
      v.head 0 = e + 1 ∧ v.cells 0 = ruler ∧
      ∀ i : Fin 4, v.head (position i) = (out.fields i).length ∧
        v.cells (position i) = fun p => (out.fields i)[p]?.map Sum.inl) :
    AddressScanEvidenceFor M w candidate time b e heads cells out observe result ruler position :=
  ⟨v, hv⟩

private theorem addressScanEvidence_eta {α : Type} (M : HolzerLogtimeMachine)
    (w : List Bool) (candidate : Option Bool) (time b e : ℕ)
    (heads : Fin (M.tapes + 2) → ℕ) (cells : Fin (M.tapes + 2) → ℕ → Option (Bool ⊕ Fin M.alphabet))
    (out : BussAddressWords) (observe : Fin M.control → Option α) (result : α)
    (ruler : ℕ → Option (Bool ⊕ Fin M.alphabet)) (position : Fin 4 → Fin (M.tapes + 2)) :
    AddressScanEvidenceFor M w candidate time b e heads cells out observe result ruler position ↔
    AddressScanEvidenceFor (BussRoutine.ofMachine M).toMachine w candidate time b e heads cells
      out observe result ruler position := by
  cases M
  rfl

private theorem addressDecode_fromEvidence {c d : ℕ} {α : Type}
    (F : BussRoutine 1 7 c) (G : BussRoutine 1 7 d)
    (send : Option Bool → Fin c → Fin d) (candidate : Option Bool)
    (w : List Bool) (time a b e : ℕ) (out : BussAddressWords)
    (initial : HolzerLogtimeConfig F.toMachine) (observe : Fin d → Option α) (result : α)
    (hstart : ∀ s, send candidate s = G.start candidate)
    (hextract : AddressExtractEvidence F w time a e out initial)
    (hscanner : ∀ (heads : Fin 9 → ℕ) (cells : Fin 9 → ℕ → Option (Bool ⊕ Fin 1)),
      heads 0 = e + 1 → cells 0 = bussRulerIndexTape e →
      (∀ i : Fin 4, heads (bussAddressFieldPosition i) = 0 ∧
        cells (bussAddressFieldPosition i) = fun p => (out.fields i)[p]?.map Sum.inl) →
      AddressScanEvidence G w candidate (time + a + 1) b e heads cells out observe result) :
    addressDecodeExecution F G send candidate w time a b e out initial observe result := by
  obtain ⟨mid, hfirst, hblocked, hmidHead, hmidCells, hmidFields⟩ := hextract
  obtain ⟨v, hscan, hstop, hresult, hhead, hcells, hfields⟩ :=
    hscanner mid.head mid.cells hmidHead hmidCells hmidFields
  exact addressDecode_compose F G send candidate w time a b e out initial mid v observe result
    hfirst hblocked (hstart mid.state) hscan hstop hresult hhead hcells hfields

private theorem addressDecode_extractEvidence (ops : List (Fin 4 × List ℕ))
    (w address quotient : List Bool) (time e mirror addrHead : ℕ) :
    AddressExtractEvidence (extractRoutine ops) w time
      (bussAddressPreparationSteps e ops + 1 + bussRulerMovesSteps e (bussAddressRewind ops)) e
      (bussAddressWordsTake e ops ⟨quotient, fun _ => []⟩)
      (bussAddressExtractEntry ops address quotient e mirror addrHead) :=
  bussAddressExtract_run ops w address quotient time e mirror addrHead

private theorem addressDecode_scanEvidence (H : ℕ) (hH : 0 < H) (w : List Bool)
    (candidate : Option Bool) (time e : ℕ) (out : BussAddressWords)
    (heads : Fin 9 → ℕ) (cells : Fin 9 → ℕ → Option (Bool ⊕ Fin 1))
    (hhead : heads 0 = e + 1) (hcells : cells 0 = bussRulerIndexTape e)
    (hfields : ∀ i : Fin 4, heads (bussAddressFieldPosition i) = 0 ∧
      cells (bussAddressFieldPosition i) = fun p => (out.fields i)[p]?.map Sum.inl) :
    let col := out.fields 0
    let row := out.fields 1
    let low := out.fields 2
    let high := out.fields 3
    AddressScanEvidence (scanRoutine H hH) w candidate time
      (bussAddressScansSteps col row low high) e heads cells out (bussAddressScansResult H hH)
      ((min 2 (bussLowValue low), min (H + 1) (bussLowValue high), bussLowValue (low ++ high) % H),
        (bussFieldMetadata col, bussFieldMetadata row)) := by
  let col := out.fields 0
  let row := out.fields 1
  let low := out.fields 2
  let high := out.fields 3
  let b := bussAddressScansSteps col row low high
  let result := ((min 2 (bussLowValue low), min (H + 1) (bussLowValue high), bussLowValue (low ++ high) % H),
    (bussFieldMetadata col, bussFieldMetadata row))
  let M := bussAddressScans H hH
  let v : HolzerLogtimeConfig M := bussAddressScansExit H hH candidate heads cells col row low high
  have h : AddressScanEvidenceFor M w candidate time b e heads cells out
      (bussAddressScansResult H hH) result (bussRulerIndexTape e) bussAddressFieldPosition :=
    addressScanEvidence_intro M w candidate time b e heads cells out
      (bussAddressScansResult H hH) result (bussRulerIndexTape e) bussAddressFieldPosition v
      (addressDecode_scan H hH w candidate time e heads cells out hhead hcells hfields)
  exact (addressScanEvidence_eta M w candidate time b e heads cells out
    (bussAddressScansResult H hH) result (bussRulerIndexTape e) bussAddressFieldPosition).mp h

private theorem addressDecode_sendStart (ops : List (Fin 4 × List ℕ)) (H : ℕ) (hH : 0 < H)
    (candidate : Option Bool) (s : Fin (bussAddressExtract ops).control) :
    sendToAddressScan ops H hH candidate s = (scanRoutine H hH).start candidate := rfl

private theorem addressDecodeExecutionFor_holds (ops : List (Fin 4 × List ℕ)) (H : ℕ) (hH : 0 < H)
    (w address quotient : List Bool) (candidate : Option Bool) (time e mirror addrHead : ℕ) :
    addressDecodeExecutionFor ops H hH w address quotient candidate time e mirror addrHead := by
  let out := bussAddressWordsTake e ops ⟨quotient, fun _ => []⟩
  let col := out.fields 0
  let row := out.fields 1
  let low := out.fields 2
  let high := out.fields 3
  let F : BussRoutine 1 7 (bussAddressExtract ops).control := extractRoutine ops
  let G : BussRoutine 1 7 (bussAddressScans H hH).control := scanRoutine H hH
  let send := sendToAddressScan ops H hH
  let a := bussAddressPreparationSteps e ops + 1 + bussRulerMovesSteps e (bussAddressRewind ops)
  let b := bussAddressScansSteps col row low high
  let initial : HolzerLogtimeConfig F.toMachine := bussAddressExtractEntry ops address quotient e mirror addrHead
  let observe : Fin (bussAddressScans H hH).control → Option ((ℕ × ℕ × ℕ) × (BussFieldMetadata × BussFieldMetadata)) :=
    bussAddressScansResult H hH
  let result := ((min 2 (bussLowValue low), min (H + 1) (bussLowValue high), bussLowValue (low ++ high) % H),
    (bussFieldMetadata col, bussFieldMetadata row))
  have hstart : ∀ s, send candidate s = G.start candidate := addressDecode_sendStart ops H hH candidate
  have hx : AddressExtractEvidence F w time a e out initial :=
    addressDecode_extractEvidence ops w address quotient time e mirror addrHead
  have hg : ∀ (heads : Fin 9 → ℕ) (cells : Fin 9 → ℕ → Option (Bool ⊕ Fin 1)),
      heads 0 = e + 1 → cells 0 = bussRulerIndexTape e →
      (∀ i : Fin 4, heads (bussAddressFieldPosition i) = 0 ∧
        cells (bussAddressFieldPosition i) = fun p => (out.fields i)[p]?.map Sum.inl) →
      AddressScanEvidence G w candidate (time + a + 1) b e heads cells out observe result :=
    addressDecode_scanEvidence H hH w candidate (time + a + 1) e out
  exact addressDecode_fromEvidence F G send candidate w time a b e out initial observe result hstart hx hg

/-- Extraction and scanning use the physical capped-address tapes
and stop with the exact finite dispatch data. -/
theorem bussAddressDecode_run (ops : List (Fin 4 × List ℕ)) (H : ℕ) (hH : 0 < H)
    (w address quotient : List Bool) (candidate : Option Bool) (time e mirror addrHead : ℕ) :
    let out := bussAddressWordsTake e ops ⟨quotient, fun _ => []⟩
    let col := out.fields 0
    let row := out.fields 1
    let low := out.fields 2
    let high := out.fields 3
    let a := bussAddressPreparationSteps e ops + 1 + bussRulerMovesSteps e (bussAddressRewind ops)
    let b := bussAddressScansSteps col row low high
    let M := bussAddressDecode ops H hH
    ∃ z, bussContinue M w time
        (some (bussAddressDecodeEntry ops H hH candidate address quotient e mirror addrHead))
        (a + 1 + b) = some z ∧
      holzerLogtimeAction M w (time + (a + 1 + b)) z = none ∧
      bussAddressDecodeResult ops H hH z.state =
        some ((min 2 (bussLowValue low), min (H + 1) (bussLowValue high), bussLowValue (low ++ high) % H),
          (bussFieldMetadata col, bussFieldMetadata row)) ∧
      z.head 0 = e + 1 ∧ z.cells 0 = bussRulerIndexTape e ∧
      ∀ i : Fin 4, z.head (bussAddressFieldPosition i) = (out.fields i).length ∧
        z.cells (bussAddressFieldPosition i) = fun p => (out.fields i)[p]?.map Sum.inl :=
  (addressDecodeExecutionFor_iff ops H hH w address quotient candidate time e mirror addrHead).mp
    (addressDecodeExecutionFor_holds ops H hH w address quotient candidate time e mirror addrHead)

/-- The decode stage is logarithmic in the source length for every
fixed extraction schedule. Its cost is independent of the unused
address tail. -/
theorem bussAddressDecode_log (ops : List (Fin 4 × List ℕ)) :
    ∃ K, ∀ n quotient,
      let e := bussRulerExponent n
      let out := bussAddressWordsTake e ops ⟨quotient, fun _ => []⟩
      let a := bussAddressPreparationSteps e ops + 1 + bussRulerMovesSteps e (bussAddressRewind ops)
      let b := bussAddressScansSteps (out.fields 0) (out.fields 1) (out.fields 2) (out.fields 3)
      a + 1 + b ≤ K * (Nat.log 2 (n + 2) + 1) := by
  obtain ⟨A, hA⟩ := bussAddressExtract_log ops
  obtain ⟨D, hD⟩ := bussAddressPreparationSteps_log ops
  refine ⟨A + (4 * D + 8), fun n quotient => ?_⟩
  let L := Nat.log 2 (n + 2) + 1
  let e := bussRulerExponent n
  let out := bussAddressWordsTake e ops ⟨quotient, fun _ => []⟩
  let a := bussAddressPreparationSteps e ops + 1 + bussRulerMovesSteps e (bussAddressRewind ops)
  have ha : a ≤ A * L := hA n
  have hw (i : Fin 4) : (out.fields i).length ≤ D * L :=
    (bussAddressWordsTake_width_le e ops quotient i).trans (hD n)
  have hL : 1 ≤ L := by dsimp [L]; omega
  have he : 8 ≤ 8 * L := by simpa only [Nat.mul_one] using Nat.mul_le_mul_left 8 hL
  change a + 1 + bussAddressScansSteps (out.fields 0) (out.fields 1) (out.fields 2) (out.fields 3) ≤
    (A + (4 * D + 8)) * L
  rw [Nat.add_mul, Nat.add_mul, Nat.mul_assoc]
  unfold bussAddressScansSteps
  have h0 := hw 0
  have h1 := hw 1
  have h2 := hw 2
  have h3 := hw 3
  omega


end

end Agafonov.Closing.Holzer2
