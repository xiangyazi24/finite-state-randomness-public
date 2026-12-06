module
public import Agafonov.Closing.Holzer2.BussDyadicEdgeTail
public import Agafonov.Closing.Holzer2.BussEdgeRun
public import Agafonov.Closing.Holzer2.BussEdgeTarget
public import Agafonov.Closing.Holzer2.BussDyadicDispatch
public import Agafonov.Closing.Holzer2.BussDyadicProjection
public import Agafonov.Closing.Holzer2.BussMountedAddressDecode
public import Agafonov.Closing.Holzer2.BussSymbolTail
@[expose] public section

/-!
# A finite-control evaluator for the dyadic reduction

Holzer (2002), Lemma 7, and Buss (1987), Sections 2–3.
The capped quotient and remainder enter the field decoder. Its
finite observations select a structural answer or a numbered edge.
-/

namespace Agafonov.Closing.Holzer2

open Agafonov.Holzer

noncomputable section

theorem machine_macro_pos (k q : ℕ) : 0 < layerGapMacroLength k q := by
  simp [layerGapMacroLength]

abbrev MachineFlags := Fin 3 × Bool

def lowerDecoderTapes (k : ℕ) : Fin 9 ↪ Fin ((11 + 2 * k) + 2) :=
  ⟨Fin.castLE (by omega), fun _ _ h => Fin.ext (congrArg (fun i : Fin ((11 + 2 * k) + 2) => i.val) h)⟩

def machinePasses (k q C p : ℕ) : List (Fin 4 × List ℕ) :=
  bussDyadicAddressPasses k q (p + 1) (C + p)

abbrev machineDecoder (k q C p : ℕ) : HolzerLogtimeMachine :=
  bussAddressDecode (machinePasses k q C p) (layerGapMacroLength k q) (machine_macro_pos k q)

abbrev machineCarryDecoder (k q C p : ℕ) :
    BussRoutine 1 (11 + 2 * k) (Fintype.card (MachineFlags × Fin (machineDecoder k q C p).control)) :=
  bussMountedAddressDecode (machinePasses k q C p) (layerGapMacroLength k q) (machine_macro_pos k q)
    (lowerDecoderTapes k)

def symbolHandoffFor {k q d c t : ℕ} (G : BussRoutine 1 t c)
    (observe : Fin d → Option ((ℕ × ℕ × ℕ) × (BussFieldMetadata × BussFieldMetadata)))
    (choose : BussFieldMetadata → BussFieldMetadata → Option Bool → Fin 3 →
      LayerGapConfigPhase k q → Bool → Fin c)
    (candidate : Option Bool) (s : Fin (Fintype.card (MachineFlags × Fin d))) :
    Fin (Fintype.card (Bool ⊕ Fin c)) :=
  let decoded := bussCarryRead MachineFlags d s
  match observe decoded.2 with
  | none => bussSymbolTailStart G (fun _ _ (_ : LayerGapConfigPhase k q) _ => G.start candidate)
      candidate decoded.1.1 decoded.1.2 (.token none)
  | some ((low, high, residue), (column, row)) =>
      bussSymbolTailStart G (choose row column) candidate decoded.1.1 decoded.1.2
        (bussSymbolAction k q high low residue column row)

def machineSymbolHandoff {k q : ℕ} (M : HolzerMachine Bool k q) (det : Bool) (C p : ℕ)
    (candidate : Option Bool) (s : Fin (Fintype.card (MachineFlags × Fin (machineDecoder k q C p).control))) :
    Fin (Fintype.card (Bool ⊕ Fin (bussDyadicEdgeProgram M det).control)) :=
  symbolHandoffFor (bussDyadicEdgeProgram M det).routine
    (bussAddressDecodeResult (machinePasses k q C p) (layerGapMacroLength k q) (machine_macro_pos k q))
    (bussDyadicEdgeStart M det) candidate s

private theorem symbolHandoffFor_observed {k q d c t : ℕ} (G : BussRoutine 1 t c)
    (observe : Fin d → Option ((ℕ × ℕ × ℕ) × (BussFieldMetadata × BussFieldMetadata)))
    (choose : BussFieldMetadata → BussFieldMetadata → Option Bool → Fin 3 →
      LayerGapConfigPhase k q → Bool → Fin c)
    (candidate : Option Bool) (s : Fin (Fintype.card (MachineFlags × Fin d)))
    (rem : Fin 3) (overflow : Bool) (high low residue : ℕ) (col row : BussFieldMetadata)
    (hflags : (bussCarryRead MachineFlags d s).1 = (rem, overflow))
    (hobs : observe (bussCarryRead MachineFlags d s).2 = some ((low, high, residue), (col, row))) :
    symbolHandoffFor G observe choose candidate s =
      bussSymbolTailStart G (choose row col) candidate rem overflow (bussSymbolAction k q high low residue col row) := by
  unfold symbolHandoffFor
  dsimp only
  rewrite [hobs, hflags]
  rfl

/-- Read the capped quotient and evaluate the structural token or
numbered edge using the finite decode information. -/
abbrev bussDyadicSuffix {k q : ℕ} (M : HolzerMachine Bool k q) (det : Bool) (C p : ℕ) :
    HolzerLogtimeMachine :=
  bussControlCompose (machineCarryDecoder k q C p) (bussSymbolTail (bussDyadicEdgeProgram M det).routine)
    (machineSymbolHandoff M det C p)

def machineDecoderStart (k q C p : ℕ) (candidate : Option Bool) (rem : Fin 3) (overflow : Bool) :
    Fin (Fintype.card (MachineFlags × Fin (machineDecoder k q C p).control)) :=
  bussCarryState MachineFlags (machineDecoder k q C p).control (rem, overflow)
    (bussAddressDecodeEntry (machinePasses k q C p) (layerGapMacroLength k q)
      (machine_macro_pos k q) candidate [] [] 0 0 0).state

def suffixStartFor {t c d : ℕ} (F : BussRoutine 1 t c) (G : BussRoutine 1 t d)
    (send : Option Bool → Fin c → Fin d) (candidate : Option Bool) (s : Fin c) :
    Fin (bussControlCompose F G send).control :=
  (bussControlComposeLeft F G send candidate ⟨s, fun _ => 0, fun _ _ => none⟩).state

/-- Initialize the field decoder with the exact capped-address flags. -/
def bussDyadicSuffixStart {k q : ℕ} (M : HolzerMachine Bool k q) (det : Bool) (C p : ℕ)
    (candidate : Option Bool) (rem : Fin 3) (overflow : Bool) : Fin (bussDyadicSuffix M det C p).control :=
  suffixStartFor (machineCarryDecoder k q C p) (bussSymbolTail (bussDyadicEdgeProgram M det).routine)
    (machineSymbolHandoff M det C p) candidate (machineDecoderStart k q C p candidate rem overflow)

/-- The physical oracle machine with capped addressing and the
field decoder on the same tapes as the numbered edge predicate. -/
abbrev bussDyadicMachine {k q : ℕ} (M : HolzerMachine Bool k q) (det : Bool) (C p : ℕ) :
    HolzerLogtimeMachine :=
  let F := bussCappedPrefix p (C + p) (T := 11 + 2 * k) (by omega)
  let G : BussRoutine 1 (11 + 2 * k) (bussDyadicSuffix M det C p).control :=
    BussRoutine.ofMachine (bussDyadicSuffix M det C p)
  bussControlCompose F G (bussCappedResume p (C + p) G (bussDyadicSuffixStart M det C p))

private def SuffixOnMachine (R : HolzerLogtimeMachine) (w : List Bool) (time bound : ℕ)
    (start : Fin R.control) (heads : Fin (R.tapes + 2) → ℕ)
    (cells : Fin (R.tapes + 2) → ℕ → Option (Bool ⊕ Fin R.alphabet)) (wanted : Prop) : Prop :=
    ∃ steps, ∃ z : HolzerLogtimeConfig R, steps ≤ bound ∧
      bussContinue R w time (some ⟨start, heads, cells⟩) steps = some z ∧
      holzerLogtimeAction R w (time + steps) z = none ∧ (R.accept z.state = true ↔ wanted)

private theorem suffixOnMachine_eta (R : HolzerLogtimeMachine) (w : List Bool) (time bound : ℕ)
    (start : Fin R.control) (heads : Fin (R.tapes + 2) → ℕ)
    (cells : Fin (R.tapes + 2) → ℕ → Option (Bool ⊕ Fin R.alphabet)) (wanted : Prop) :
    SuffixOnMachine R w time bound start heads cells wanted ↔
      SuffixOnMachine (BussRoutine.ofMachine R).toMachine w time bound start heads cells wanted := by
  cases R
  rfl

private def SuffixExecution {t c d : ℕ}
    (F : BussRoutine 1 t c) (G : BussRoutine 1 t d)
    (send : Option Bool → Fin c → Fin d) (candidate : Option Bool)
    (w : List Bool) (time bound : ℕ) (init : HolzerLogtimeConfig F.toMachine)
    (wanted : Prop) : Prop :=
    SuffixOnMachine (bussControlCompose F G send) w time bound
      (bussControlComposeLeft F G send candidate init).state init.head init.cells wanted

private theorem suffixComposeRun {t c d : ℕ}
    (F : BussRoutine 1 t c) (G : BussRoutine 1 t d)
    (send : Option Bool → Fin c → Fin d) (candidate : Option Bool)
    (w : List Bool) (time a b A B L : ℕ)
    (init mid : HolzerLogtimeConfig F.toMachine) (v : HolzerLogtimeConfig G.toMachine)
    (start : Fin d) (wanted : Prop)
    (hL : 1 ≤ L) (ha : a ≤ A * L) (ht : b ≤ B * L)
    (hfirst : bussContinue F.toMachine w time (some init) a = some mid)
    (hblock : holzerLogtimeAction F.toMachine w (time + a) mid = none)
    (hstate : send candidate mid.state = start)
    (hsecond : bussContinue G.toMachine w (time + a + 1) (some ⟨start, mid.head, mid.cells⟩) b = some v)
    (hstop : holzerLogtimeAction G.toMachine w (time + a + 1 + b) v = none)
    (haccept : G.accept v.state = true ↔ wanted) :
    SuffixExecution F G send candidate w time ((A + 1 + B) * L) init wanted := by
  have hentry : bussControlRestart (F := F) G send candidate mid =
      (⟨start, mid.head, mid.cells⟩ : HolzerLogtimeConfig G.toMachine) :=
    congrArg (fun s : Fin d => (⟨s, mid.head, mid.cells⟩ : HolzerLogtimeConfig G.toMachine)) hstate
  have hrun₂ : bussContinue G.toMachine w (time + a + 1)
      (some (bussControlRestart (F := F) G send candidate mid)) b = some v := by
    rw [hentry]
    exact hsecond
  let z := bussControlComposeRight F G send candidate v
  have hrun := bussControlCompose_continue F G send w candidate time a b init mid v hfirst hblock hrun₂
  have hs := bussControlComposeRight_blocked F G send w candidate (time + a + 1 + b) v hstop
  have hac := bussControlComposeRight_accept F G send candidate v
  refine ⟨a + 1 + b, z, ?_, hrun, ?_, ?_⟩
  · rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]
    exact Nat.add_le_add (Nat.add_le_add ha hL) ht
  · simpa only [Nat.add_assoc] using hs
  · change (bussControlCompose F G send).accept (bussControlComposeRight F G send candidate v).state = true ↔ wanted
    rw [hac]
    exact haccept

private def suffixExecutionFor {k q : ℕ} (M : HolzerMachine Bool k q) (det : Bool) (C p : ℕ)
    (K : ℕ) (w address quotient : List Bool) (candidate : Option Bool)
    (time mirror : ℕ) (rem : Fin 3) (overflow : Bool) : Prop :=
  let F := machineCarryDecoder k q C p
  let G := bussSymbolTail (bussDyadicEdgeProgram M det).routine
  let e := bussRulerExponent w.length
  let init := bussCappedSymbolEntry p (C + p) (T := 11 + 2 * k)
    (d := Fintype.card (MachineFlags × Fin (machineDecoder k q C p).control))
    (by omega) F (machineDecoderStart k q C p) candidate address quotient e mirror rem overflow
  SuffixExecution F G (machineSymbolHandoff M det C p) candidate w time
    (K * (Nat.log 2 (w.length + 2) + 1)) init
    ((if overflow then none else (dyadicReductionWord M det w)[3 * bussBinaryValue quotient + rem.val]?) =
      candidate)

private theorem suffixExecutionFor_iff {k q : ℕ} (M : HolzerMachine Bool k q) (det : Bool) (C p : ℕ)
    (K : ℕ) (w address quotient : List Bool) (candidate : Option Bool)
    (time mirror : ℕ) (rem : Fin 3) (overflow : Bool) :
    suffixExecutionFor M det C p K w address quotient candidate time mirror rem overflow ↔
    (let G : BussRoutine 1 (11 + 2 * k) (bussDyadicSuffix M det C p).control :=
       BussRoutine.ofMachine (bussDyadicSuffix M det C p)
     let e := bussRulerExponent w.length
     ∃ steps, ∃ z : HolzerLogtimeConfig G.toMachine, steps ≤ K * (Nat.log 2 (w.length + 2) + 1) ∧
        bussContinue G.toMachine w time
          (some (bussCappedSymbolEntry p (C + p) (T := 11 + 2 * k)
            (d := (bussDyadicSuffix M det C p).control) (by omega) G (bussDyadicSuffixStart M det C p)
            candidate address quotient e mirror rem overflow)) steps = some z ∧
        holzerLogtimeAction G.toMachine w (time + steps) z = none ∧
        (G.toMachine.accept z.state = true ↔
          (if overflow then none else (dyadicReductionWord M det w)[3 * bussBinaryValue quotient + rem.val]?) =
            candidate)) := by
  let R := bussDyadicSuffix M det C p
  let cap := bussCappedPrefixExit p (C + p) (T := 11 + 2 * k) (by omega)
    candidate address quotient (bussRulerExponent w.length) mirror rem overflow
  exact suffixOnMachine_eta R w time (K * (Nat.log 2 (w.length + 2) + 1))
    (bussDyadicSuffixStart M det C p candidate rem overflow) cap.head cap.cells
    ((if overflow then none else (dyadicReductionWord M det w)[3 * bussBinaryValue quotient + rem.val]?) = candidate)

private def SuffixDecodeEvidence {t c : ℕ} (F : BussRoutine 1 t c)
    (w : List Bool) (time a : ℕ) (init : HolzerLogtimeConfig F.toMachine)
    (ready : HolzerLogtimeConfig F.toMachine → Prop) : Prop :=
  ∃ z, bussContinue F.toMachine w time (some init) a = some z ∧
    holzerLogtimeAction F.toMachine w (time + a) z = none ∧ ready z

private def SuffixDecodeEvidenceRaw {t c : ℕ} (F : BussRoutine 1 t c)
    (w : List Bool) (time a : ℕ) (init : HolzerLogtimeConfig F.toMachine)
    (ready : Fin c → (Fin (t + 2) → ℕ) → (Fin (t + 2) → ℕ → Option (Bool ⊕ Fin 1)) → Prop) : Prop :=
  SuffixDecodeEvidence F w time a init (fun z => ready z.state z.head z.cells)

private def SuffixTailEvidence {t d : ℕ} (G : BussRoutine 1 t d)
    (w : List Bool) (time bound : ℕ) (start : Fin d)
    (heads : Fin (t + 2) → ℕ) (cells : Fin (t + 2) → ℕ → Option (Bool ⊕ Fin 1))
    (wanted : Prop) : Prop :=
  ∃ b v, b ≤ bound ∧ bussContinue G.toMachine w time (some ⟨start, heads, cells⟩) b = some v ∧
    holzerLogtimeAction G.toMachine w (time + b) v = none ∧ (G.accept v.state = true ↔ wanted)

private def SuffixTailFamilyEvidence {t c d : ℕ} (G : BussRoutine 1 t d)
    (w : List Bool) (time bound : ℕ) (send : Fin c → Fin d)
    (ready : Fin c → (Fin (t + 2) → ℕ) → (Fin (t + 2) → ℕ → Option (Bool ⊕ Fin 1)) → Prop)
    (wanted : Prop) : Prop :=
  ∀ s heads cells, ready s heads cells →
    SuffixTailEvidence G w time bound (send s) heads cells wanted

private theorem suffixTailEvidence_change {t d : ℕ} (G : BussRoutine 1 t d)
    (w : List Bool) (time bound : ℕ) (start start' : Fin d)
    (heads : Fin (t + 2) → ℕ) (cells : Fin (t + 2) → ℕ → Option (Bool ⊕ Fin 1))
    (wanted wanted' : Prop) (hstart : start = start') (hwanted : wanted ↔ wanted')
    (h : SuffixTailEvidence G w time bound start' heads cells wanted) :
    SuffixTailEvidence G w time bound start heads cells wanted' := by
  rw [hstart, ← propext hwanted]
  exact h

private theorem suffixComposeFromEvidence {t c d : ℕ}
    (F : BussRoutine 1 t c) (G : BussRoutine 1 t d)
    (send : Option Bool → Fin c → Fin d) (candidate : Option Bool)
    (w : List Bool) (time a A B L : ℕ) (init : HolzerLogtimeConfig F.toMachine)
    (wanted : Prop) (ready : Fin c → (Fin (t + 2) → ℕ) →
      (Fin (t + 2) → ℕ → Option (Bool ⊕ Fin 1)) → Prop)
    (hL : 1 ≤ L) (htime : a ≤ A * L)
    (hdecode : SuffixDecodeEvidenceRaw F w time a init ready)
    (htail : SuffixTailFamilyEvidence G w (time + a + 1) (B * L) (send candidate) ready wanted) :
    SuffixExecution F G send candidate w time ((A + 1 + B) * L) init wanted := by
  obtain ⟨z, hr, hb, hd⟩ := hdecode
  obtain ⟨b, v, ht, hv, hs, ha⟩ := htail z.state z.head z.cells hd
  have hstop : holzerLogtimeAction G.toMachine w (time + a + 1 + b) v = none := hs
  exact suffixComposeRun F G send candidate w time a b A B L init z v
    (send candidate z.state) wanted hL htime ht hr hb rfl hv hstop ha

private def machineDecodeReady (k q C p : ℕ) (w address quotient : List Bool)
    (candidate : Option Bool) (mirror : ℕ) (rem : Fin 3) (overflow : Bool)
    (state : Fin (Fintype.card (MachineFlags × Fin (machineDecoder k q C p).control)))
    (heads : Fin ((11 + 2 * k) + 2) → ℕ)
    (cells : Fin ((11 + 2 * k) + 2) → ℕ → Option (Bool ⊕ Fin 1)) : Prop :=
  let e := bussRulerExponent w.length
  let ops := machinePasses k q C p
  let H := layerGapMacroLength k q
  let out := bussAddressWordsTake e ops ⟨quotient, fun _ => []⟩
  let cap := bussCappedPrefixExit p (C + p) (T := 11 + 2 * k) (by omega)
    candidate address quotient e mirror rem overflow
  BussMountedAddressDecodeExitFor
    (bussAddressDecodeResult ops H (machine_macro_pos k q))
    ((min 2 (bussLowValue (out.fields 2)), min (H + 1) (bussLowValue (out.fields 3)),
      bussLowValue (out.fields 2 ++ out.fields 3) % H),
      (bussFieldMetadata (out.fields 0), bussFieldMetadata (out.fields 1)))
    (lowerDecoderTapes k) e out rem overflow cap.head cap.cells state heads cells ∧
    ∀ j : Fin ((11 + 2 * k) + 2), 9 ≤ j.val → heads j = 0 ∧ cells j = fun _ => none

private theorem machineDecode_evidence (k q C p : ℕ) (w address quotient : List Bool)
    (candidate : Option Bool) (time mirror : ℕ) (rem : Fin 3) (overflow : Bool) :
    let F := machineCarryDecoder k q C p
    let e := bussRulerExponent w.length
    let init := bussCappedSymbolEntry p (C + p) (T := 11 + 2 * k)
      (d := Fintype.card (MachineFlags × Fin (machineDecoder k q C p).control))
      (by omega) F (machineDecoderStart k q C p) candidate address quotient e mirror rem overflow
    SuffixDecodeEvidenceRaw F w time (bussMountedAddressDecodeSteps (machinePasses k q C p) e quotient)
      init (machineDecodeReady k q C p w address quotient candidate mirror rem overflow) :=
  bussMountedAddressDecode_run_capped p (C + p) (by omega)
    (machinePasses k q C p) (layerGapMacroLength k q) (machine_macro_pos k q)
    (lowerDecoderTapes k) (fun _ => rfl) w address quotient time (bussRulerExponent w.length) mirror
    candidate rem overflow

private theorem symbolTail_evidence {k q : ℕ} (M : HolzerMachine Bool k q) (det : Bool)
    (w row col : List Bool) (time : ℕ) (candidate : Option Bool) (rem : Fin 3) (overflow : Bool)
    (action : BussSymbolAction k q) (hk : 0 < k)
    (heads : Fin ((11 + 2 * k) + 2) → ℕ)
    (cells : Fin ((11 + 2 * k) + 2) → ℕ → Option (Bool ⊕ Fin 1))
    (hinput : ∀ (phase : LayerGapConfigPhase k q) (shift : Bool),
      BussEdgeInput w row col (bussDyadicEdgeInput row col candidate rem phase shift heads cells))
    (hr : bussLowValue row < dyadicConfigWidth k q w.length)
    (htarget : ∀ (phase : LayerGapConfigPhase k q) (shift : Bool), action = .edge phase shift →
      let v := if shift then bussLowValue col - 1 else bussLowValue col
      v < dyadicConfigWidth k q w.length ∧ bussLowValue col = v + shift.toNat ∧
        (bussDyadicEdgeData k q (bussFieldMetadata row) (bussFieldMetadata col) candidate rem phase shift).2.relay 1 =
          decide (v = 0)) :
    let edge := (bussDyadicEdgeProgram M det).routine
    let G := bussSymbolTail edge
    let start := bussSymbolTailStart edge
      (bussDyadicEdgeStart M det (bussFieldMetadata row) (bussFieldMetadata col)) candidate rem overflow action
    SuffixTailEvidence G w time (2 * bussEdgeTimeConstant k q * (Nat.log 2 (w.length + 2) + 1))
      start heads cells
      ((if overflow then none else bussSymbolActionBit action rem (bussDyadicEdgeFn M det w row col hr)) =
        candidate) :=
  bussDyadicSymbolTail_run M det w row col time candidate rem overflow action hk heads cells hinput hr htarget

private theorem machineTail_evidence {k q : ℕ} (M : HolzerMachine Bool k q) (det : Bool) (C p : ℕ)
    (w address quotient : List Bool) (candidate : Option Bool) (time mirror : ℕ)
    (rem : Fin 3) (overflow : Bool) (hk : 0 < k)
    (hwidth : quotient.length ≤ (p + 1) * bussRulerExponent w.length + (C + p))
    (state : Fin (Fintype.card (MachineFlags × Fin (machineDecoder k q C p).control)))
    (heads : Fin ((11 + 2 * k) + 2) → ℕ)
    (cells : Fin ((11 + 2 * k) + 2) → ℕ → Option (Bool ⊕ Fin 1))
    (hready : machineDecodeReady k q C p w address quotient candidate mirror rem overflow state heads cells) :
    let G : BussRoutine 1 (11 + 2 * k) (Fintype.card (Bool ⊕ Fin (bussDyadicEdgeProgram M det).control)) :=
      bussSymbolTail (bussDyadicEdgeProgram M det).routine
    let a := bussMountedAddressDecodeSteps (machinePasses k q C p) (bussRulerExponent w.length) quotient
    SuffixTailEvidence G w (time + a + 1) (2 * bussEdgeTimeConstant k q * (Nat.log 2 (w.length + 2) + 1))
      (machineSymbolHandoff M det C p candidate state) heads cells
      ((if overflow then none else (dyadicReductionWord M det w)[3 * bussBinaryValue quotient + rem.val]?) =
        candidate) := by
  let G : BussRoutine 1 (11 + 2 * k) (Fintype.card (Bool ⊕ Fin (bussDyadicEdgeProgram M det).control)) :=
      bussSymbolTail (bussDyadicEdgeProgram M det).routine
  let send := machineSymbolHandoff M det C p
  let ops := machinePasses k q C p
  let H := layerGapMacroLength k q
  let e := bussRulerExponent w.length
  let a := bussMountedAddressDecodeSteps ops e quotient
  obtain ⟨hd, hw⟩ := hready
  let out := bussAddressWordsTake e ops ⟨quotient, fun _ => []⟩
  let row := out.fields 1
  let col := out.fields 0
  let low := out.fields 2
  let high := out.fields 3
  let h := min (H + 1) (bussLowValue high)
  let l := min 2 (bussLowValue low)
  let r := bussLowValue (low ++ high) % H
  let action := bussSymbolAction k q h l r (bussFieldMetadata col) (bussFieldMetadata row)
  obtain ⟨hcLen, hrLen, _, _⟩ :=
    bussDyadicAddressPasses_lengths k q e (p + 1) (C + p) hk (Nat.succ_pos p) quotient
  have hcLen' : col.length = k * e + (bussDyadicWidthConstant k q + 1) :=
    hcLen.trans (Nat.add_assoc _ _ _)
  have hslot0 : lowerDecoderTapes k (bussAddressFieldPosition 1) = (bussCanonicalEdgePlacement k).slot 0 := by
    apply Fin.ext
    change 6 = 6 % (11 + 2 * k + 2)
    rw [Nat.mod_eq_of_lt (by omega)]
  have hslot1 : lowerDecoderTapes k (bussAddressFieldPosition 0) = (bussCanonicalEdgePlacement k).slot 1 := by
    apply Fin.ext
    change 5 = 5 % (11 + 2 * k + 2)
    rw [Nat.mod_eq_of_lt (by omega)]
  have hrSlot := hd.fields 1
  have hcSlot := hd.fields 0
  rw [hslot0] at hrSlot
  rw [hslot1] at hcSlot
  have hinput (phase : LayerGapConfigPhase k q) (shift : Bool) :
      BussEdgeInput w row col (bussDyadicEdgeInput row col candidate rem phase shift heads cells) :=
    ⟨hd.rulerHead, hd.rulerCells, hrLen, hcLen', ⟨hrSlot.1, hcSlot.1⟩,
      ⟨hrSlot.2, hcSlot.2⟩, hw⟩
  have hrb : bussLowValue row < dyadicConfigWidth k q w.length :=
    bussDyadicDispatch_rowBound k q C p w quotient hk
  have htarget (phase : LayerGapConfigPhase k q) (shift : Bool) (he : action = .edge phase shift) :
      let v := if shift then bussLowValue col - 1 else bussLowValue col
      v < dyadicConfigWidth k q w.length ∧ bussLowValue col = v + shift.toNat ∧
        (bussDyadicEdgeData k q (bussFieldMetadata row) (bussFieldMetadata col) candidate rem phase shift).2.relay 1 =
          decide (v = 0) := by
    dsimp only
    rw [bussDyadicWidth_eq]
    exact bussSymbolAction_edge_target h l r (k * e + bussDyadicWidthConstant k q) col row hcLen phase shift he
  let start : Fin G.toMachine.control := bussSymbolTailStart (bussDyadicEdgeProgram M det).routine
    (bussDyadicEdgeStart M det (bussFieldMetadata row) (bussFieldMetadata col)) candidate rem overflow action
  have hstate : send candidate state = start :=
    symbolHandoffFor_observed (bussDyadicEdgeProgram M det).routine
      (bussAddressDecodeResult ops H (machine_macro_pos k q)) (bussDyadicEdgeStart M det)
      candidate state rem overflow h l r (bussFieldMetadata col) (bussFieldMetadata row)
      hd.flags hd.observed
  have hlookup : bussSymbolActionBit action rem (bussDyadicEdgeFn M det w row col hrb) =
      (dyadicReductionWord M det w)[3 * bussBinaryValue quotient + rem.val]? :=
    bussDyadicDispatch_lookup M det w quotient C p rem hk hwidth
  let wanted := (if overflow then none else (dyadicReductionWord M det w)[3 * bussBinaryValue quotient + rem.val]?) =
    candidate
  let initialWanted := (if overflow then none else bussSymbolActionBit action rem (bussDyadicEdgeFn M det w row col hrb)) =
    candidate
  have hwanted : initialWanted ↔ wanted := by unfold initialWanted wanted; rw [hlookup]
  have htail : SuffixTailEvidence G w (time + a + 1)
      (2 * bussEdgeTimeConstant k q * (Nat.log 2 (w.length + 2) + 1))
      start heads cells initialWanted :=
    symbolTail_evidence M det w row col (time + a + 1) candidate rem overflow action hk
      heads cells hinput hrb htarget
  exact suffixTailEvidence_change G w (time + a + 1)
    (2 * bussEdgeTimeConstant k q * (Nat.log 2 (w.length + 2) + 1))
    (send candidate state) start heads cells initialWanted wanted hstate hwanted htail

private theorem machineTail_family {k q : ℕ} (M : HolzerMachine Bool k q) (det : Bool) (C p : ℕ)
    (w address quotient : List Bool) (candidate : Option Bool) (time mirror : ℕ)
    (rem : Fin 3) (overflow : Bool) (hk : 0 < k)
    (hwidth : quotient.length ≤ (p + 1) * bussRulerExponent w.length + (C + p)) :
    let G := bussSymbolTail (bussDyadicEdgeProgram M det).routine
    let a := bussMountedAddressDecodeSteps (machinePasses k q C p) (bussRulerExponent w.length) quotient
    SuffixTailFamilyEvidence G w (time + a + 1)
      (2 * bussEdgeTimeConstant k q * (Nat.log 2 (w.length + 2) + 1))
      (machineSymbolHandoff M det C p candidate)
      (machineDecodeReady k q C p w address quotient candidate mirror rem overflow)
      ((if overflow then none else (dyadicReductionWord M det w)[3 * bussBinaryValue quotient + rem.val]?) =
        candidate) :=
  machineTail_evidence M det C p w address quotient candidate time mirror rem overflow hk hwidth

private theorem suffixExecutionAt_holds {k q : ℕ} (M : HolzerMachine Bool k q) (det : Bool) (C p D : ℕ)
    (w address quotient : List Bool) (candidate : Option Bool) (time mirror : ℕ)
    (rem : Fin 3) (overflow : Bool) (hk : 0 < k)
    (hwidth : quotient.length ≤ (p + 1) * bussRulerExponent w.length + (C + p))
    (hD : bussMountedAddressDecodeSteps (machinePasses k q C p) (bussRulerExponent w.length) quotient ≤
      D * (Nat.log 2 (w.length + 2) + 1)) :
    suffixExecutionFor M det C p (D + 1 + 2 * bussEdgeTimeConstant k q)
      w address quotient candidate time mirror rem overflow := by
  let F := machineCarryDecoder k q C p
  let G := bussSymbolTail (bussDyadicEdgeProgram M det).routine
  let send := machineSymbolHandoff M det C p
  let ops := machinePasses k q C p
  let e := bussRulerExponent w.length
  let a := bussMountedAddressDecodeSteps ops e quotient
  let init : HolzerLogtimeConfig F.toMachine := bussCappedSymbolEntry p (C + p)
    (T := 11 + 2 * k) (d := Fintype.card (MachineFlags × Fin (machineDecoder k q C p).control))
    (by omega) F (machineDecoderStart k q C p) candidate address quotient e mirror rem overflow
  let L := Nat.log 2 (w.length + 2) + 1
  have h₁ : 1 ≤ L := by dsimp [L]; omega
  have htime : a ≤ D * L := hD
  let wanted := (if overflow then none else (dyadicReductionWord M det w)[3 * bussBinaryValue quotient + rem.val]?) =
    candidate
  let ready := machineDecodeReady k q C p w address quotient candidate mirror rem overflow
  have hdecode : SuffixDecodeEvidenceRaw F w time a init ready :=
    machineDecode_evidence k q C p w address quotient candidate time mirror rem overflow
  have htail : SuffixTailFamilyEvidence G w (time + a + 1) (2 * bussEdgeTimeConstant k q * L)
      (send candidate) ready wanted :=
    machineTail_family M det C p w address quotient candidate time mirror rem overflow hk hwidth
  exact suffixComposeFromEvidence F G send candidate w time a D (2 * bussEdgeTimeConstant k q) L
    init wanted ready h₁ htime hdecode htail

private theorem suffixExecutionFor_holds {k q : ℕ} (M : HolzerMachine Bool k q) (det : Bool) (C p : ℕ)
    (hk : 0 < k) :
    ∃ K, ∀ (w address quotient : List Bool) (candidate : Option Bool)
        (time mirror : ℕ) (rem : Fin 3) (overflow : Bool),
      let e := bussRulerExponent w.length
      quotient.length ≤ (p + 1) * e + (C + p) →
      suffixExecutionFor M det C p K w address quotient candidate time mirror rem overflow := by
  obtain ⟨D, hD⟩ := bussAddressDecode_log (machinePasses k q C p)
  refine ⟨D + 1 + 2 * bussEdgeTimeConstant k q, ?_⟩
  intro w address quotient candidate time mirror rem overflow e hwidth
  exact suffixExecutionAt_holds M det C p D w address quotient candidate time mirror rem overflow hk hwidth
    (hD w.length quotient)

/-- Decode the capped quotient and finish the selected symbol test. -/
theorem bussDyadicSuffix_run {k q : ℕ} (M : HolzerMachine Bool k q) (det : Bool) (C p : ℕ)
    (hk : 0 < k) :
    let G : BussRoutine 1 (11 + 2 * k) (bussDyadicSuffix M det C p).control :=
      BussRoutine.ofMachine (bussDyadicSuffix M det C p)
    ∃ K, ∀ (w address quotient : List Bool) (candidate : Option Bool)
        (time mirror : ℕ) (rem : Fin 3) (overflow : Bool),
      let e := bussRulerExponent w.length
      quotient.length ≤ (p + 1) * e + (C + p) →
      ∃ steps, ∃ z : HolzerLogtimeConfig G.toMachine, steps ≤ K * (Nat.log 2 (w.length + 2) + 1) ∧
        bussContinue G.toMachine w time
          (some (bussCappedSymbolEntry p (C + p) (T := 11 + 2 * k)
            (d := (bussDyadicSuffix M det C p).control) (by omega) G (bussDyadicSuffixStart M det C p)
            candidate address quotient e mirror rem overflow)) steps = some z ∧
        holzerLogtimeAction G.toMachine w (time + steps) z = none ∧
        (G.toMachine.accept z.state = true ↔
          (if overflow then none else (dyadicReductionWord M det w)[3 * bussBinaryValue quotient + rem.val]?) =
            candidate) := by
  obtain ⟨K, hK⟩ := suffixExecutionFor_holds M det C p hk
  refine ⟨K, ?_⟩
  intro w address quotient candidate time mirror rem overflow e hwidth
  exact (suffixExecutionFor_iff M det C p K w address quotient candidate time mirror rem overflow).mp
    (hK w address quotient candidate time mirror rem overflow hwidth)


end

end Agafonov.Closing.Holzer2
