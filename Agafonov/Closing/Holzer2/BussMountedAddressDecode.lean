module
public import Agafonov.Closing.Holzer2.BussAddressDecode
public import Agafonov.Closing.Holzer2.BussControlCarry
@[expose] public section

/-!
# Mounted decoding with retained capped-address flags

Holzer (2002), Lemma 7, and Buss (1987), Sections 2–3. Decode the
four fields on selected tapes while preserving the cap's finite flags.
-/

namespace Agafonov.Closing.Holzer2

open Agafonov.Holzer

noncomputable section

variable {T : ℕ}

abbrev DecodeFlags := Fin 3 × Bool

abbrev decodeRoutine (ops : List (Fin 4 × List ℕ)) (H : ℕ) (hH : 0 < H) :
    BussRoutine 1 7 (bussAddressDecode ops H hH).control :=
  BussRoutine.ofMachine (bussAddressDecode ops H hH)

abbrev mountedDecodeRoutine (ops : List (Fin 4 × List ℕ)) (H : ℕ) (hH : 0 < H)
    (E : Fin 9 ↪ Fin (T + 2)) : BussRoutine 1 T (bussAddressDecode ops H hH).control :=
  (decodeRoutine ops H hH).embedTapes E

def initialDecodeFlags (_ : Option Bool) : DecodeFlags := (0, false)

/-- Widen the decoder and retain the cap result during the widening. -/
abbrev bussMountedAddressDecode (ops : List (Fin 4 × List ℕ)) (H : ℕ) (hH : 0 < H)
    (E : Fin 9 ↪ Fin (T + 2)) :
    BussRoutine 1 T (Fintype.card (DecodeFlags × Fin (bussAddressDecode ops H hH).control)) :=
  (mountedDecodeRoutine ops H hH E).carry initialDecodeFlags

def decodeStart (ops : List (Fin 4 × List ℕ)) (H : ℕ) (hH : 0 < H)
    (candidate : Option Bool) : Fin (bussAddressDecode ops H hH).control :=
  (bussAddressDecodeEntry ops H hH candidate [] [] 0 0 0).state

/-- Produce the decoder control that a capped sweep dispatches to. -/
def bussMountedAddressDecodeStart (ops : List (Fin 4 × List ℕ)) (H : ℕ) (hH : 0 < H)
    (E : Fin 9 ↪ Fin (T + 2)) (candidate : Option Bool) (rem : Fin 3) (overflow : Bool) :
    Fin (bussMountedAddressDecode ops H hH E).toMachine.control :=
  bussCarryState DecodeFlags (bussAddressDecode ops H hH).control (rem, overflow)
    (decodeStart ops H hH candidate)

/-- Enter with the exact head positions and tapes supplied by the caller. -/
def bussMountedAddressDecodeEntry (ops : List (Fin 4 × List ℕ)) (H : ℕ) (hH : 0 < H)
    (E : Fin 9 ↪ Fin (T + 2)) (candidate : Option Bool) (rem : Fin 3) (overflow : Bool)
    (heads : Fin (T + 2) → ℕ) (cells : Fin (T + 2) → ℕ → Option (Bool ⊕ Fin 1)) :
    HolzerLogtimeConfig (bussMountedAddressDecode ops H hH E).toMachine :=
  ⟨bussMountedAddressDecodeStart ops H hH E candidate rem overflow, heads, cells⟩

/-- The exact cost of extraction, rewind, and the four field scans. -/
def bussMountedAddressDecodeSteps (ops : List (Fin 4 × List ℕ)) (e : ℕ) (quotient : List Bool) :
    ℕ :=
  let out := bussAddressWordsTake e ops ⟨quotient, fun _ => []⟩
  (bussAddressPreparationSteps e ops + 1 + bussRulerMovesSteps e (bussAddressRewind ops)) + 1 +
    bussAddressScansSteps (out.fields 0) (out.fields 1) (out.fields 2) (out.fields 3)

/-- The retained observations and tape properties of a widened decoder. -/
structure BussMountedAddressDecodeExitFor {d : ℕ} (observe : Fin d → Option
    ((ℕ × ℕ × ℕ) × (BussFieldMetadata × BussFieldMetadata)))
    (expected : (ℕ × ℕ × ℕ) × (BussFieldMetadata × BussFieldMetadata))
    (E : Fin 9 ↪ Fin (T + 2)) (e : ℕ) (out : BussAddressWords) (rem : Fin 3) (overflow : Bool)
    (heads : Fin (T + 2) → ℕ) (cells : Fin (T + 2) → ℕ → Option (Bool ⊕ Fin 1))
    (state : Fin (Fintype.card (DecodeFlags × Fin d)))
    (finalHeads : Fin (T + 2) → ℕ) (finalCells : Fin (T + 2) → ℕ → Option (Bool ⊕ Fin 1)) : Prop where
  /-- The two retained cap flags. -/
  flags : (bussCarryRead DecodeFlags d state).1 = (rem, overflow)
  /-- The local decoder's exact finite observation. -/
  observed : observe (bussCarryRead DecodeFlags d state).2 = some expected
  /-- The ruler head is restored. -/
  rulerHead : finalHeads 0 = e + 1
  /-- The ruler contents are preserved. -/
  rulerCells : finalCells 0 = bussRulerIndexTape e
  /-- The selected fields contain their decoded digits. -/
  fields :
    ∀ i : Fin 4, finalHeads (E (bussAddressFieldPosition i)) = (out.fields i).length ∧
      finalCells (E (bussAddressFieldPosition i)) = fun p => (out.fields i)[p]?.map Sum.inl
  /-- Every tape outside the embedding retains its original placement. -/
  outside : ∀ j, (¬ ∃ i, E i = j) → finalHeads j = heads j ∧ finalCells j = cells j

/-- Exact observations and tape data at the stopped widened decoder. -/
abbrev BussMountedAddressDecodeExit (ops : List (Fin 4 × List ℕ)) (H : ℕ) (hH : 0 < H)
    (E : Fin 9 ↪ Fin (T + 2)) (e : ℕ) (quotient : List Bool) (rem : Fin 3) (overflow : Bool)
    (heads : Fin (T + 2) → ℕ) (cells : Fin (T + 2) → ℕ → Option (Bool ⊕ Fin 1))
    (z : HolzerLogtimeConfig (bussMountedAddressDecode ops H hH E).toMachine) : Prop :=
  let out := bussAddressWordsTake e ops ⟨quotient, fun _ => []⟩
  BussMountedAddressDecodeExitFor (bussAddressDecodeResult ops H hH)
    ((min 2 (bussLowValue (out.fields 2)), min (H + 1) (bussLowValue (out.fields 3)),
      bussLowValue (out.fields 2 ++ out.fields 3) % H),
      (bussFieldMetadata (out.fields 0), bussFieldMetadata (out.fields 1)))
    E e out rem overflow heads cells z.state z.head z.cells

private def MountedLocalEvidence {d : ℕ} (F : BussRoutine 1 7 d)
    (w : List Bool) (time steps e : ℕ) (out : BussAddressWords)
    (localEntry : HolzerLogtimeConfig F.toMachine)
    (observe : Fin d → Option ((ℕ × ℕ × ℕ) × (BussFieldMetadata × BussFieldMetadata)))
    (expected : (ℕ × ℕ × ℕ) × (BussFieldMetadata × BussFieldMetadata)) : Prop :=
  ∃ v : HolzerLogtimeConfig F.toMachine,
    bussContinue F.toMachine w time (some localEntry) steps = some v ∧
    holzerLogtimeAction F.toMachine w (time + steps) v = none ∧
    observe v.state = some expected ∧
    v.head 0 = e + 1 ∧ v.cells 0 = bussRulerIndexTape e ∧
    ∀ i : Fin 4, v.head (bussAddressFieldPosition i) = (out.fields i).length ∧
      v.cells (bussAddressFieldPosition i) = fun p => (out.fields i)[p]?.map Sum.inl

private theorem mountedDecode_run_generic {d : ℕ} (F : BussRoutine 1 7 d)
    (E : Fin 9 ↪ Fin (T + 2)) (hzero : E 0 = 0) (w : List Bool)
    (time steps e : ℕ) (out : BussAddressWords) (rem : Fin 3) (overflow : Bool)
    (heads : Fin (T + 2) → ℕ) (cells : Fin (T + 2) → ℕ → Option (Bool ⊕ Fin 1))
    (localEntry : HolzerLogtimeConfig F.toMachine)
    (observe : Fin d → Option ((ℕ × ℕ × ℕ) × (BussFieldMetadata × BussFieldMetadata)))
    (expected : (ℕ × ℕ × ℕ) × (BussFieldMetadata × BussFieldMetadata))
    (hheads : ∀ i, heads (E i) = localEntry.head i)
    (hcells : ∀ i, cells (E i) = localEntry.cells i)
    (hevidence : MountedLocalEvidence F w time steps e out localEntry observe expected) :
    let G := F.embedTapes E
    let M := (G.carry initialDecodeFlags).toMachine
    let entry : HolzerLogtimeConfig G.toMachine := ⟨localEntry.state, heads, cells⟩
    ∃ z, bussContinue M w time (some (bussCarryConfig G initialDecodeFlags (rem, overflow) entry)) steps =
        some z ∧ holzerLogtimeAction M w (time + steps) z = none ∧
      BussMountedAddressDecodeExitFor observe expected E e out rem overflow heads cells z.state z.head z.cells := by
  let G := F.embedTapes E
  let label : DecodeFlags := (rem, overflow)
  let entry : HolzerLogtimeConfig G.toMachine := ⟨localEntry.state, heads, cells⟩
  have hproject : bussTapeProject F E entry = localEntry := by
    refine bussConfig_eq ?_ (funext hheads) (funext hcells)
    rfl
  obtain ⟨v, hrun, hstop, hresult, hh, hc, hfields⟩ :=
    hevidence
  let lift := fun z => bussTapeEmbedConfig F E z heads cells
  let u := lift v
  let z := bussCarryConfig G initialDecodeFlags label u
  have hprojectRun : bussContinue F.toMachine w time (some (bussTapeProject F E entry)) steps =
      some v :=
    (congrArg (fun a => bussContinue F.toMachine w time (some a) steps) hproject).trans hrun
  have hmount : bussContinue G.toMachine w time (some entry) steps = some u :=
    (bussTapeEmbed_continue_project F E hzero w time steps entry).trans
      (congrArg (Option.map lift) hprojectRun)
  have hcarry : bussContinue (G.carry initialDecodeFlags).toMachine w time
      (some (bussCarryConfig G initialDecodeFlags label entry)) steps = some z :=
    (bussCarry_continue G initialDecodeFlags label w time steps (some entry)).trans
      (congrArg (Option.map (bussCarryConfig G initialDecodeFlags label)) hmount)
  have hblocked : holzerLogtimeAction G.toMachine w (time + steps) u = none :=
    (bussTapeEmbed_blocked F E hzero w (time + steps) v heads cells).2 hstop
  have himage (i : Fin 9) : z.head (E i) = v.head i ∧ z.cells (E i) = v.cells i :=
    bussTapeEmbedConfig_image F E v heads cells i
  have hdecoded : bussCarryRead DecodeFlags d z.state =
      (label, v.state) := bussCarryRead_state label v.state
  have hzeroHead := (himage 0).1.trans hh
  have hzeroCells := (himage 0).2.trans hc
  rw [hzero] at hzeroHead hzeroCells
  refine ⟨z, hcarry, (bussCarry_blocked G initialDecodeFlags label w (time + steps) u).2 hblocked,
    ?_⟩
  refine ⟨congrArg Prod.fst hdecoded, ?_, hzeroHead, hzeroCells, ?_, ?_⟩
  · exact (congrArg (fun s : DecodeFlags × Fin d =>
      observe s.2) hdecoded).trans hresult
  · intro i
    exact ⟨(himage (bussAddressFieldPosition i)).1.trans (hfields i).1,
      (himage (bussAddressFieldPosition i)).2.trans (hfields i).2⟩
  · intro i hi
    exact bussTapeEmbedConfig_outside F E v heads cells i hi

private theorem mountedDecode_localEvidence (ops : List (Fin 4 × List ℕ)) (H : ℕ) (hH : 0 < H)
    (w address quotient : List Bool) (time e mirror addrHead : ℕ) (candidate : Option Bool) :
    let out := bussAddressWordsTake e ops ⟨quotient, fun _ => []⟩
    MountedLocalEvidence (decodeRoutine ops H hH) w time (bussMountedAddressDecodeSteps ops e quotient) e out
      (bussAddressDecodeEntry ops H hH candidate address quotient e mirror addrHead)
      (bussAddressDecodeResult ops H hH)
      ((min 2 (bussLowValue (out.fields 2)), min (H + 1) (bussLowValue (out.fields 3)),
        bussLowValue (out.fields 2 ++ out.fields 3) % H),
        (bussFieldMetadata (out.fields 0), bussFieldMetadata (out.fields 1))) :=
  bussAddressDecode_run ops H hH w address quotient candidate time e mirror addrHead

/-- The mounted decoder takes exactly the local run's steps. The cap
flags and every tape outside the embedding are retained. -/
theorem bussMountedAddressDecode_run (ops : List (Fin 4 × List ℕ)) (H : ℕ) (hH : 0 < H)
    (E : Fin 9 ↪ Fin (T + 2)) (hzero : E 0 = 0) (w address quotient : List Bool)
    (time e mirror addrHead : ℕ) (candidate : Option Bool) (rem : Fin 3) (overflow : Bool)
    (heads : Fin (T + 2) → ℕ) (cells : Fin (T + 2) → ℕ → Option (Bool ⊕ Fin 1))
    (hheads : ∀ i, heads (E i) =
      (bussAddressDecodeEntry ops H hH candidate address quotient e mirror addrHead).head i)
    (hcells : ∀ i, cells (E i) =
      (bussAddressDecodeEntry ops H hH candidate address quotient e mirror addrHead).cells i) :
    let M := (bussMountedAddressDecode ops H hH E).toMachine
    let steps := bussMountedAddressDecodeSteps ops e quotient
    ∃ z,
      bussContinue M w time
        (some (bussMountedAddressDecodeEntry ops H hH E candidate rem overflow heads cells)) steps =
        some z ∧
      holzerLogtimeAction M w (time + steps) z = none ∧
      BussMountedAddressDecodeExit ops H hH E e quotient rem overflow heads cells z := by
  let out := bussAddressWordsTake e ops ⟨quotient, fun _ => []⟩
  exact mountedDecode_run_generic (decodeRoutine ops H hH) E hzero w time
    (bussMountedAddressDecodeSteps ops e quotient) e out rem overflow heads cells
    (bussAddressDecodeEntry ops H hH candidate address quotient e mirror addrHead)
    (bussAddressDecodeResult ops H hH)
    ((min 2 (bussLowValue (out.fields 2)), min (H + 1) (bussLowValue (out.fields 3)),
      bussLowValue (out.fields 2 ++ out.fields 3) % H),
      (bussFieldMetadata (out.fields 0), bussFieldMetadata (out.fields 1)))
    hheads hcells (mountedDecode_localEvidence ops H hH w address quotient time e mirror addrHead candidate)

private theorem mountedDecode_capFrame (F C : ℕ) (hT : 5 ≤ T + 2)
    (E : Fin 9 ↪ Fin (T + 2)) (hE : ∀ i, (E i).val = i.val)
    (candidate : Option Bool) (address quotient : List Bool) (e mirror : ℕ)
    (rem : Fin 3) (overflow : Bool) (i : Fin 9) :
    let cap := bussCappedPrefixExit F C hT candidate address quotient e mirror rem overflow
    let small := bussCappedPrefixExit F C (T := 7) (by decide) candidate address quotient e mirror rem overflow
    cap.head (E i) = small.head i ∧ cap.cells (E i) = small.cells i := by
  let cap := bussCappedPrefixExit F C hT candidate address quotient e mirror rem overflow
  let small := bussCappedPrefixExit F C (T := 7) (by decide) candidate address quotient e mirror rem overflow
  by_cases hi : i.val < 5
  · let j : Fin 5 := ⟨i.val, hi⟩
    have ha : E i = j.castLE hT := Fin.ext (hE i)
    have hb : i = j.castLE (by decide : 5 ≤ 9) := Fin.ext rfl
    rw [ha, hb]
    have hlarge := bussCappedPrefixExit_lower F C hT candidate address quotient e mirror rem overflow j
    have hsmall := bussCappedPrefixExit_lower F C (T := 7) (by decide)
      candidate address quotient e mirror rem overflow j
    exact ⟨hlarge.1.trans hsmall.1.symm, hlarge.2.trans hsmall.2.symm⟩
  · have hs : 5 ≤ i.val := Nat.le_of_not_gt hi
    have hl : 5 ≤ (E i).val := by rw [hE i]; exact hs
    have hlarge := bussCappedPrefixExit_upper F C hT candidate address quotient e mirror rem overflow (E i) hl
    have hsmall := bussCappedPrefixExit_upper F C (T := 7) (by decide)
      candidate address quotient e mirror rem overflow i hs
    exact ⟨hlarge.1.trans hsmall.1.symm, hlarge.2.trans hsmall.2.symm⟩

private theorem mountedDecode_capEntryTapes (F C : ℕ) (hT : 5 ≤ T + 2)
    (ops : List (Fin 4 × List ℕ)) (H : ℕ) (hH : 0 < H)
    (E : Fin 9 ↪ Fin (T + 2)) (hE : ∀ i, (E i).val = i.val)
    (candidate : Option Bool) (address quotient : List Bool) (e mirror : ℕ)
    (rem : Fin 3) (overflow : Bool) :
    let cap := bussCappedPrefixExit F C hT candidate address quotient e mirror rem overflow
    let localEntry := bussAddressDecodeEntry ops H hH candidate address quotient e mirror quotient.length
    (∀ i, cap.head (E i) = localEntry.head i) ∧ (∀ i, cap.cells (E i) = localEntry.cells i) := by
  have hlocal := bussAddressDecodeEntry_capped ops H hH F C candidate address quotient e mirror rem overflow
  exact ⟨fun i => (mountedDecode_capFrame F C hT E hE candidate address quotient e mirror rem overflow i).1.trans
    (congrFun hlocal.1 i), fun i =>
      (mountedDecode_capFrame F C hT E hE candidate address quotient e mirror rem overflow i).2.trans
        (congrFun hlocal.2 i)⟩

private theorem mountedDecode_outsideBlank {d : ℕ}
    (observe : Fin d → Option ((ℕ × ℕ × ℕ) × (BussFieldMetadata × BussFieldMetadata)))
    (expected : (ℕ × ℕ × ℕ) × (BussFieldMetadata × BussFieldMetadata))
    (E : Fin 9 ↪ Fin (T + 2)) (hE : ∀ i, (E i).val = i.val)
    (e : ℕ) (out : BussAddressWords) (rem : Fin 3) (overflow : Bool)
    (heads : Fin (T + 2) → ℕ) (cells : Fin (T + 2) → ℕ → Option (Bool ⊕ Fin 1))
    (state : Fin (Fintype.card (DecodeFlags × Fin d)))
    (finalHeads : Fin (T + 2) → ℕ) (finalCells : Fin (T + 2) → ℕ → Option (Bool ⊕ Fin 1))
    (hz : BussMountedAddressDecodeExitFor observe expected E e out rem overflow heads cells state finalHeads finalCells)
    (hblank : ∀ j : Fin (T + 2), 9 ≤ j.val → heads j = 0 ∧ cells j = fun _ => none) :
    ∀ j : Fin (T + 2), 9 ≤ j.val → finalHeads j = 0 ∧ finalCells j = fun _ => none := by
  intro j hj
  have hout : ¬ ∃ i, E i = j := by
    rintro ⟨i, rfl⟩
    rw [hE i] at hj
    exact (Nat.not_le_of_gt i.isLt) hj
  exact ⟨(hz.outside j hout).1.trans (hblank j hj).1, (hz.outside j hout).2.trans (hblank j hj).2⟩

private def MountedRunEvidence {d : ℕ} (G : BussRoutine 1 T d)
    (w : List Bool) (time steps : ℕ) (entry : HolzerLogtimeConfig G.toMachine)
    (exit : HolzerLogtimeConfig G.toMachine → Prop) : Prop :=
  ∃ z, bussContinue G.toMachine w time (some entry) steps = some z ∧
    holzerLogtimeAction G.toMachine w (time + steps) z = none ∧ exit z

private def MountedBlankEvidence {d : ℕ} (G : BussRoutine 1 T d)
    (exit : HolzerLogtimeConfig G.toMachine → Prop) : Prop :=
  ∀ z, exit z → ∀ j : Fin (T + 2), 9 ≤ j.val →
    z.head j = 0 ∧ z.cells j = fun _ => none

private def MountedCappedExecution {d : ℕ} (G : BussRoutine 1 T d)
    (w : List Bool) (time steps : ℕ) (entry : HolzerLogtimeConfig G.toMachine)
    (exit : HolzerLogtimeConfig G.toMachine → Prop) : Prop :=
  ∃ z, bussContinue G.toMachine w time (some entry) steps = some z ∧
    holzerLogtimeAction G.toMachine w (time + steps) z = none ∧ exit z ∧
    ∀ j : Fin (T + 2), 9 ≤ j.val → z.head j = 0 ∧ z.cells j = fun _ => none

private theorem mountedDecode_extendRun {d : ℕ} (G : BussRoutine 1 T d)
    (w : List Bool) (time steps : ℕ) (entry : HolzerLogtimeConfig G.toMachine)
    (exit : HolzerLogtimeConfig G.toMachine → Prop)
    (hrun : MountedRunEvidence G w time steps entry exit)
    (hblank : MountedBlankEvidence G exit) :
    MountedCappedExecution G w time steps entry exit := by
  obtain ⟨z, hr, hb, hz⟩ := hrun
  exact ⟨z, hr, hb, hz, hblank z hz⟩

private theorem mountedDecode_blankOfExit {d : ℕ}
    (G : BussRoutine 1 T (Fintype.card (DecodeFlags × Fin d)))
    (observe : Fin d → Option ((ℕ × ℕ × ℕ) × (BussFieldMetadata × BussFieldMetadata)))
    (expected : (ℕ × ℕ × ℕ) × (BussFieldMetadata × BussFieldMetadata))
    (E : Fin 9 ↪ Fin (T + 2)) (hE : ∀ i, (E i).val = i.val)
    (e : ℕ) (out : BussAddressWords) (rem : Fin 3) (overflow : Bool)
    (heads : Fin (T + 2) → ℕ) (cells : Fin (T + 2) → ℕ → Option (Bool ⊕ Fin 1))
    (hblank : ∀ j : Fin (T + 2), 9 ≤ j.val → heads j = 0 ∧ cells j = fun _ => none) :
    MountedBlankEvidence G (fun z =>
      BussMountedAddressDecodeExitFor observe expected E e out rem overflow heads cells z.state z.head z.cells) := by
  intro z hz
  exact mountedDecode_outsideBlank observe expected E hE e out rem overflow heads cells
    z.state z.head z.cells hz hblank

private def mountedCappedExecutionFor (F C : ℕ) (hT : 5 ≤ T + 2)
    (ops : List (Fin 4 × List ℕ)) (H : ℕ) (hH : 0 < H)
    (E : Fin 9 ↪ Fin (T + 2))
    (w address quotient : List Bool) (time e mirror : ℕ)
    (candidate : Option Bool) (rem : Fin 3) (overflow : Bool) : Prop :=
    let G := bussMountedAddressDecode ops H hH E
    let cap := bussCappedPrefixExit F C hT candidate address quotient e mirror rem overflow
    let entry := bussMountedAddressDecodeEntry ops H hH E candidate rem overflow cap.head cap.cells
    let steps := bussMountedAddressDecodeSteps ops e quotient
    let exit (z : HolzerLogtimeConfig G.toMachine) : Prop :=
      BussMountedAddressDecodeExit ops H hH E e quotient rem overflow cap.head cap.cells z
    MountedCappedExecution G w time steps entry exit

private theorem mountedCappedRunEvidenceFor (F C : ℕ) (hT : 5 ≤ T + 2)
    (ops : List (Fin 4 × List ℕ)) (H : ℕ) (hH : 0 < H)
    (E : Fin 9 ↪ Fin (T + 2)) (hE : ∀ i, (E i).val = i.val)
    (w address quotient : List Bool) (time e mirror : ℕ)
    (candidate : Option Bool) (rem : Fin 3) (overflow : Bool) :
    let G := bussMountedAddressDecode ops H hH E
    let cap := bussCappedPrefixExit F C hT candidate address quotient e mirror rem overflow
    let entry := bussMountedAddressDecodeEntry ops H hH E candidate rem overflow cap.head cap.cells
    let steps := bussMountedAddressDecodeSteps ops e quotient
    let exit (z : HolzerLogtimeConfig G.toMachine) : Prop :=
      BussMountedAddressDecodeExit ops H hH E e quotient rem overflow cap.head cap.cells z
    MountedRunEvidence G w time steps entry exit := by
  let cap := bussCappedPrefixExit F C hT candidate address quotient e mirror rem overflow
  obtain ⟨hheads, hcells⟩ :=
    mountedDecode_capEntryTapes F C hT ops H hH E hE candidate address quotient e mirror rem overflow
  exact bussMountedAddressDecode_run ops H hH E (Fin.ext (hE 0))
    w address quotient time e mirror quotient.length candidate rem overflow cap.head cap.cells hheads hcells

private theorem mountedCappedBlankEvidenceFor (F C : ℕ) (hT : 5 ≤ T + 2)
    (ops : List (Fin 4 × List ℕ)) (H : ℕ) (hH : 0 < H)
    (E : Fin 9 ↪ Fin (T + 2)) (hE : ∀ i, (E i).val = i.val)
    (address quotient : List Bool) (e mirror : ℕ)
    (candidate : Option Bool) (rem : Fin 3) (overflow : Bool) :
    let G := bussMountedAddressDecode ops H hH E
    let cap := bussCappedPrefixExit F C hT candidate address quotient e mirror rem overflow
    let exit (z : HolzerLogtimeConfig G.toMachine) : Prop :=
      BussMountedAddressDecodeExit ops H hH E e quotient rem overflow cap.head cap.cells z
    MountedBlankEvidence G exit := by
  let G := bussMountedAddressDecode ops H hH E
  let cap := bussCappedPrefixExit F C hT candidate address quotient e mirror rem overflow
  let out := bussAddressWordsTake e ops ⟨quotient, fun _ => []⟩
  let observe := bussAddressDecodeResult ops H hH
  let expected := ((min 2 (bussLowValue (out.fields 2)), min (H + 1) (bussLowValue (out.fields 3)),
    bussLowValue (out.fields 2 ++ out.fields 3) % H),
    (bussFieldMetadata (out.fields 0), bussFieldMetadata (out.fields 1)))
  have hcap : ∀ j : Fin (T + 2), 9 ≤ j.val → cap.head j = 0 ∧ cap.cells j = fun _ => none := by
    intro j hj
    exact bussCappedPrefixExit_upper F C hT candidate address quotient e mirror rem overflow j (by omega)
  exact mountedDecode_blankOfExit G observe expected E hE e out rem overflow cap.head cap.cells hcap

private theorem mountedCappedExecutionFor_holds (F C : ℕ) (hT : 5 ≤ T + 2)
    (ops : List (Fin 4 × List ℕ)) (H : ℕ) (hH : 0 < H)
    (E : Fin 9 ↪ Fin (T + 2)) (hE : ∀ i, (E i).val = i.val)
    (w address quotient : List Bool) (time e mirror : ℕ)
    (candidate : Option Bool) (rem : Fin 3) (overflow : Bool) :
    mountedCappedExecutionFor F C hT ops H hH E w address quotient time e mirror candidate rem overflow := by
  let G : BussRoutine 1 T (Fintype.card (DecodeFlags × Fin (bussAddressDecode ops H hH).control)) :=
    bussMountedAddressDecode ops H hH E
  let cap := bussCappedPrefixExit F C hT candidate address quotient e mirror rem overflow
  let entry : HolzerLogtimeConfig G.toMachine :=
    bussMountedAddressDecodeEntry ops H hH E candidate rem overflow cap.head cap.cells
  let steps := bussMountedAddressDecodeSteps ops e quotient
  let exit (z : HolzerLogtimeConfig G.toMachine) : Prop :=
    BussMountedAddressDecodeExit ops H hH E e quotient rem overflow cap.head cap.cells z
  have hrun : MountedRunEvidence G w time steps entry exit :=
    mountedCappedRunEvidenceFor F C hT ops H hH E hE w address quotient time e mirror candidate rem overflow
  have hblank : MountedBlankEvidence G exit :=
    mountedCappedBlankEvidenceFor F C hT ops H hH E hE address quotient e mirror candidate rem overflow
  exact mountedDecode_extendRun G w time steps entry exit hrun hblank

private theorem mountedCappedExecutionFor_iff (F C : ℕ) (hT : 5 ≤ T + 2)
    (ops : List (Fin 4 × List ℕ)) (H : ℕ) (hH : 0 < H)
    (E : Fin 9 ↪ Fin (T + 2))
    (w address quotient : List Bool) (time e mirror : ℕ)
    (candidate : Option Bool) (rem : Fin 3) (overflow : Bool) :
    mountedCappedExecutionFor F C hT ops H hH E w address quotient time e mirror candidate rem overflow ↔
    (let G : BussRoutine 1 T (Fintype.card (DecodeFlags × Fin (bussAddressDecode ops H hH).control)) :=
      bussMountedAddressDecode ops H hH E
    let cap := bussCappedPrefixExit F C hT candidate address quotient e mirror rem overflow
    let entry := bussCappedSymbolEntry F C (T := T)
      (d := Fintype.card (DecodeFlags × Fin (bussAddressDecode ops H hH).control))
      hT G (bussMountedAddressDecodeStart ops H hH E)
      candidate address quotient e mirror rem overflow
    let steps := bussMountedAddressDecodeSteps ops e quotient
    ∃ z, bussContinue G.toMachine w time (some entry) steps = some z ∧
      holzerLogtimeAction G.toMachine w (time + steps) z = none ∧
      BussMountedAddressDecodeExit ops H hH E e quotient rem overflow cap.head cap.cells z ∧
      ∀ j : Fin (T + 2), 9 ≤ j.val → z.head j = 0 ∧ z.cells j = fun _ => none) := Iff.rfl

/-- The decoder starts on the physical capped exit. When the embedding
is the lower inclusion, every tape numbered nine or higher stays blank
with its head at the origin. -/
theorem bussMountedAddressDecode_run_capped (F C : ℕ) (hT : 5 ≤ T + 2)
    (ops : List (Fin 4 × List ℕ)) (H : ℕ) (hH : 0 < H)
    (E : Fin 9 ↪ Fin (T + 2)) (hE : ∀ i, (E i).val = i.val)
    (w address quotient : List Bool) (time e mirror : ℕ)
    (candidate : Option Bool) (rem : Fin 3) (overflow : Bool) :
    let G : BussRoutine 1 T (Fintype.card (DecodeFlags × Fin (bussAddressDecode ops H hH).control)) :=
      bussMountedAddressDecode ops H hH E
    let cap := bussCappedPrefixExit F C hT candidate address quotient e mirror rem overflow
    let entry := bussCappedSymbolEntry F C (T := T)
      (d := Fintype.card (DecodeFlags × Fin (bussAddressDecode ops H hH).control))
      hT G (bussMountedAddressDecodeStart ops H hH E)
      candidate address quotient e mirror rem overflow
    let steps := bussMountedAddressDecodeSteps ops e quotient
    ∃ z, bussContinue G.toMachine w time (some entry) steps = some z ∧
      holzerLogtimeAction G.toMachine w (time + steps) z = none ∧
      BussMountedAddressDecodeExit ops H hH E e quotient rem overflow cap.head cap.cells z ∧
      ∀ j : Fin (T + 2), 9 ≤ j.val → z.head j = 0 ∧ z.cells j = fun _ => none :=
  (mountedCappedExecutionFor_iff F C hT ops H hH E w address quotient time e mirror candidate rem overflow).mp
    (mountedCappedExecutionFor_holds F C hT ops H hH E hE w address quotient time e mirror candidate rem overflow)


end

end Agafonov.Closing.Holzer2
