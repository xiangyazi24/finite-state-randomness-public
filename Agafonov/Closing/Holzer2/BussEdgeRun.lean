module
public import Agafonov.Closing.Holzer2.BussEdgeNumerical
public import Agafonov.Closing.Holzer2.BussEdgeTime
public import Agafonov.Closing.Holzer2.BussEdgeWorkspace
@[expose] public section

/-!
# Run the numbered dyadic edge evaluator

Holzer (2002), Lemma 7. Starting from the ruler and the two fields
of the decoded address, the numbered edge evaluator implements
the corresponding indicator of the layered configuration graph.
-/

namespace Agafonov.Closing.Holzer2

open Agafonov.Holzer

noncomputable section


/-- The address decoder supplies the ruler and both slot numbers.
The coordinate and oracle workspace starts at the blank origin. -/
structure BussEdgeInput {k q : ℕ} (w row col : List Bool)
    (before : BussStagePlacement (BussEdgeMemory k q) 1 (11 + 2 * k)) : Prop where
  /-- The ruler head is at the first blank. -/
  rulerHead : before.heads 0 = bussRulerExponent w.length + 1
  /-- The physical ruler on the oracle index tape. -/
  rulerCells : before.cells 0 = bussRulerIndexTape (bussRulerExponent w.length)
  /-- The complete row field width. -/
  rowLength : row.length = k * bussRulerExponent w.length + bussDyadicWidthConstant k q
  /-- The column includes an additional bit for the header. -/
  columnLength : col.length = k * bussRulerExponent w.length + (bussDyadicWidthConstant k q + 1)
  /-- The row and column are initially scanned to their first blanks. -/
  slotHeads : before.heads ((bussCanonicalEdgePlacement k).slot 0) = row.length ∧
    before.heads ((bussCanonicalEdgePlacement k).slot 1) = col.length
  /-- The two raw slot tapes contain the indicated fields. -/
  slotCells : before.cells ((bussCanonicalEdgePlacement k).slot 0) = (fun p => row[p]?.map Sum.inl) ∧
    before.cells ((bussCanonicalEdgePlacement k).slot 1) = fun p => col[p]?.map Sum.inl
  /-- Every tape outside the decoder's image is empty and at the origin. -/
  workspace : ∀ j, 9 ≤ j.val → before.heads j = 0 ∧ before.cells j = fun _ => none

private theorem payload_lower (k q n : ℕ) :
    k + 1 + dyadicPositionBits n * k ≤ k * bussRulerExponent n + bussDyadicWidthConstant k q := by
  rw [dyadicPositionBits, Nat.add_mul, Nat.mul_comm (bussRulerExponent n) k]
  unfold bussDyadicWidthConstant
  omega

/-- The physical machine accepts exactly the requested edge bit,
and halts within a logarithmic bound in the source length. -/
theorem bussCanonicalEdgeProgram_run {k q : ℕ} (M : HolzerMachine Bool k q) (det : Bool)
    (seed : BussEdgeMemory k q) (w row col : List Bool) (time : ℕ) (candidate : Option Bool)
    (hk : 0 < k) (before : BussStagePlacement (BussEdgeMemory k q) 1 (11 + 2 * k))
    (hinput : BussEdgeInput w row col before)
    (slots : Fin 2 → Fin (dyadicConfigWidth k q w.length))
    (hrow : bussLowValue row = (slots 0).val)
    (hcol : bussLowValue col = (slots 1).val + before.data.1.toNat)
    (hrelay : ∀ side, before.data.2.relay side = decide ((slots side).val = 0))
    (hcandidate : before.data.2.candidate = candidate) :
    let G := bussEdgeProgram (bussCanonicalEdgePlacement k) M det seed
    let edge := dyadicConfigEdge (dyadicConfigEmbedding k q w.length)
      M det (HolzerBPInput w) before.data.2.phase (slots 0) (slots 1)
    ∃ steps z, steps ≤ 2 * bussEdgeTimeConstant k q * (Nat.log 2 (w.length + 2) + 1) ∧
      bussContinue G.routine.toMachine w time
        (some (bussStageSequenceEntry G candidate before)) steps = some z ∧
      holzerLogtimeAction G.routine.toMachine w (time + steps) z = none ∧
      (G.routine.accept z.state = true ↔
        (layerGapCode (layerGapIndicator edge))[before.data.2.remainder.val]? = candidate) := by
  let T := bussCanonicalEdgePlacement k
  let e := bussRulerExponent w.length
  let a := bussEdgeNumberSteps k q e row col
  let words := bussEdgeNormalizedWord row col before.data.1 before.data.2.relay
  let b := bussEdgePayloadSteps k w.length (words 0) + bussEdgePayloadSteps k w.length (words 1)
  let coords := fun side => bussEdgePositionWord k w.length (words side)
  have hrLen : (words 0).length = row.length := by
    simp [words, bussEdgeNormalizedWord, bussFieldBorrow_length]
  have hcLen : (words 1).length = col.length := by
    simp [words, bussEdgeNormalizedWord, bussFieldBorrow_length]
  have hsize (side : Fin 2) : k + 1 + dyadicPositionBits w.length * k ≤ (words side).length := by
    have hp := payload_lower k q w.length
    fin_cases side
    · change k + 1 + dyadicPositionBits w.length * k ≤ (words 0).length
      rw [hrLen, hinput.rowLength]
      exact hp
    · change k + 1 + dyadicPositionBits w.length * k ≤ (words 1).length
      rw [hcLen, hinput.columnLength]
      exact hp.trans (Nat.add_le_add_left (Nat.le_succ _) _)
  have hwidth (side : Fin 2) (i : Fin k) : (coords side i).length = e + 2 :=
    bussEdgePositionWord_length (words side) (hsize side) i
  have hval (side : Fin 2) : bussLowValue (words side) = (slots side).val - 1 := by
    obtain ⟨hr, hc⟩ := bussEdgeNormalized_value row col (slots 0).val (slots 1).val before.data.1 hrow hcol
    fin_cases side
    · change bussLowValue (words 0) = (slots 0).val - 1
      have he : words 0 = (bussFieldBorrow row (!before.data.2.relay 0)).1 := ite_eq_left rfl
      rw [he, hrelay]
      exact hr
    · change bussLowValue (words 1) = (slots 1).val - 1
      have hn : (1 : Fin 2) ≠ 0 := by decide
      simpa only [words, bussEdgeNormalizedWord, ite_eq_right hn, hrelay] using hc
  have hslot0 : (0 : Fin ((11 + 2 * k) + 2)) ≠ T.slot 0 := (bussCanonicalEdgeSlot_nonzero k 0).symm
  have hslot1 : (0 : Fin ((11 + 2 * k) + 2)) ≠ T.slot 1 := (bussCanonicalEdgeSlot_nonzero k 1).symm
  have hpos0 (side : Fin 2) (i : Fin k) : (0 : Fin ((11 + 2 * k) + 2)) ≠ T.position side i :=
    (bussCanonicalEdgePosition_nonzero side i).symm
  obtain ⟨norm, hnorm, hnormData, hslots, hnormFrame⟩ :=
    bussCanonicalEdgeNormalize_run w row col time candidate hk before hinput.rulerHead hinput.rulerCells
      hinput.rowLength hinput.columnLength hinput.slotHeads hinput.slotCells
  have hnr := hnormFrame 0 hslot0 hslot1
  have hposition (side : Fin 2) (i : Fin k) :
      norm.heads (T.position side i) = 0 ∧ norm.cells (T.position side i) = fun _ => none := by
    obtain ⟨hh, hc⟩ := hnormFrame (T.position side i) (bussCanonicalEdgePosition_slot_ne side 0 i)
      (bussCanonicalEdgePosition_slot_ne side 1 i)
    obtain ⟨h₁, h₂⟩ := hinput.workspace (T.position side i) (bussCanonicalEdgePosition_high side i)
    exact ⟨hh.trans h₁, hc.trans h₂⟩
  obtain ⟨loaded, rpart, cpart, hload, hloadData, hR, hC, hloR, hstateR, hloC, hstateC,
    hposR, hposC, hheadFrame, hcellFrame⟩ := bussEdgePayloadPair_run w (words 0) (words 1)
      candidate (time + a) norm (hslots 0).1 (hslots 1).1 (hslots 0).2 (hslots 1).2 hposition
      (hnr.1.trans hinput.rulerHead) (hnr.2.trans hinput.rulerCells) (hsize 0) (hsize 1)
  have hld0 : loaded.heads 0 = e + 1 :=
    (hheadFrame 0 hslot0 hslot1 hpos0).trans (hnr.1.trans hinput.rulerHead)
  have hlc0 : loaded.cells 0 = bussRulerIndexTape e :=
    (hcellFrame 0 hpos0).trans (hnr.2.trans hinput.rulerCells)
  have hlpos (side : Fin 2) (i : Fin k) :
      loaded.heads (T.position side i) = e + 2 ∧
        loaded.cells (T.position side i) = fun p => (coords side i)[p]?.map Sum.inl := by
    fin_cases side
    · exact ⟨(hposR i).1.trans (hwidth 0 i), (hposR i).2⟩
    · exact ⟨(hposC i).1.trans (hwidth 1 i), (hposC i).2⟩
  have hlwork (j : Fin ((11 + 2 * k) + 2)) (hj : 9 ≤ j.val)
      (hne : ∀ side i, j ≠ T.position side i) :
      loaded.heads j = 0 ∧ loaded.cells j = fun _ => none := by
    have hn := (bussCanonicalEdgeHighTape_ne j hj).2
    obtain ⟨hh, hc⟩ := hnormFrame j (hn 0) (hn 1)
    obtain ⟨h₁, h₂⟩ := hinput.workspace j hj
    exact ⟨(hheadFrame j (hn 0) (hn 1) hne).trans (hh.trans h₁), (hcellFrame j hne).trans (hc.trans h₂)⟩
  obtain ⟨hhs, hhc, hhq⟩ := bussCanonicalEdgeWorkspace_high k
  have hs := hlwork T.savedRuler hhs (fun side i => (bussCanonicalEdgeWorkspace_position_ne side i).2.1)
  have hc := hlwork T.copyMirror hhc (fun side i => (bussCanonicalEdgeWorkspace_position_ne side i).2.2.1)
  have hq := hlwork T.queryMirror hhq (fun side i => (bussCanonicalEdgeWorkspace_position_ne side i).2.2.2)
  obtain ⟨ready, hsetup, hreadyData, hready, _, _⟩ :=
    bussCanonicalEdgeWorkspace_run w e (time + a + b) candidate coords loaded
      (fun side i => (hlpos side i).1) (fun side i => (hlpos side i).2) hld0 hlc0
      hs.1 hs.2 hc.1 hc.2 hq.1 hq.2
  let c := 4 * e + 14
  obtain ⟨d, after, hd, hpairs, hpairsData, _, _⟩ :=
    bussCanonicalEdgePairs_run (List.finRange k) w coords e (time + a + b + c) candidate ready hwidth hready
  have hrun : BussStagesRun w candidate (bussEdgeStages T q) time before (a + b + c + d) after := by
    have hab := hnorm.append hload
    have hsetup' : BussStagesRun w candidate (bussEdgeSetupStages T) (time + (a + b)) loaded c ready := by
      simpa only [Nat.add_assoc] using hsetup
    have habc := hab.append hsetup'
    have hpairs' : BussStagesRun w candidate ((List.finRange k).flatMap fun i =>
        bussEdgeObservePosition T 0 i ++ bussEdgeObservePosition T 1 i ++ [bussEdgeCompareStage T i])
        (time + (a + b + c)) ready d after := by
      simpa only [Nat.add_assoc] using hpairs
    have hall := habc.append hpairs'
    simpa only [bussEdgeStages, List.append_assoc] using hall
  have hdata : ready.data =
      bussEdgeSetPayload 1 (bussEdgeSetPayload 0 before.data rpart) cpart := by
    rw [hreadyData, hloadData, hnormData]
  have hbits (side : Fin 2) (i : Fin k) : bussLowValue (coords side i) =
      dyadicPayloadPosition k w.length ((slots side).val - 1) i := by
    change bussLowValue (bussEdgePositionWord k w.length (words side) i) = _
    rw [bussEdgePositionWord, bussSlotPosition_word, hval]
  have hrel (side : Fin 2) : ready.data.2.relay side = decide ((slots side).val = 0) := by
    rw [hdata]
    exact hrelay side
  have hlow (side : Fin 2) : (ready.data.2.payload side).1.val = ((slots side).val - 1) % 2 ^ (k + 1) := by
    rw [hreadyData]
    fin_cases side
    · change (loaded.data.2.payload 0).1.val = ((slots 0).val - 1) % 2 ^ (k + 1)
      rw [hR, hloR, hval 0]
    · change (loaded.data.2.payload 1).1.val = ((slots 1).val - 1) % 2 ^ (k + 1)
      rw [hC, hloC, hval 1]
  have hstate (side : Fin 2) : (ready.data.2.payload side).2.val =
      min q (dyadicPayloadState k w.length ((slots side).val - 1)) := by
    rw [hreadyData]
    fin_cases side
    · change (loaded.data.2.payload 0).2.val =
        min q (dyadicPayloadState k w.length ((slots 0).val - 1))
      rw [hR, hstateR, hval 0]
    · change (loaded.data.2.payload 1).2.val =
        min q (dyadicPayloadState k w.length ((slots 1).val - 1))
      rw [hC, hstateC, hval 1]
  have hphase : ready.data.2.phase = before.data.2.phase := by
    rewrite [hdata]
    rfl
  have hbit := bussEdgePairFold_edge M det w slots coords ready.data hbits
    (fun i => (hwidth 0 i).trans (hwidth 1 i).symm) hrel hlow hstate
  change bussEdgeDataBit M det ((List.finRange k).foldl (bussEdgePairUpdate w coords) ready.data).2 = _ at hbit
  rw [← hpairsData, hphase] at hbit
  obtain ⟨_, hcan, hrem, _, _, _, _, _, _⟩ := bussEdgePairFold_finRange w coords ready.data
  have hfCandidate : after.data.2.candidate = candidate := by rw [hpairsData, hcan, hdata]; exact hcandidate
  have hfRemainder : after.data.2.remainder = before.data.2.remainder := by
    rewrite [hpairsData, hrem, hdata]
    rfl
  obtain ⟨z, hz, hstop, _, haccept, _, _⟩ :=
    bussStageSequence_run seed (fun data => bussEdgeDataAccept M det data.2) w candidate hrun
  refine ⟨a + b + c + d, z, ?_, hz, hstop, ?_⟩
  · have ha := bussEdgeNumberSteps_le k q e row col hk hinput.rowLength hinput.columnLength
    have hr : (words 0).length ≤ k * e + bussDyadicWidthConstant k q + 1 := by
      rw [hrLen, hinput.rowLength]
      change k * e + bussDyadicWidthConstant k q ≤ k * e + bussDyadicWidthConstant k q + 1
      exact Nat.le_succ _
    have hc : (words 1).length ≤ k * e + bussDyadicWidthConstant k q + 1 := by
      rw [hcLen, hinput.columnLength, Nat.add_assoc]
    have hd' : d ≤ k * (19 * e + 78) := by simpa only [List.length_finRange] using hd
    exact bussEdgeTime_le k q w.length _ _ _ _ ha
      (bussEdgePayloadSteps_le k q w.length _ hr) (bussEdgePayloadSteps_le k q w.length _ hc) hd'
  · change (bussStageSequence seed (fun data => bussEdgeDataAccept M det data.2)
      (bussEdgeStages T q)).routine.accept z.state = true ↔ _
    rw [haccept, bussEdgeDataAccept, hbit, hfCandidate, hfRemainder, decide_eq_true_iff]


end

end Agafonov.Closing.Holzer2
