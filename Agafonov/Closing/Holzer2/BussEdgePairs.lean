module
public import Agafonov.Closing.Holzer2.BussEdgePair
@[expose] public section

/-!
# Scan the Buss coordinate pairs

Holzer (2002), Lemma 7, and Buss (1987), Sections 2–3.
All pairs share a saved ruler and a single query workspace.
Each completed pair leaves the workspace ready for the next one.
-/

namespace Agafonov.Closing.Holzer2

open Agafonov.Holzer

noncomputable section

private abbrev pairTapes (k : ℕ) := bussCanonicalEdgePlacement k

/-- The initial tape conditions used and restored by coordinate-pair scans. -/
structure BussEdgePairsReady {k q : ℕ} (e : ℕ) (bits : Fin 2 → Fin k → List Bool)
    (placement : BussStagePlacement (BussEdgeMemory k q) 1 (11 + 2 * k)) : Prop where
  /-- Coordinate heads start at the first blank after their field. -/
  positionHead : ∀ side i, placement.heads ((bussCanonicalEdgePlacement k).position side i) = e + 2
  /-- Coordinate tapes contain the supplied fields followed by blanks. -/
  positionCells : ∀ side i, placement.cells ((bussCanonicalEdgePlacement k).position side i) =
    fun p => (bits side i)[p]?.map Sum.inl
  /-- The saved ruler head sits at its terminating blank. -/
  rulerHead : placement.heads (bussCanonicalEdgePlacement k).savedRuler = e + 1
  /-- The saved ruler gives the field width. -/
  rulerCells : placement.cells (bussCanonicalEdgePlacement k).savedRuler = bussRulerIndexTape e
  /-- The oracle index head is at the origin. -/
  indexHead : placement.heads 0 = 0
  /-- The copy mirror head is at the origin. -/
  copyHead : placement.heads (bussCanonicalEdgePlacement k).copyMirror = 0
  /-- The query mirror head is at the origin. -/
  queryHead : placement.heads (bussCanonicalEdgePlacement k).queryMirror = 0
  /-- The copy mirror has its origin mark. -/
  copyCells : placement.cells (bussCanonicalEdgePlacement k).copyMirror = bussRulerMirrorTape
  /-- The query mirror has its origin mark. -/
  queryCells : placement.cells (bussCanonicalEdgePlacement k).queryMirror = bussRulerMirrorTape
  /-- The index is blank beyond the coordinate field. -/
  indexBlank : ∀ p ≥ e + 2, placement.cells 0 p = none

private theorem pairTapes_position_nonzero {k : ℕ} (side : Fin 2) (i : Fin k) :
    (pairTapes k).position side i ≠ 0 := by
  intro h
  have hv := congrArg Fin.val h
  change 9 + side.val * k + i.val = 0 at hv
  omega

private theorem pairTapes_work_nonzero (k : ℕ) :
    (pairTapes k).savedRuler ≠ 0 ∧ (pairTapes k).copyMirror ≠ 0 ∧ (pairTapes k).queryMirror ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> intro h <;> have hv := congrArg Fin.val h
  · change 9 + 2 * k = 0 at hv
    omega
  · change 10 + 2 * k = 0 at hv
    omega
  · change 11 + 2 * k = 0 at hv
    omega

/-- The finite observations returned by a single marked pair and comparison. -/
def bussEdgePairUpdate {k q : ℕ} (w : List Bool) (bits : Fin 2 → Fin k → List Bool)
    (data : BussEdgeMemory k q) (i : Fin k) : BussEdgeMemory k q :=
  let left := bits 0 i
  let right := bits 1 i
  let data₀ := bussEdgeSetProbe (bussEdgeSetOne data 0 i (decide (bussLowValue left = 1))) 0 i
    (Agafonov.Closing.Holzer.markedQuery w (bussLowValue left))
  let data₁ := bussEdgeSetProbe (bussEdgeSetOne data₀ 1 i (decide (bussLowValue right = 1))) 1 i
    (Agafonov.Closing.Holzer.markedQuery w (bussLowValue right))
  bussEdgeSetComparison data₁ i
    ((left.zip right).foldl bussComparisonStep bussComparisonStart)

/-- Scan any list of coordinate indices with the same ready workspace and
at most `19 * e + 78` steps per index, including all stage dispatches. -/
theorem bussCanonicalEdgePairs_run {k q : ℕ} (indices : List (Fin k)) (w : List Bool)
    (bits : Fin 2 → Fin k → List Bool) (e time : ℕ) (candidate : Option Bool)
    (before : BussStagePlacement (BussEdgeMemory k q) 1 (11 + 2 * k))
    (hwidth : ∀ side i, (bits side i).length = e + 2) (hready : BussEdgePairsReady e bits before) :
    let T := bussCanonicalEdgePlacement k
    ∃ steps after, steps ≤ indices.length * (19 * e + 78) ∧
      BussStagesRun w candidate (indices.flatMap fun i =>
        bussEdgeObservePosition T 0 i ++ bussEdgeObservePosition T 1 i ++ [bussEdgeCompareStage T i])
        time before steps after ∧
      after.data = indices.foldl (bussEdgePairUpdate w bits) before.data ∧
      BussEdgePairsReady e bits after ∧
      (∀ j, j ≠ 0 → after.cells j = before.cells j) := by
  obtain ⟨hR, hC, hQ⟩ := pairTapes_work_nonzero k
  induction indices generalizing time before with
  | nil =>
    exact ⟨0, before, Nat.zero_le _, BussStagesRun.nil _ _, rfl, hready, fun _ _ => rfl⟩
  | cons i indices ih =>
    obtain ⟨a, mid, ha, haRun, haData, haIndex, haCopy, haQuery, haRuler, haPosition, haBlank, haCells⟩ :=
      bussCanonicalEdgePair_run i w (bits 0 i) (bits 1 i) e time candidate before (hwidth 0 i) (hwidth 1 i)
        (hready.positionHead 0 i) (hready.positionHead 1 i) (hready.positionCells 0 i) (hready.positionCells 1 i)
        hready.rulerHead hready.rulerCells hready.indexHead hready.copyHead hready.queryHead
        hready.copyCells hready.queryCells hready.indexBlank
    have hmid : BussEdgePairsReady e bits mid :=
      ⟨fun side j => (haPosition side j).trans (hready.positionHead side j),
        fun side j => (haCells _ (pairTapes_position_nonzero side j)).trans (hready.positionCells side j),
        haRuler, (haCells _ hR).trans hready.rulerCells, haIndex, haCopy, haQuery,
        (haCells _ hC).trans hready.copyCells, (haCells _ hQ).trans hready.queryCells, haBlank⟩
    obtain ⟨b, after, hb, hbRun, hbData, hbReady, hbCells⟩ :=
      ih (time := time + a) (before := mid) hmid
    refine ⟨a + b, after, ?_, ?_, ?_, hbReady, fun j hj => (hbCells j hj).trans (haCells j hj)⟩
    · rw [List.length_cons, Nat.succ_mul]
      omega
    · change BussStagesRun w candidate
        ((bussEdgeObservePosition (pairTapes k) 0 i ++
          bussEdgeObservePosition (pairTapes k) 1 i ++
          [bussEdgeCompareStage (pairTapes k) i]) ++
          indices.flatMap (fun j => bussEdgeObservePosition (pairTapes k) 0 j ++
            bussEdgeObservePosition (pairTapes k) 1 j ++
            [bussEdgeCompareStage (pairTapes k) j]))
        time before (a + b) after
      exact haRun.append hbRun
    · change after.data = indices.foldl (bussEdgePairUpdate w bits) (bussEdgePairUpdate w bits before.data i)
      rewrite [hbData, haData]
      rfl

private theorem pairFold_read {α : Type} {k : ℕ} (put : α → Fin k → α) {β : Type}
    (get : α → β) (i : Fin k) (value : β)
    (hput : ∀ a j, get (put a j) = if j = i then value else get a)
    (indices : List (Fin k)) (a : α) :
    get (indices.foldl put a) = if i ∈ indices then value else get a := by
  induction indices generalizing a with
  | nil => simp
  | cons j indices ih =>
    rw [List.foldl_cons, ih, hput]
    by_cases hj : j = i
    · subst j
      simp
    · by_cases hi : i ∈ indices <;> simp [hj, Ne.symm hj, hi]

private theorem pairFold_unchanged {α β : Type} {k : ℕ} (put : α → Fin k → α)
    (get : α → β) (hput : ∀ a j, get (put a j) = get a) (indices : List (Fin k)) (a : α) :
    get (indices.foldl put a) = get a := by
  induction indices generalizing a with
  | nil => rfl
  | cons j indices ih =>
    rw [List.foldl_cons, ih, hput]

private theorem pairFold_frame_shift {k q : ℕ} (indices : List (Fin k)) (w : List Bool)
    (bits : Fin 2 → Fin k → List Bool) (before : BussEdgeMemory k q) :
    (indices.foldl (bussEdgePairUpdate w bits) before).1 = before.1 := by
  let get : BussEdgeMemory k q → (Bool) := fun a => a.1
  have hput : ∀ a j, get (bussEdgePairUpdate w bits a j) = get a := by
    intro a j
    rfl
  exact pairFold_unchanged (bussEdgePairUpdate w bits) get hput indices before

private theorem pairFold_frame_candidate {k q : ℕ} (indices : List (Fin k)) (w : List Bool)
    (bits : Fin 2 → Fin k → List Bool) (before : BussEdgeMemory k q) :
    (indices.foldl (bussEdgePairUpdate w bits) before).2.candidate = before.2.candidate := by
  let get : BussEdgeMemory k q → (Option Bool) := fun a => a.2.candidate
  have hput : ∀ a j, get (bussEdgePairUpdate w bits a j) = get a := by
    intro a j
    rfl
  exact pairFold_unchanged (bussEdgePairUpdate w bits) get hput indices before

private theorem pairFold_frame_remainder {k q : ℕ} (indices : List (Fin k)) (w : List Bool)
    (bits : Fin 2 → Fin k → List Bool) (before : BussEdgeMemory k q) :
    (indices.foldl (bussEdgePairUpdate w bits) before).2.remainder = before.2.remainder := by
  let get : BussEdgeMemory k q → (Fin 3) := fun a => a.2.remainder
  have hput : ∀ a j, get (bussEdgePairUpdate w bits a j) = get a := by
    intro a j
    rfl
  exact pairFold_unchanged (bussEdgePairUpdate w bits) get hput indices before

private theorem pairFold_frame_phase {k q : ℕ} (indices : List (Fin k)) (w : List Bool)
    (bits : Fin 2 → Fin k → List Bool) (before : BussEdgeMemory k q) :
    (indices.foldl (bussEdgePairUpdate w bits) before).2.phase = before.2.phase := by
  let get : BussEdgeMemory k q → (LayerGapConfigPhase k q) := fun a => a.2.phase
  have hput : ∀ a j, get (bussEdgePairUpdate w bits a j) = get a := by
    intro a j
    rfl
  exact pairFold_unchanged (bussEdgePairUpdate w bits) get hput indices before

private theorem pairFold_frame_relay {k q : ℕ} (indices : List (Fin k)) (w : List Bool)
    (bits : Fin 2 → Fin k → List Bool) (before : BussEdgeMemory k q) :
    (indices.foldl (bussEdgePairUpdate w bits) before).2.relay = before.2.relay := by
  let get : BussEdgeMemory k q → (Fin 2 → Bool) := fun a => a.2.relay
  have hput : ∀ a j, get (bussEdgePairUpdate w bits a j) = get a := by
    intro a j
    rfl
  exact pairFold_unchanged (bussEdgePairUpdate w bits) get hput indices before

private theorem pairFold_frame_payload {k q : ℕ} (indices : List (Fin k)) (w : List Bool)
    (bits : Fin 2 → Fin k → List Bool) (before : BussEdgeMemory k q) :
    (indices.foldl (bussEdgePairUpdate w bits) before).2.payload = before.2.payload := by
  let get : BussEdgeMemory k q → (Fin 2 → BussPayloadData k q) := fun a => a.2.payload
  have hput : ∀ a j, get (bussEdgePairUpdate w bits a j) = get a := by
    intro a j
    rfl
  exact pairFold_unchanged (bussEdgePairUpdate w bits) get hput indices before

private theorem pairFold_frame {k q : ℕ} (indices : List (Fin k)) (w : List Bool)
    (bits : Fin 2 → Fin k → List Bool) (before : BussEdgeMemory k q) :
    let after := indices.foldl (bussEdgePairUpdate w bits) before
    after.1 = before.1 ∧ after.2.candidate = before.2.candidate ∧
      after.2.remainder = before.2.remainder ∧ after.2.phase = before.2.phase ∧
      after.2.relay = before.2.relay ∧ after.2.payload = before.2.payload := by
  exact ⟨pairFold_frame_shift indices w bits before, pairFold_frame_candidate indices w bits before,
    pairFold_frame_remainder indices w bits before, pairFold_frame_phase indices w bits before,
    pairFold_frame_relay indices w bits before, pairFold_frame_payload indices w bits before⟩

/-- Two consecutive side updates together affect precisely the selected index. -/
private theorem pairUpdate_read {β : Type} {k : ℕ} (old : Fin 2 → Fin k → β)
    (value : Fin 2 → β) (j i : Fin k) (side : Fin 2) :
    let first := Function.update old 0 (Function.update (old 0) j (value 0))
    Function.update first 1 (Function.update (first 1) j (value 1)) side i =
      if j = i then value side else old side i := by
  let first := Function.update old 0 (Function.update (old 0) j (value 0))
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have hside : Function.update first 1 (Function.update (first 1) j (value 1)) side =
      Function.update (old side) j (value side) := by
    fin_cases side
    · change Function.update first 1 (Function.update (first 1) j (value 1)) 0 =
        Function.update (old 0) j (value 0)
      rewrite [Function.update_of_ne h01]
      exact Function.update_self _ _ _
    · change Function.update first 1 (Function.update (first 1) j (value 1)) 1 =
        Function.update (old 1) j (value 1)
      rewrite [Function.update_self]
      have hf : first 1 = old 1 := Function.update_of_ne (Ne.symm h01) _ _
      rw [hf]
  change Function.update first 1 (Function.update (first 1) j (value 1)) side i = _
  rw [hside]
  by_cases h : j = i
  · subst j
    rw [Function.update_self, ite_eq_left rfl]
  · rw [Function.update_of_ne (Ne.symm h), ite_eq_right h]

private theorem pairFold_one {k q : ℕ} (indices : List (Fin k)) (w : List Bool)
    (bits : Fin 2 → Fin k → List Bool) (before : BussEdgeMemory k q) (side : Fin 2) (i : Fin k) :
    ((indices.foldl (bussEdgePairUpdate w bits) before).2.atOne side i) =
      if i ∈ indices then decide (bussLowValue (bits side i) = 1) else before.2.atOne side i := by
  refine pairFold_read (bussEdgePairUpdate w bits) (fun a : BussEdgeMemory k q => a.2.atOne side i)
    i _ ?_ indices before
  intro a j
  have hread : (bussEdgePairUpdate w bits a j).2.atOne side i =
      if j = i then decide (bussLowValue (bits side j) = 1) else a.2.atOne side i :=
    pairUpdate_read a.2.atOne (fun s => decide (bussLowValue (bits s j) = 1)) j i side
  change (bussEdgePairUpdate w bits a j).2.atOne side i = _
  rewrite [hread]
  by_cases h : j = i
  · subst j
    rfl
  · simp only [ite_eq_right h]

private theorem pairFold_probe {k q : ℕ} (indices : List (Fin k)) (w : List Bool)
    (bits : Fin 2 → Fin k → List Bool) (before : BussEdgeMemory k q) (side : Fin 2) (i : Fin k) :
    ((indices.foldl (bussEdgePairUpdate w bits) before).2.probes side i) =
      if i ∈ indices then Agafonov.Closing.Holzer.markedQuery w (bussLowValue (bits side i))
      else before.2.probes side i := by
  refine pairFold_read (bussEdgePairUpdate w bits) (fun a : BussEdgeMemory k q => a.2.probes side i)
    i _ ?_ indices before
  intro a j
  have hread : (bussEdgePairUpdate w bits a j).2.probes side i =
      if j = i then Agafonov.Closing.Holzer.markedQuery w (bussLowValue (bits side j))
      else a.2.probes side i :=
    pairUpdate_read a.2.probes (fun s => Agafonov.Closing.Holzer.markedQuery w (bussLowValue (bits s j))) j i side
  change (bussEdgePairUpdate w bits a j).2.probes side i = _
  rewrite [hread]
  by_cases h : j = i
  · subst j
    rfl
  · simp only [ite_eq_right h]

private theorem pairFold_comparison {k q : ℕ} (indices : List (Fin k)) (w : List Bool)
    (bits : Fin 2 → Fin k → List Bool) (before : BussEdgeMemory k q) (i : Fin k) :
    ((indices.foldl (bussEdgePairUpdate w bits) before).2.comparisons i) =
      if i ∈ indices then ((bits 0 i).zip (bits 1 i)).foldl bussComparisonStep bussComparisonStart
      else before.2.comparisons i := by
  refine pairFold_read (bussEdgePairUpdate w bits) (fun a : BussEdgeMemory k q => a.2.comparisons i)
    i _ ?_ indices before
  intro a j
  change Function.update a.2.comparisons j
    (((bits 0 j).zip (bits 1 j)).foldl bussComparisonStep bussComparisonStart) i = _
  by_cases h : j = i
  · subst j
    rw [Function.update_self, ite_eq_left rfl]
  · rw [Function.update_of_ne (Ne.symm h), ite_eq_right h]

/-- The indexed fold records the three observations at every scanned index
and preserves both slot payloads and the surrounding control data. -/
theorem bussEdgePairFold_spec {k q : ℕ} (indices : List (Fin k)) (w : List Bool)
    (bits : Fin 2 → Fin k → List Bool) (before : BussEdgeMemory k q) :
    let after := indices.foldl (bussEdgePairUpdate w bits) before
    after.1 = before.1 ∧ after.2.candidate = before.2.candidate ∧
      after.2.remainder = before.2.remainder ∧ after.2.phase = before.2.phase ∧
      after.2.relay = before.2.relay ∧ after.2.payload = before.2.payload ∧
      (∀ side i, after.2.atOne side i = if i ∈ indices then
        decide (bussLowValue (bits side i) = 1) else before.2.atOne side i) ∧
      (∀ side i, after.2.probes side i = if i ∈ indices then
        Agafonov.Closing.Holzer.markedQuery w (bussLowValue (bits side i)) else before.2.probes side i) ∧
      (∀ i, after.2.comparisons i = if i ∈ indices then
        ((bits 0 i).zip (bits 1 i)).foldl bussComparisonStep bussComparisonStart else before.2.comparisons i) := by
  obtain ⟨h₁, hc, hr, hp, hl, hy⟩ := pairFold_frame indices w bits before
  exact ⟨h₁, hc, hr, hp, hl, hy, pairFold_one indices w bits before,
    pairFold_probe indices w bits before, pairFold_comparison indices w bits before⟩

/-- The complete index list returns the exact observations at every coordinate. -/
theorem bussEdgePairFold_finRange {k q : ℕ} (w : List Bool)
    (bits : Fin 2 → Fin k → List Bool) (before : BussEdgeMemory k q) :
    let after := (List.finRange k).foldl (bussEdgePairUpdate w bits) before
    after.1 = before.1 ∧ after.2.candidate = before.2.candidate ∧
      after.2.remainder = before.2.remainder ∧ after.2.phase = before.2.phase ∧
      after.2.relay = before.2.relay ∧ after.2.payload = before.2.payload ∧
      (∀ side i, after.2.atOne side i = decide (bussLowValue (bits side i) = 1)) ∧
      (∀ side i, after.2.probes side i = Agafonov.Closing.Holzer.markedQuery w (bussLowValue (bits side i))) ∧
      ∀ i, after.2.comparisons i =
        ((bits 0 i).zip (bits 1 i)).foldl bussComparisonStep bussComparisonStart := by
  simpa only [List.mem_finRange, ite_true] using bussEdgePairFold_spec (List.finRange k) w bits before


end

end Agafonov.Closing.Holzer2
