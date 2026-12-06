module
public import Agafonov.Closing.Holzer2.BussEdgePayloadPair
public import Agafonov.Closing.Holzer2.BussEdgePairs
@[expose] public section

/-!
# Prepare the canonical Buss coordinate workspace

Holzer (2002), Lemma 7, and Buss (1987), Sections 2–3.
The setup saves the length ruler, rewinds the oracle index and
initializes the two origin mirrors while retaining the coordinates.
-/

namespace Agafonov.Closing.Holzer2

open Agafonov.Holzer

private theorem canonicalWorkspace_slotBound (k : ℕ) (side : Fin 2) :
    ((bussCanonicalEdgePlacement k).slot side).val ≤ 6 := by
  fin_cases side
  · change 6 % (11 + 2 * k + 2) ≤ 6
    exact Nat.mod_le _ _
  · change 5 % (11 + 2 * k + 2) ≤ 6
    exact (Nat.mod_le _ _).trans (by omega : 5 ≤ 6)

private theorem canonicalWorkspace_positionBound {k : ℕ} (side : Fin 2) (i : Fin k) :
    ((bussCanonicalEdgePlacement k).position side i).val < 9 + 2 * k := by
  change 9 + side.val * k + i.val < 9 + 2 * k
  have hi := i.isLt
  fin_cases side <;> simp <;> omega

/-- Tapes from number nine onward are disjoint from the index and both slots. -/
theorem bussCanonicalEdgeHighTape_ne {k : ℕ} (j : Fin (11 + 2 * k + 2))
    (hj : 9 ≤ j.val) :
    let T := bussCanonicalEdgePlacement k
    j ≠ 0 ∧ ∀ side, j ≠ T.slot side := by
  refine ⟨?_, fun side h => ?_⟩
  · intro h
    have hv := congrArg Fin.val h
    change j.val = 0 at hv
    omega
  · have hv := congrArg Fin.val h
    have hb := canonicalWorkspace_slotBound k side
    omega

/-- The canonical coordinates occupy tapes from number nine onward. -/
theorem bussCanonicalEdgePosition_high {k : ℕ} (side : Fin 2) (i : Fin k) :
    9 ≤ ((bussCanonicalEdgePlacement k).position side i).val := by
  change 9 ≤ 9 + side.val * k + i.val
  omega

/-- The saved ruler and the mirrors occupy tapes from number nine onward. -/
theorem bussCanonicalEdgeWorkspace_high (k : ℕ) :
    let T := bussCanonicalEdgePlacement k
    9 ≤ T.savedRuler.val ∧ 9 ≤ T.copyMirror.val ∧ 9 ≤ T.queryMirror.val := by
  change 9 ≤ 9 + 2 * k ∧ 9 ≤ 10 + 2 * k ∧ 9 ≤ 11 + 2 * k
  omega

/-- The saved ruler, copy mirror, and query mirror each have a nonzero tape. -/
theorem bussCanonicalEdgeWorkspace_nonzero (k : ℕ) :
    let T := bussCanonicalEdgePlacement k
    T.savedRuler ≠ 0 ∧ T.copyMirror ≠ 0 ∧ T.queryMirror ≠ 0 := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩ <;> intro h <;> have hv := congrArg Fin.val h
  · change 9 + 2 * k = 0 at hv
    omega
  · change 10 + 2 * k = 0 at hv
    omega
  · change 11 + 2 * k = 0 at hv
    omega

/-- The three auxiliary tapes for marked queries are pairwise distinct. -/
theorem bussCanonicalEdgeWorkspace_distinct (k : ℕ) :
    let T := bussCanonicalEdgePlacement k
    T.copyMirror ≠ T.savedRuler ∧ T.queryMirror ≠ T.savedRuler ∧ T.queryMirror ≠ T.copyMirror := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩ <;> intro h <;> have hv := congrArg Fin.val h
  · change 10 + 2 * k = 9 + 2 * k at hv
    omega
  · change 11 + 2 * k = 9 + 2 * k at hv
    omega
  · change 11 + 2 * k = 10 + 2 * k at hv
    omega

/-- The index, ruler, and mirror tapes are disjoint from each raw slot tape. -/
theorem bussCanonicalEdgeWorkspace_slot_ne (k : ℕ) (side : Fin 2) :
    let T := bussCanonicalEdgePlacement k
    0 ≠ T.slot side ∧ T.savedRuler ≠ T.slot side ∧
      T.copyMirror ≠ T.slot side ∧ T.queryMirror ≠ T.slot side := by
  dsimp only
  have hb := canonicalWorkspace_slotBound k side
  refine ⟨(bussCanonicalEdgeSlot_nonzero k side).symm, ?_, ?_, ?_⟩ <;>
    intro h <;> have hv := congrArg Fin.val h
  · change 9 + 2 * k = ((bussCanonicalEdgePlacement k).slot side).val at hv
    omega
  · change 10 + 2 * k = ((bussCanonicalEdgePlacement k).slot side).val at hv
    omega
  · change 11 + 2 * k = ((bussCanonicalEdgePlacement k).slot side).val at hv
    omega

/-- The index, ruler, and mirror tapes are disjoint from each coordinate tape. -/
theorem bussCanonicalEdgeWorkspace_position_ne {k : ℕ} (side : Fin 2) (i : Fin k) :
    let T := bussCanonicalEdgePlacement k
    0 ≠ T.position side i ∧ T.savedRuler ≠ T.position side i ∧
      T.copyMirror ≠ T.position side i ∧ T.queryMirror ≠ T.position side i := by
  dsimp only
  have hb := canonicalWorkspace_positionBound side i
  refine ⟨(bussCanonicalEdgePosition_nonzero side i).symm, ?_, ?_, ?_⟩ <;>
    intro h <;> have hv := congrArg Fin.val h
  · change 9 + 2 * k = ((bussCanonicalEdgePlacement k).position side i).val at hv
    omega
  · change 10 + 2 * k = ((bussCanonicalEdgePlacement k).position side i).val at hv
    omega
  · change 11 + 2 * k = ((bussCanonicalEdgePlacement k).position side i).val at hv
    omega

/-- Prepare the coordinate-scan workspace in exactly `4 * e + 14` steps. -/
theorem bussCanonicalEdgeWorkspace_run {k q : ℕ} (w : List Bool) (e time : ℕ)
    (candidate : Option Bool) (bits : Fin 2 → Fin k → List Bool)
    (before : BussStagePlacement (BussEdgeMemory k q) 1 (11 + 2 * k))
    (hpositionHead : ∀ side i, before.heads ((bussCanonicalEdgePlacement k).position side i) = e + 2)
    (hpositionCells : ∀ side i, before.cells ((bussCanonicalEdgePlacement k).position side i) =
      fun p => (bits side i)[p]?.map Sum.inl)
    (hhead : before.heads 0 = e + 1) (hcell : before.cells 0 = bussRulerIndexTape e)
    (hsHead : before.heads (bussCanonicalEdgePlacement k).savedRuler = 0)
    (hsCells : before.cells (bussCanonicalEdgePlacement k).savedRuler = fun _ => none)
    (hcHead : before.heads (bussCanonicalEdgePlacement k).copyMirror = 0)
    (hcCells : before.cells (bussCanonicalEdgePlacement k).copyMirror = fun _ => none)
    (hqHead : before.heads (bussCanonicalEdgePlacement k).queryMirror = 0)
    (hqCells : before.cells (bussCanonicalEdgePlacement k).queryMirror = fun _ => none) :
    let T := bussCanonicalEdgePlacement k
    ∃ after, BussStagesRun w candidate (bussEdgeSetupStages T) time before (4 * e + 14) after ∧
      after.data = before.data ∧ BussEdgePairsReady e bits after ∧
      (∀ j, j ≠ 0 → j ≠ T.savedRuler → after.heads j = before.heads j) ∧
      (∀ j, j ≠ T.savedRuler → j ≠ T.copyMirror → j ≠ T.queryMirror → after.cells j = before.cells j) := by
  let T := bussCanonicalEdgePlacement k
  let after : BussStagePlacement (BussEdgeMemory k q) 1 (11 + 2 * k) :=
    ⟨before.data,
      fun i => if i = 0 then 0 else if i = T.savedRuler then e + 1 else before.heads i,
      fun i => if i = T.savedRuler then bussRulerIndexTape e
        else if i = T.copyMirror ∨ i = T.queryMirror then bussRulerMirrorTape else before.cells i⟩
  obtain ⟨hs, hc, hq⟩ := bussCanonicalEdgeWorkspace_nonzero k
  obtain ⟨hcs, hqs, _⟩ := bussCanonicalEdgeWorkspace_distinct k
  change T.savedRuler ≠ 0 at hs
  change T.copyMirror ≠ 0 at hc
  change T.queryMirror ≠ 0 at hq
  change T.copyMirror ≠ T.savedRuler at hcs
  change T.queryMirror ≠ T.savedRuler at hqs
  have hhframe (j : Fin (11 + 2 * k + 2)) (h₀ : j ≠ 0) (hr : j ≠ T.savedRuler) :
      after.heads j = before.heads j := by
    change (if j = 0 then 0 else if j = T.savedRuler then e + 1 else before.heads j) = _
    rw [ite_eq_right h₀, ite_eq_right hr]
  have hcframe (j : Fin (11 + 2 * k + 2)) (hr : j ≠ T.savedRuler)
      (hm : j ≠ T.copyMirror) (hn : j ≠ T.queryMirror) :
      after.cells j = before.cells j := by
    change (if j = T.savedRuler then bussRulerIndexTape e
      else if j = T.copyMirror ∨ j = T.queryMirror then bussRulerMirrorTape else before.cells j) = _
    rw [ite_eq_right hr, ite_eq_right (not_or.mpr ⟨hm, hn⟩)]
  refine ⟨after, bussEdgeSetupStages_run T e w time candidate before hs hc hq hcs hqs
    hhead hcell hsHead hsCells hcHead hcCells hqHead hqCells, rfl, ?_, hhframe, hcframe⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, (hhframe _ hc hcs).trans hcHead,
    (hhframe _ hq hqs).trans hqHead, ?_, ?_, ?_⟩
  · intro side i
    obtain ⟨h₀, hr, _, _⟩ := bussCanonicalEdgeWorkspace_position_ne side i
    exact (hhframe _ h₀.symm hr.symm).trans (hpositionHead side i)
  · intro side i
    obtain ⟨_, hr, hm, hn⟩ := bussCanonicalEdgeWorkspace_position_ne side i
    exact (hcframe _ hr.symm hm.symm hn.symm).trans (hpositionCells side i)
  · change (if T.savedRuler = 0 then 0 else if T.savedRuler = T.savedRuler then e + 1 else before.heads T.savedRuler) = _
    rw [ite_eq_right hs, ite_eq_left (rfl : T.savedRuler = T.savedRuler)]
  · change (if T.savedRuler = T.savedRuler then bussRulerIndexTape e
      else if T.savedRuler = T.copyMirror ∨ T.savedRuler = T.queryMirror then bussRulerMirrorTape
      else before.cells T.savedRuler) = _
    rw [ite_eq_left (rfl : T.savedRuler = T.savedRuler)]
  · change (if (0 : Fin (11 + 2 * k + 2)) = 0 then 0
      else if 0 = T.savedRuler then e + 1 else before.heads 0) = _
    rw [ite_eq_left (rfl : (0 : Fin (11 + 2 * k + 2)) = 0)]
  · change (if T.copyMirror = T.savedRuler then bussRulerIndexTape e
      else if T.copyMirror = T.copyMirror ∨ T.copyMirror = T.queryMirror then bussRulerMirrorTape
      else before.cells T.copyMirror) = _
    rw [ite_eq_right hcs, ite_eq_left (Or.inl rfl)]
  · change (if T.queryMirror = T.savedRuler then bussRulerIndexTape e
      else if T.queryMirror = T.copyMirror ∨ T.queryMirror = T.queryMirror then bussRulerMirrorTape
      else before.cells T.queryMirror) = _
    rw [ite_eq_right hqs, ite_eq_left (Or.inr rfl)]
  · intro p hp
    rw [hcframe 0 hs.symm hc.symm hq.symm, hcell, bussRulerIndexTape]
    rw [ite_eq_right (by omega : p ≠ 0), ite_eq_right (by omega : ¬p ≤ e)]


end Agafonov.Closing.Holzer2
