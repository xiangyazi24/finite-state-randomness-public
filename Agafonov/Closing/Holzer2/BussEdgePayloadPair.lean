module
public import Agafonov.Closing.Holzer2.BussEdgePayload
@[expose] public section

/-!
# Read both normalized Buss slots

Holzer (2002), Lemma 7, and Buss (1987), Sections 2–3.
The two slot scans share the length ruler. Each scan writes its own
coordinate tapes and updates only its own payload in the retained data.
-/

namespace Agafonov.Closing.Holzer2

open Agafonov.Holzer

noncomputable section

private theorem canonicalSlotValue (k : ℕ) (side : Fin 2) :
    ((bussCanonicalEdgePlacement k).slot side).val = if side = 0 then 6 else 5 := by
  fin_cases side
  · change 6 % (11 + 2 * k + 2) = 6
    exact Nat.mod_eq_of_lt (by omega)
  · change 5 % (11 + 2 * k + 2) = 5
    exact Nat.mod_eq_of_lt (by omega)

private theorem canonicalPositionValue (k : ℕ) (side : Fin 2) (i : Fin k) :
    ((bussCanonicalEdgePlacement k).position side i).val = 9 + side.val * k + i.val := rfl

/-- Each raw slot tape is distinct from the ruler tape. -/
theorem bussCanonicalEdgeSlot_nonzero (k : ℕ) (side : Fin 2) :
    (bussCanonicalEdgePlacement k).slot side ≠ 0 := by
  intro h
  have hv := congrArg Fin.val h
  rw [canonicalSlotValue] at hv
  fin_cases side <;> simp at hv

/-- The two raw slots occupy distinct tapes. -/
theorem bussCanonicalEdgeSlot_ne (k : ℕ) :
    (bussCanonicalEdgePlacement k).slot 0 ≠ (bussCanonicalEdgePlacement k).slot 1 := by
  intro h
  have hv := congrArg Fin.val h
  simp [canonicalSlotValue] at hv

/-- No coordinate tape is the ruler tape. -/
theorem bussCanonicalEdgePosition_nonzero {k : ℕ} (side : Fin 2) (i : Fin k) :
    (bussCanonicalEdgePlacement k).position side i ≠ 0 := by
  intro h
  have hv := congrArg Fin.val h
  change 9 + side.val * k + i.val = 0 at hv
  omega

/-- Every coordinate tape is distinct from both raw slot tapes. -/
theorem bussCanonicalEdgePosition_slot_ne {k : ℕ} (side raw : Fin 2) (i : Fin k) :
    (bussCanonicalEdgePlacement k).position side i ≠ (bussCanonicalEdgePlacement k).slot raw := by
  intro h
  have hv := congrArg Fin.val h
  simp only [canonicalPositionValue, canonicalSlotValue] at hv
  split at hv <;> omega

/-- The side and coordinate together identify a unique tape. -/
theorem bussCanonicalEdgePosition_eq_iff {k : ℕ} {s t : Fin 2} {i j : Fin k} :
    (bussCanonicalEdgePlacement k).position s i = (bussCanonicalEdgePlacement k).position t j ↔
      s = t ∧ i = j := by
  constructor
  · intro h
    have hv := congrArg Fin.val h
    simp only [canonicalPositionValue] at hv
    have hi := i.isLt
    have hj := j.isLt
    have hside : s = t := by
      by_contra hn
      fin_cases s <;> fin_cases t <;> simp at hv hn <;> omega
    subst t
    exact ⟨rfl, Fin.ext (by omega)⟩
  · rintro ⟨rfl, rfl⟩
    rfl

/-- Time of one normalized payload read, including dispatches. -/
def bussEdgePayloadSteps (k n : ℕ) (bits : List Bool) : ℕ :=
  k + 2 + k * (2 * bussRulerExponent n + 7) +
    ((bits.drop (k + 1 + dyadicPositionBits n * k)).length + 2)

/-- A full normalized payload supplies a complete ruler-width word for
each coordinate. -/
theorem bussEdgePositionWord_length {k n : ℕ} (bits : List Bool)
    (h : k + 1 + dyadicPositionBits n * k ≤ bits.length) (i : Fin k) :
    (bussEdgePositionWord k n bits i).length = dyadicPositionBits n := by
  let a := dyadicPositionBits n
  change k + 1 + a * k ≤ bits.length at h
  have hi : a * (i.val + 1) ≤ a * k := Nat.mul_le_mul_left a i.isLt
  rw [Nat.mul_succ] at hi
  change ((bits.drop (k + 1 + a * i.val)).take a).length = a
  rw [List.length_take, List.length_drop, min_eq_left (by omega)]

/-- Read both normalized slots in order, retaining each payload and
placing its coordinate fields on their own tapes. -/
theorem bussEdgePayloadPair_run {k q : ℕ} (w row col : List Bool) (candidate : Option Bool)
    (time : ℕ) (before : BussStagePlacement (BussEdgeMemory k q) 1 (11 + 2 * k))
    (hrowHead : before.heads ((bussCanonicalEdgePlacement k).slot 0) = 0)
    (hcolHead : before.heads ((bussCanonicalEdgePlacement k).slot 1) = 0)
    (hrowCells : before.cells ((bussCanonicalEdgePlacement k).slot 0) = fun i => row[i]?.map Sum.inl)
    (hcolCells : before.cells ((bussCanonicalEdgePlacement k).slot 1) = fun i => col[i]?.map Sum.inl)
    (hposition : ∀ side i, before.heads ((bussCanonicalEdgePlacement k).position side i) = 0 ∧
      before.cells ((bussCanonicalEdgePlacement k).position side i) = fun _ => none)
    (hhead : before.heads 0 = bussRulerExponent w.length + 1)
    (hcell : before.cells 0 = bussRulerIndexTape (bussRulerExponent w.length))
    (hrow : k + 1 + dyadicPositionBits w.length * k ≤ row.length)
    (hcol : k + 1 + dyadicPositionBits w.length * k ≤ col.length) :
    let T := bussCanonicalEdgePlacement k
    ∃ after rowPart colPart,
      BussStagesRun w candidate (bussEdgePayloadStages T q 0 ++ bussEdgePayloadStages T q 1)
        time before (bussEdgePayloadSteps k w.length row + bussEdgePayloadSteps k w.length col) after ∧
      after.data = bussEdgeSetPayload 1 (bussEdgeSetPayload 0 before.data rowPart) colPart ∧
      after.data.2.payload 0 = rowPart ∧ after.data.2.payload 1 = colPart ∧
      rowPart.1.val = bussLowValue row % 2 ^ (k + 1) ∧
      rowPart.2.val = min q (dyadicPayloadState k w.length (bussLowValue row)) ∧
      colPart.1.val = bussLowValue col % 2 ^ (k + 1) ∧
      colPart.2.val = min q (dyadicPayloadState k w.length (bussLowValue col)) ∧
      (∀ i, let word := bussEdgePositionWord k w.length row i
        after.heads (T.position 0 i) = word.length ∧
          after.cells (T.position 0 i) = fun p => word[p]?.map Sum.inl) ∧
      (∀ i, let word := bussEdgePositionWord k w.length col i
        after.heads (T.position 1 i) = word.length ∧
          after.cells (T.position 1 i) = fun p => word[p]?.map Sum.inl) ∧
      (∀ j, j ≠ T.slot 0 → j ≠ T.slot 1 → (∀ s i, j ≠ T.position s i) →
        after.heads j = before.heads j) ∧
      (∀ j, (∀ s i, j ≠ T.position s i) → after.cells j = before.cells j) := by
  let T := bussCanonicalEdgePlacement k
  let a := bussEdgePayloadSteps k w.length row
  have hinj (side : Fin 2) : Function.Injective (T.position side) :=
    fun _ _ h => (bussCanonicalEdgePosition_eq_iff.mp h).2
  have hcross (i j : Fin k) : T.position 0 i ≠ T.position 1 j := by
    intro h
    exact (by decide : (0 : Fin 2) ≠ 1) (bussCanonicalEdgePosition_eq_iff.mp h).1
  have hreadRow (i : ℕ) : before.cells (T.slot 0) (before.heads (T.slot 0) + i) = row[i]?.map Sum.inl := by
    rw [hrowHead, Nat.zero_add, hrowCells]
  obtain ⟨mid, rowPart, hrunR, hdataR, hloR, hhiR, hwordsR, hheadsR, hcellsR⟩ :=
    bussEdgePayload_run T 0 w row candidate time before (bussCanonicalEdgeSlot_nonzero k 0) (hinj 0)
      (fun i => ⟨bussCanonicalEdgePosition_nonzero 0 i, bussCanonicalEdgePosition_slot_ne 0 0 i, hposition 0 i⟩)
      hhead hcell hrow hreadRow
  have hwordC (i : Fin k) : T.position 1 i ≠ 0 ∧ T.position 1 i ≠ T.slot 1 ∧
      mid.heads (T.position 1 i) = 0 ∧ mid.cells (T.position 1 i) = fun _ => none :=
    ⟨bussCanonicalEdgePosition_nonzero 1 i, bussCanonicalEdgePosition_slot_ne 1 1 i,
      (hheadsR _ (bussCanonicalEdgePosition_slot_ne 1 0 i) (fun j => (hcross j i).symm)).trans
        (hposition 1 i).1,
      (hcellsR _ (fun j => (hcross j i).symm)).trans (hposition 1 i).2⟩
  have hreadCol (i : ℕ) : mid.cells (T.slot 1) (mid.heads (T.slot 1) + i) = col[i]?.map Sum.inl := by
    rw [hheadsR _ (bussCanonicalEdgeSlot_ne k).symm (fun j => (bussCanonicalEdgePosition_slot_ne 0 1 j).symm),
      hcolHead, Nat.zero_add, hcellsR _ (fun j => (bussCanonicalEdgePosition_slot_ne 0 1 j).symm), hcolCells]
  obtain ⟨after, colPart, hrunC, hdataC, hloC, hhiC, hwordsC, hheadsC, hcellsC⟩ :=
    bussEdgePayload_run T 1 w col candidate (time + a) mid (bussCanonicalEdgeSlot_nonzero k 1) (hinj 1)
      hwordC
      ((hheadsR 0 (bussCanonicalEdgeSlot_nonzero k 0).symm
        (fun j => (bussCanonicalEdgePosition_nonzero 0 j).symm)).trans hhead)
      ((hcellsR 0 (fun j => (bussCanonicalEdgePosition_nonzero 0 j).symm)).trans hcell)
      hcol hreadCol
  have hdata : after.data = bussEdgeSetPayload 1 (bussEdgeSetPayload 0 before.data rowPart) colPart := by
    rw [hdataC, hdataR]
  refine ⟨after, rowPart, colPart, hrunR.append hrunC, hdata, ?_, ?_,
    hloR, hhiR, hloC, hhiC, ?_, hwordsC, ?_, ?_⟩
  · rw [hdata]
    simp [bussEdgeSetPayload]
  · rw [hdata]
    simp [bussEdgeSetPayload]
  · intro i
    exact ⟨(hheadsC _ (bussCanonicalEdgePosition_slot_ne 0 1 i) (hcross i)).trans (hwordsR i).1,
      (hcellsC _ (hcross i)).trans (hwordsR i).2⟩
  · intro j h₀ h₁ hp
    exact (hheadsC j h₁ (hp 1)).trans (hheadsR j h₀ (hp 0))
  · intro j hp
    exact (hcellsC j (hp 1)).trans (hcellsR j (hp 0))


end

end Agafonov.Closing.Holzer2
