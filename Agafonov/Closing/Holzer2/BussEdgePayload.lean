module
public import Agafonov.Closing.Holzer2.BussEdgeProgram
public import Agafonov.Closing.Holzer2.BussSlotWords
@[expose] public section

/-!
# Read one normalized slot on the edge workspace

Holzer (2002), Lemma 7. The position copy stages consume exactly
one marked-coordinate slice per head, leaving the fixed state
field to its saturated scan.
-/

namespace Agafonov.Closing.Holzer2

open Agafonov.Holzer

noncomputable section

/-- The word copied to the coordinate tape of head `i`. -/
def bussEdgePositionWord (k n : ℕ) (bits : List Bool) (i : Fin k) : List Bool :=
  (bits.drop (k + 1 + dyadicPositionBits n * i.val)).take (dyadicPositionBits n)

private def edgePayloadFields {k t : ℕ} (T : BussEdgePlacement k t) (side : Fin 2)
    (n : ℕ) (bits : List Bool) : List (Fin (t + 2) × List Bool) :=
  List.ofFn fun i => (T.position side i, bussEdgePositionWord k n bits i)

private theorem edgePayloadFields_targets {k t : ℕ} (T : BussEdgePlacement k t) (side : Fin 2)
    (n : ℕ) (bits : List Bool) :
    (edgePayloadFields T side n bits).map Prod.fst = (List.finRange k).map (T.position side) := by
  rw [edgePayloadFields, List.map_ofFn, List.ofFn_eq_map]
  rfl

private theorem edgePayloadFields_join {k t : ℕ} (T : BussEdgePlacement k t) (side : Fin 2)
    (n : ℕ) (bits : List Bool) :
    (bits.take (k + 1) ++ (edgePayloadFields T side n bits).flatMap Prod.snd) ++
        bits.drop (k + 1 + dyadicPositionBits n * k) = bits := by
  have hjoin := bussSlotWords_decompose k n bits
  have hf : (edgePayloadFields T side n bits).flatMap Prod.snd =
      (List.ofFn (bussEdgePositionWord k n bits)).flatten := by
    rw [List.flatMap_def, edgePayloadFields, List.map_ofFn]
    rfl
  rw [hf]
  exact hjoin

/-- Read the mode and buffer, distribute the position words, and
read the capped state while retaining the rest of the edge record. -/
theorem bussEdgePayload_run {k q t : ℕ} (T : BussEdgePlacement k t) (side : Fin 2)
    (w bits : List Bool) (candidate : Option Bool) (time : ℕ)
    (before : BussStagePlacement (BussEdgeMemory k q) 1 t)
    (hsource : T.slot side ≠ 0) (hinj : Function.Injective (T.position side))
    (hwords : ∀ i, T.position side i ≠ 0 ∧ T.position side i ≠ T.slot side ∧
      before.heads (T.position side i) = 0 ∧ before.cells (T.position side i) = fun _ => none)
    (hhead : before.heads 0 = bussRulerExponent w.length + 1)
    (hcell : before.cells 0 = bussRulerIndexTape (bussRulerExponent w.length))
    (hlen : k + 1 + dyadicPositionBits w.length * k ≤ bits.length)
    (hsrc : ∀ i, before.cells (T.slot side) (before.heads (T.slot side) + i) = bits[i]?.map Sum.inl) :
    let e := bussRulerExponent w.length
    let hi := bits.drop (k + 1 + dyadicPositionBits w.length * k)
    let steps := k + 2 + k * (2 * e + 7) + (hi.length + 2)
    ∃ after part, BussStagesRun w candidate (bussEdgePayloadStages T q side) time before steps after ∧
      after.data = bussEdgeSetPayload side before.data part ∧
      part.1.val = bussLowValue bits % 2 ^ (k + 1) ∧
      part.2.val = min q (dyadicPayloadState k w.length (bussLowValue bits)) ∧
      (∀ i, let word := bussEdgePositionWord k w.length bits i
        after.heads (T.position side i) = word.length ∧
          after.cells (T.position side i) = fun p => word[p]?.map Sum.inl) ∧
      (∀ j, j ≠ T.slot side → (∀ i, j ≠ T.position side i) → after.heads j = before.heads j) ∧
      (∀ j, (∀ i, j ≠ T.position side i) → after.cells j = before.cells j) := by
  let e := bussRulerExponent w.length
  let a := dyadicPositionBits w.length
  let lo := bits.take (k + 1)
  let hi := bits.drop (k + 1 + a * k)
  let src := T.slot side
  let fields := edgePayloadFields T side w.length bits
  change k + 1 + a * k ≤ bits.length at hlen
  let source : BussStagePlacement (BussPayloadData k q) 1 t := ⟨before.data.2.payload side, before.heads, before.cells⟩
  have htargets : fields.map Prod.fst = (List.finRange k).map (T.position side) :=
    edgePayloadFields_targets T side w.length bits
  have hw (i : Fin k) : (bussEdgePositionWord k w.length bits i).length = e + 2 := by
    have hle : a * (i.val + 1) ≤ a * k := Nat.mul_le_mul_left a i.isLt
    rw [Nat.mul_succ] at hle
    change ((bits.drop (k + 1 + a * i.val)).take a).length = a
    rw [List.length_take, List.length_drop, min_eq_left (by omega)]
  have hlo : lo.length = k + 1 := by
    change (bits.take (k + 1)).length = k + 1
    rw [List.length_take, min_eq_left (by omega)]
  have hfields (f : Fin (t + 2) × List Bool) (hf : f ∈ fields) :
      f.1 ≠ 0 ∧ f.1 ≠ src ∧ f.2.length = e + 2 ∧
        source.heads f.1 = 0 ∧ source.cells f.1 = fun _ => none := by
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hf
    obtain ⟨hz, hs, hh, hc⟩ := hwords i
    exact ⟨hz, hs, hw i, hh, hc⟩
  have hnd : (fields.map Prod.fst).Nodup := by
    rw [htargets]
    exact (List.nodup_finRange k).map hinj
  have hread : ∀ i, source.cells src (source.heads src + i) =
      ((lo ++ fields.flatMap Prod.snd) ++ hi)[i]?.map Sum.inl := by
    change ∀ i, source.cells src (source.heads src + i) =
      ((bits.take (k + 1) ++ (edgePayloadFields T side w.length bits).flatMap Prod.snd) ++
        bits.drop (k + 1 + dyadicPositionBits w.length * k))[i]?.map Sum.inl
    rw [edgePayloadFields_join T side w.length bits]
    exact hsrc
  obtain ⟨v, hrun, hprefix, hstate, hon, hheads, hcellframe⟩ :=
    bussPayloadStages_run k q e src hsource w candidate time lo hi fields source hlo hnd hfields hhead hcell hread
  have hlenf : fields.length = k := List.length_ofFn
  rw [htargets, hlenf] at hrun
  let part := v.data
  let after : BussStagePlacement (BussEdgeMemory k q) 1 t :=
    ⟨bussEdgeSetPayload side before.data part, v.heads, v.cells⟩
  refine ⟨after, part, bussEdgePayloadStages_lift T q side w candidate time _ before v hrun, rfl, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hprefix, show bussLowValue lo = bussLowValue bits % 2 ^ (k + 1) from bussLowValue_take bits _, Nat.mod_mod]
  · rw [hstate]
    exact congrArg (min q) (bussSlotState_word k w.length bits)
  · intro i
    let f := (T.position side i, bussEdgePositionWord k w.length bits i)
    have hf : f ∈ fields := List.mem_ofFn.mpr ⟨i, rfl⟩
    obtain ⟨hh, hc⟩ := hon f hf
    refine ⟨hh, ?_⟩
    rw [hc]
    funext p
    by_cases hp : p < f.2.length
    · rw [bussRulerCopyOverlay, ite_eq_left hp]
    · rw [bussRulerCopyOverlay, ite_eq_right hp, List.getElem?_eq_none_iff.mpr (Nat.le_of_not_gt hp)]
      rfl
  · intro i hi hn
    apply hheads i hi
    rw [htargets]
    rintro h
    obtain ⟨j, _, hij⟩ := List.mem_map.mp h
    exact (hn j) hij.symm
  · intro i hn
    apply hcellframe i
    rw [htargets]
    rintro h
    obtain ⟨j, _, hij⟩ := List.mem_map.mp h
    exact (hn j) hij.symm


end

end Agafonov.Closing.Holzer2
