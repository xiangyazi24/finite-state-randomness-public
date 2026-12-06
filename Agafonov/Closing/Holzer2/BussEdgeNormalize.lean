module
public import Agafonov.Closing.Holzer2.BussEdgePayloadPair
@[expose] public section

/-!
# Normalize the physical row and column words

Holzer (2002), Lemma 7. Three possible predecessor passes keep
the full field widths while adjusting one-based configuration
numbers and the header column.
-/

namespace Agafonov.Closing.Holzer2

open Agafonov.Holzer Agafonov.Holzer.Logspace

noncomputable section


/-- The two raw words after the optional header and payload subtractions. -/
def bussEdgeNormalizedWord (row col : List Bool) (shift : Bool)
    (relay : Fin 2 → Bool) (side : Fin 2) : List Bool :=
  if side = 0 then (bussFieldBorrow row (!relay 0)).1
  else (bussFieldBorrow (bussFieldBorrow col shift).1 (!relay 1)).1

/-- The exact time of the row and column rewind and predecessor passes. -/
def bussEdgeNumberSteps (k q e : ℕ) (row col : List Bool) : ℕ :=
  let C := bussDyadicWidthConstant k q
  let rewind := fun i : Fin 2 => bussRulerMovesSteps e
    ((bussFieldWidthPasses k (C + if i = 1 then 1 else 0)).map
      (fun C => ((bussCanonicalEdgePlacement k).slot i, C, Move.left))) + 1
  rewind 0 + rewind 1 + (row.length + 2 + rewind 0) +
    (col.length + 2 + rewind 1) + (col.length + 2 + rewind 1)

/-- Both physical fields start at their last blank. Normalizing them
preserves the other tapes and returns both heads to the origin. -/
theorem bussCanonicalEdgeNormalize_run {k q : ℕ} (w row col : List Bool) (time : ℕ)
    (candidate : Option Bool) (hk : 0 < k)
    (before : BussStagePlacement (BussEdgeMemory k q) 1 (11 + 2 * k))
    (hhead : before.heads 0 = bussRulerExponent w.length + 1)
    (hcell : before.cells 0 = bussRulerIndexTape (bussRulerExponent w.length))
    (hrowLen : row.length = k * bussRulerExponent w.length + bussDyadicWidthConstant k q)
    (hcolLen : col.length = k * bussRulerExponent w.length + (bussDyadicWidthConstant k q + 1))
    (hheads : before.heads ((bussCanonicalEdgePlacement k).slot 0) = row.length ∧
      before.heads ((bussCanonicalEdgePlacement k).slot 1) = col.length)
    (hcells : before.cells ((bussCanonicalEdgePlacement k).slot 0) = (fun p => row[p]?.map Sum.inl) ∧
      before.cells ((bussCanonicalEdgePlacement k).slot 1) = fun p => col[p]?.map Sum.inl) :
    let words := bussEdgeNormalizedWord row col before.data.1 before.data.2.relay
    ∃ after, BussStagesRun w candidate (bussEdgeNumberStages (bussCanonicalEdgePlacement k) q) time before
        (bussEdgeNumberSteps k q (bussRulerExponent w.length) row col) after ∧
      after.data = before.data ∧
      (∀ side, after.heads ((bussCanonicalEdgePlacement k).slot side) = 0 ∧
        after.cells ((bussCanonicalEdgePlacement k).slot side) = fun p => (words side)[p]?.map Sum.inl) ∧
      ∀ i, i ≠ (bussCanonicalEdgePlacement k).slot 0 → i ≠ (bussCanonicalEdgePlacement k).slot 1 →
        after.heads i = before.heads i ∧ after.cells i = before.cells i := by
  let T := bussCanonicalEdgePlacement k
  let e := bussRulerExponent w.length
  let rowOut := (bussFieldBorrow row (!before.data.2.relay 0)).1
  let colOut := (bussFieldBorrow (bussFieldBorrow col before.data.1).1 (!before.data.2.relay 1)).1
  let after : BussStagePlacement (BussEdgeMemory k q) 1 (11 + 2 * k) :=
    ⟨before.data, Function.update (Function.update before.heads (T.slot 0) 0) (T.slot 1) 0,
      Function.update (Function.update before.cells (T.slot 0) (fun p => rowOut[p]?.map Sum.inl))
        (T.slot 1) (fun p => colOut[p]?.map Sum.inl)⟩
  have h₀₁ : T.slot 0 ≠ T.slot 1 := bussCanonicalEdgeSlot_ne k
  have hrun := bussEdgeNumberStages_run T q e w row col candidate time before hk
    (bussCanonicalEdgeSlot_nonzero k 0) (bussCanonicalEdgeSlot_nonzero k 1) h₀₁
    hhead hcell hrowLen hcolLen hheads.1 hheads.2 hcells.1 hcells.2
  have hrowWord : bussEdgeNormalizedWord row col before.data.1 before.data.2.relay 0 = rowOut :=
    ite_eq_left rfl
  have hcolWord : bussEdgeNormalizedWord row col before.data.1 before.data.2.relay 1 = colOut :=
    ite_eq_right (by decide)
  refine ⟨after, hrun, rfl, ?_, ?_⟩
  · intro side
    fin_cases side
    · change after.heads (T.slot 0) = 0 ∧ after.cells (T.slot 0) =
        (fun p => (bussEdgeNormalizedWord row col before.data.1 before.data.2.relay 0)[p]?.map Sum.inl)
      refine ⟨?_, ?_⟩
      · exact (Function.update_of_ne h₀₁ _ _).trans (Function.update_self _ _ _)
      · change Function.update (Function.update before.cells (T.slot 0) (fun p => rowOut[p]?.map Sum.inl))
          (T.slot 1) (fun p => colOut[p]?.map Sum.inl) (T.slot 0) = _
        rw [Function.update_of_ne h₀₁, Function.update_self, hrowWord]
    · change after.heads (T.slot 1) = 0 ∧ after.cells (T.slot 1) =
        (fun p => (bussEdgeNormalizedWord row col before.data.1 before.data.2.relay 1)[p]?.map Sum.inl)
      refine ⟨Function.update_self _ _ _, ?_⟩
      change Function.update (Function.update before.cells (T.slot 0) (fun p => rowOut[p]?.map Sum.inl))
        (T.slot 1) (fun p => colOut[p]?.map Sum.inl) (T.slot 1) = _
      rw [Function.update_self, hcolWord]
  · intro i hi₀ hi₁
    change i ≠ T.slot 0 at hi₀
    change i ≠ T.slot 1 at hi₁
    exact ⟨(Function.update_of_ne hi₁ _ _).trans (Function.update_of_ne hi₀ _ _),
      (Function.update_of_ne hi₁ _ _).trans (Function.update_of_ne hi₀ _ _)⟩

/-- An affine bound for both field normalizations, including dispatches. -/
theorem bussEdgeNumberSteps_le (k q e : ℕ) (row col : List Bool) (hk : 0 < k)
    (hrow : row.length = k * e + bussDyadicWidthConstant k q)
    (hcol : col.length = k * e + (bussDyadicWidthConstant k q + 1)) :
    bussEdgeNumberSteps k q e row col ≤ (43 * k + 8 * bussDyadicWidthConstant k q + 20) * (e + 1) := by
  let C := bussDyadicWidthConstant k q
  have hr (slot : Fin ((11 + 2 * k) + 2)) (c : ℕ) :
      bussRulerMovesSteps e ((bussFieldWidthPasses k c).map (fun j => (slot, j, Move.left))) =
        2 * (k * e) + c + 6 * k := by
    unfold bussRulerMovesSteps bussFieldWidthPasses
    simp only [List.map_cons, List.map_replicate, Nat.add_zero, List.sum_cons, List.sum_replicate,
      nsmul_eq_mul]
    change 2 * e + c + 6 + (k - 1) * (2 * e + 6) = 2 * (k * e) + c + 6 * k
    have hks : (k - 1).succ = k := by omega
    calc
      _ = ((k - 1) * (2 * e + 6) + (2 * e + 6)) + c := by omega
      _ = k * (2 * e + 6) + c := by rw [← Nat.succ_mul, hks]
      _ = 2 * (k * e) + c + 6 * k := by
        rw [Nat.mul_add, Nat.mul_left_comm k 2 e, Nat.mul_comm k 6]
        omega
  let r₀ := bussRulerMovesSteps e
    ((bussFieldWidthPasses k C).map (fun j => ((bussCanonicalEdgePlacement k).slot 0, j, Move.left)))
  let r₁ := bussRulerMovesSteps e
    ((bussFieldWidthPasses k (C + 1)).map (fun j => ((bussCanonicalEdgePlacement k).slot 1, j, Move.left)))
  have hr₀ : r₀ = 2 * (k * e) + C + 6 * k := hr _ _
  have hr₁ : r₁ = 2 * (k * e) + (C + 1) + 6 * k := hr _ _
  change row.length = k * e + C at hrow
  change col.length = k * e + (C + 1) at hcol
  change (r₀ + 1) + (r₁ + 1) + (row.length + 2 + (r₀ + 1)) +
      (col.length + 2 + (r₁ + 1)) + (col.length + 2 + (r₁ + 1)) ≤
    (43 * k + 8 * C + 20) * (e + 1)
  rw [hr₀, hr₁, hrow, hcol, Nat.mul_add, Nat.mul_one]
  have hmul : 13 * (k * e) ≤ (43 * k + 8 * C + 20) * e := by
    rw [← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (by omega)
  omega


end

end Agafonov.Closing.Holzer2
