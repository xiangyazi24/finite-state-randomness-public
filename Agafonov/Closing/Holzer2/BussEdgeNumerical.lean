module
public import Agafonov.Closing.Holzer2.BussEdgePairs
public import Agafonov.Closing.Holzer2.BussEdgePayload
@[expose] public section

/-!
# Interpret the bits scanned by the local edge evaluator

Holzer (2002), Lemma 7. The slot numbers are first converted to
their zero-based payloads. The finite observations obtained from
these payloads determine the corresponding layer-gap edge.
-/

namespace Agafonov.Closing.Holzer2

open Agafonov.Holzer

private theorem edgeBorrow_slot (word : List Bool) (j : ℕ)
    (hval : bussLowValue word = j) :
    bussLowValue (bussFieldBorrow word (!decide (j = 0))).1 = j - 1 := by
  by_cases h : j = 0
  · have hb : (!decide (j = 0)) = false := by simp [h]
    rw [hb, bussFieldBorrow_no_borrow, hval, h]
  · have hb : (!decide (j = 0)) = true := by simp [h]
    rw [hb]
    have hv := (bussFieldBorrow_value word true (by intro _; rw [hval]; omega)).2
    simpa only [hval, Bool.toNat_true] using hv

/-- The selected row and column borrows decode the one-based payloads,
with the header adjustment applied to the column first. -/
theorem bussEdgeNormalized_value (row col : List Bool) (u v : ℕ) (shift : Bool)
    (hrow : bussLowValue row = u) (hcol : bussLowValue col = v + shift.toNat) :
    bussLowValue (bussFieldBorrow row (!decide (u = 0))).1 = u - 1 ∧
      bussLowValue (bussFieldBorrow (bussFieldBorrow col shift).1 (!decide (v = 0))).1 = v - 1 := by
  refine ⟨edgeBorrow_slot row u hrow, edgeBorrow_slot _ v ?_⟩
  rw [(bussFieldBorrow_value col shift (by intro h; rw [hcol, h]; simp)).2, hcol]
  omega

private theorem decoded_position {k q n : ℕ} (j : Fin (dyadicConfigWidth k q n))
    (c : HolzerConfig k q n) (b : Fin k → Fin 2) (mode : Fin 2)
    (h : dyadicConfigDecode k q n j = some (.inr (c, b, mode))) (i : Fin k) :
    dyadicPayloadPosition k n (j.val - 1) i = (c.pos i).val := by
  unfold dyadicConfigDecode at h
  by_cases hj : j.val = 0
  · rw [ite_eq_left hj] at h
    cases h
  rw [ite_eq_right hj] at h
  dsimp only at h
  by_cases hp : dyadicPayloadState k n (j.val - 1) < q ∧
      ∀ i, dyadicPayloadPosition k n (j.val - 1) i < n + 2
  · rw [dite_eq_left hp] at h
    exact congrArg (fun x : HolzerConfig k q n × (Fin k → Fin 2) × Fin 2 => (x.1.pos i).val)
      (Sum.inr.inj (Option.some.inj h))
  · rw [dite_eq_right hp] at h
    cases h

/-- The live coordinate words, their marked probes, and the paired
comparisons determine the same bit as the indexed layer-gap graph. -/
theorem bussEdgePairFold_edge {k q : ℕ} (M : HolzerMachine Bool k q) (det : Bool)
    (w : List Bool) (slots : Fin 2 → Fin (dyadicConfigWidth k q w.length))
    (bits : Fin 2 → Fin k → List Bool) (before : BussEdgeMemory k q)
    (hvalue : ∀ side i, bussLowValue (bits side i) =
      dyadicPayloadPosition k w.length ((slots side).val - 1) i)
    (hwidth : ∀ i, (bits 0 i).length = (bits 1 i).length)
    (hrelay : ∀ side, before.2.relay side = decide ((slots side).val = 0))
    (hlow : ∀ side, (before.2.payload side).1.val = ((slots side).val - 1) % 2 ^ (k + 1))
    (hstate : ∀ side, (before.2.payload side).2.val =
      min q (dyadicPayloadState k w.length ((slots side).val - 1))) :
    let after := (List.finRange k).foldl (bussEdgePairUpdate w bits) before
    bussEdgeDataBit M det after.2 = dyadicConfigEdge
      (dyadicConfigEmbedding k q w.length) M det (HolzerBPInput w) before.2.phase (slots 0) (slots 1) := by
  let after := (List.finRange k).foldl (bussEdgePairUpdate w bits) before
  obtain ⟨_, _, _, hphase, hr, hp, hon, hprobe, hcomp⟩ :=
    bussEdgePairFold_finRange w bits before
  have hsides (side : Fin 2) :
      bussEdgeSide after.2 side = bussSlotDescription (dyadicConfigDecode k q w.length (slots side)) := by
    refine bussEdgeSide_correct w after.2 side (slots side) ?_ ?_ ?_ ?_ ?_
    · rw [hr, hrelay]
    · rw [hp, hlow]
    · rw [hp, hstate]
    · funext i
      rw [hprobe, hvalue]
    · funext i
      rw [hon, hvalue]
  have hmove := bussEdgeDisplacement_correct after.2
    (dyadicConfigDecode k q w.length (slots 0)) (dyadicConfigDecode k q w.length (slots 1))
    (hsides 0) (hsides 1) (by
      intro c d b v m p hc hd i
      obtain ⟨hf, hg⟩ := bussEdgePair_zip (hwidth i)
      refine ⟨(bits 0 i).zip (bits 1 i), hcomp i, ?_, ?_⟩
      · rw [hf, hvalue]
        exact decoded_position (slots 0) c b m hc i
      · rw [hg, hvalue]
        exact decoded_position (slots 1) d v p hd i)
  have hread := bussEdgeReadBit_correct w after.2 (dyadicConfigDecode k q w.length (slots 0))
    (hsides 0) (by
      intro c b m h i
      rw [hprobe, hvalue, decoded_position (slots 0) c b m h i])
  change bussEdgeDataBit M det after.2 = _
  rw [bussEdgeDataBit_correct M det (HolzerBPInput w) after.2 (slots 0) (slots 1)
    (hsides 0) (hsides 1) hmove hread, hphase]


end Agafonov.Closing.Holzer2
