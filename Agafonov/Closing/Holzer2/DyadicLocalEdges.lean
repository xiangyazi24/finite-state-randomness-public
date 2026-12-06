module
public import Agafonov.Closing.Holzer2.DyadicConfigDecode
public import Agafonov.Closing.Holzer.LogtimeLayout
@[expose] public section

/-!
# Local tests for the dyadic configuration graph

Holzer (2002), Lemma 7. Each numbered edge is blank, constant,
or selected by one input literal. Real positions and their
buffers supply the fixed finite instruction table.
-/

namespace Agafonov.Closing.Holzer2

open Agafonov.Holzer

noncomputable section

/-- An edge bit of the dyadic graph is described by a literal.
Dummy sources and targets select the constant zero. -/
def dyadicConfigEdgeLiteral {k q n : ℕ} (M : HolzerMachine Bool k q) (det : Bool)
    (phase : LayerGapConfigPhase k q) (u v : Fin (dyadicConfigWidth k q n)) : HolzerGapLiteral n := by
  classical
  exact match dyadicConfigDecode k q n u, dyadicConfigDecode k q n v with
  | some a, some b => layerGapTableLiteral (layerGapPhaseQuery phase a)
      (fun read => decide (b ∈ layerGapSuccessors M det phase a read))
  | _, _ => .const false

/-- The literal depends on the row numbers and phase, with its
evaluation supplying the original dyadic graph edge. -/
theorem dyadicConfigEdgeLiteral_eval {k q n : ℕ} (M : HolzerMachine Bool k q) (det : Bool)
    (x : Fin n → Bool) (phase : LayerGapConfigPhase k q) (u v : Fin (dyadicConfigWidth k q n)) :
    (dyadicConfigEdgeLiteral M det phase u v).eval x =
      dyadicConfigEdge (dyadicConfigEmbedding k q n) M det x phase u v := by
  classical
  apply Bool.eq_iff_iff.mpr
  rw [dyadicConfigEdge_decode]
  unfold dyadicConfigEdgeLiteral
  cases hu : dyadicConfigDecode k q n u <;> cases hv : dyadicConfigDecode k q n v
  · simp [HolzerGapLiteral.eval]
  · simp [HolzerGapLiteral.eval]
  · simp [HolzerGapLiteral.eval]
  · rw [layerGapTableLiteral_eval, decide_eq_true_iff]
    simp [layerGapActualSuccessors]

/-- Classify actual markers by a marked probe, replacing a data cell
by its buffered bit when evaluating a later phase. -/
def dyadicBufferedProbe (w : List Bool) (p digit : ℕ) : Option (HolzerTapeSym Bool) :=
  (Agafonov.Closing.Holzer.markedQuery w p).map fun symbol => match symbol with
    | .left => .left
    | .right => .right
    | .letter _ => .letter (decide (digit = 1))

/-- For a valid configuration, the buffered marked probe reads
exactly the view used by the fixed instruction table. -/
theorem dyadicBufferedProbe_correct {k q : ℕ} (w : List Bool)
    (c : HolzerConfig k q w.length) (v : Fin k → Fin 2) (i : Fin k) :
    dyadicBufferedProbe w (c.pos i).val (v i).val = some (layerGapBufferedView c v i) := by
  rw [dyadicBufferedProbe, Agafonov.Closing.Holzer.markedQuery_read, layerGapBufferedView, HolzerRead]
  by_cases hl : (c.pos i).val = 0
  · rw [dite_eq_left hl, ite_eq_left hl]
    rfl
  · rw [dite_eq_right hl, ite_eq_right hl]
    by_cases hr : (c.pos i).val = w.length + 1
    · rw [dite_eq_left hr, ite_eq_left hr]
      rfl
    · rw [dite_eq_right hr, ite_eq_right hr]
      rfl

/-- A read-phase buffer update uses a letter read at its valid
position, and zero at either marker. -/
theorem dyadicReadProbe_correct {k q : ℕ} (w : List Bool)
    (c : HolzerConfig k q w.length) (i : Fin k) :
    (match Agafonov.Closing.Holzer.markedQuery w (c.pos i).val with
      | some (.letter b) => b
      | _ => false) = layerGapReadBit (HolzerBPInput w) c i := by
  rw [Agafonov.Closing.Holzer.markedQuery_read, HolzerRead, layerGapReadBit, layerGapPositionQuery]
  by_cases hl : (c.pos i).val = 0
  · rw [dite_eq_left hl, dite_eq_right (by omega)]
    rfl
  · rw [dite_eq_right hl]
    by_cases hr : (c.pos i).val = w.length + 1
    · rw [dite_eq_left hr, dite_eq_right (by omega)]
      rfl
    · have hh : 0 < (c.pos i).val ∧ (c.pos i).val < w.length + 1 := by
        have := (c.pos i).isLt
        omega
      rw [dite_eq_right hr, dite_eq_left hh]
      rfl

/-- For a legal source action, target equality uses only the fixed
state field and equality or a signed unit difference at each head. -/
theorem dyadicMotionFields_iff {k q n : ℕ} (M : HolzerMachine Bool k q)
    (c target : HolzerConfig k q n) (v : Fin k → Fin 2) (a : HolzerAction k q)
    (ha : HolzerEnabled M.instruction c.state (layerGapBufferedView c v) a) :
    target = layerGapMoveConfig c a ↔ target.state = a.1 ∧
      ∀ i : Fin k, match a.2 i with
      | .left => (target.pos i).val + 1 = (c.pos i).val
      | .stay => (target.pos i).val = (c.pos i).val
      | .right => (target.pos i).val = (c.pos i).val + 1 := by
  have hm := layerGapMoveConfig_signed M c v a ha
  constructor
  · rintro rfl
    refine ⟨rfl, fun i => ?_⟩
    have hv := hm i
    cases he : a.2 i <;> simp only [he, HolzerOffset, Int.ofNat_eq_natCast] at hv ⊢ <;> omega
  · rintro ⟨hs, hp⟩
    have hpos : target.pos = (layerGapMoveConfig c a).pos := by
      funext i
      apply Fin.ext
      have he := hm i
      have hi := hp i
      cases hd : a.2 i <;> simp only [hd, HolzerOffset, Int.ofNat_eq_natCast] at he hi <;> omega
    exact dyadicConfig_eq hs hpos


end

end Agafonov.Closing.Holzer2
