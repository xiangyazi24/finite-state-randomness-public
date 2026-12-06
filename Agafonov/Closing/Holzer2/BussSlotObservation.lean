module
public import Agafonov.Closing.Holzer2.BussFiniteEdge
@[expose] public section

/-!
# Recover slots from finite control observations

Holzer (2002), Lemma 7, and Buss (1987), Sections 2–3.
The state field has fixed width and a marked probe tests each
unbounded position field without keeping its value in control.
-/

namespace Agafonov.Closing.Holzer2

open Agafonov.Holzer

noncomputable section

def bufferedObservation (bit : Fin 2) (symbol : HolzerTapeSym Bool) : HolzerTapeSym Bool :=
  match symbol with
  | .left => .left
  | .right => .right
  | .letter _ => .letter (decide (bit.val = 1))

/-- Turn the relay flag, state field, mode, buffer, marked probes, and
coordinate-one tests into a finite slot description. -/
def bussSlotObservation {k q : ℕ} (relay : Bool) (state : ℕ) (buffer : Fin k → Fin 2)
    (mode : Fin 2) (probe : Fin k → Option (HolzerTapeSym Bool)) (one : Fin k → Bool) :
    Option (Fin 1 ⊕ BussSlotFields k q) :=
  if relay then some (.inl 0)
  else if hs : state < q then
    if ∀ i, (probe i).isSome = true then
      some (.inr ⟨⟨state, hs⟩, buffer, mode,
        fun i => ((probe i).map (bufferedObservation (buffer i))).getD .left,
        decide (∀ i, one i = true)⟩)
    else none
  else none

/-- A saturated state scan retains exactly the information needed
to distinguish valid states from padding. -/
theorem bussSlotObservation_state_cap {k q : ℕ} (relay : Bool) (state : ℕ) (buffer : Fin k → Fin 2)
    (mode : Fin 2) (probe : Fin k → Option (HolzerTapeSym Bool)) (one : Fin k → Bool) :
    bussSlotObservation (q := q) relay (min q state) buffer mode probe one =
      bussSlotObservation (q := q) relay state buffer mode probe one := by
  by_cases h : state < q
  · rw [min_eq_right (Nat.le_of_lt h)]
  · have hm : min q state = q := min_eq_left (Nat.le_of_not_gt h)
    rw [hm]
    simp [bussSlotObservation, h]

private theorem mark_some_iff (w : List Bool) (p : ℕ) :
    (Agafonov.Closing.Holzer.markedQuery w p).isSome = true ↔ p < w.length + 2 := by
  by_cases hp : p < w.length + 2
  · have h := Agafonov.Closing.Holzer.markedQuery_read w ⟨p, hp⟩
    change Agafonov.Closing.Holzer.markedQuery w p = some _ at h
    simp [h, hp]
  · have h := (Agafonov.Closing.Holzer.markedQuery_outside w p).mpr (by omega)
    simp [h, hp]

/-- The numerical fields and the observable marked probes give
the slot description of exactly the row that was serialized. -/
theorem bussSlotObservation_numbered (k q : ℕ) (w : List Bool)
    (j : Fin (dyadicConfigWidth k q w.length)) :
    let payload := j.val - 1
    let state := dyadicPayloadState k w.length payload
    let pos := dyadicPayloadPosition k w.length payload
    let buffer := dyadicPayloadBuffer k payload
    let mode := dyadicPayloadMode payload
    bussSlotObservation (q := q) (decide (j.val = 0)) state buffer mode
        (fun i => Agafonov.Closing.Holzer.markedQuery w (pos i)) (fun i => decide (pos i = 1)) =
      bussSlotDescription (dyadicConfigDecode k q w.length j) := by
  let v := j.val - 1
  let s := dyadicPayloadState k w.length v
  let p := dyadicPayloadPosition k w.length v
  let b := dyadicPayloadBuffer k v
  let m := dyadicPayloadMode v
  change bussSlotObservation (q := q) (decide (j.val = 0)) s b m
    (fun i => Agafonov.Closing.Holzer.markedQuery w (p i)) (fun i => decide (p i = 1)) = _
  by_cases hj : j.val = 0
  · simp [bussSlotObservation, dyadicConfigDecode, bussSlotDescription, layerGapAcceptSlot, hj]
  · have hv : (∀ i, (Agafonov.Closing.Holzer.markedQuery w (p i)).isSome = true) ↔
        ∀ i, p i < w.length + 2 := by simp only [mark_some_iff]
    by_cases hs : s < q
    · by_cases hp : ∀ i, p i < w.length + 2
      · let c : HolzerConfig k q w.length := ⟨⟨s, hs⟩, fun i => ⟨p i, hp i⟩⟩
        have hdecodes : dyadicConfigDecode k q w.length j = some (.inr (c, b, m)) := by
          unfold dyadicConfigDecode
          rw [ite_eq_right hj, dite_eq_left (And.intro hs hp)]
        have hon : (∀ i, decide (p i = 1) = true) ↔ ∀ i, (c.pos i).val = 1 := by
          simp only [c, decide_eq_true_iff]
        have hview : (fun i => ((Agafonov.Closing.Holzer.markedQuery w (p i)).map
            (bufferedObservation (b i))).getD .left) = layerGapBufferedView c b := by
          funext i
          change (dyadicBufferedProbe w (c.pos i).val (b i).val).getD .left = _
          rw [dyadicBufferedProbe_correct]
          rfl
        have hj' : decide (j.val = 0) = false := by simp [hj]
        rw [hdecodes]
        simp only [bussSlotObservation, hj', Bool.false_eq_true,
          ite_false, dite_eq_left hs, ite_eq_left (hv.mpr hp), hon, hview]
        rfl
      · simp [bussSlotObservation, dyadicConfigDecode, hj, hs, hv, hp, bussSlotDescription, s, p, v]
    · simp [bussSlotObservation, dyadicConfigDecode, hj, hs, bussSlotDescription, s, v]


end

end Agafonov.Closing.Holzer2
