module
public import Agafonov.Holzer.Trajectory
@[expose] public section

/-!
# The tally reference at defined times

Holzer (2002), Theorem 8. A deterministic one-head machine can have
a common position at every jointly defined time while its constant
zero reference stops before a live computation of equal input length.
-/

namespace Agafonov.Closing.Holzer

open Agafonov.Holzer

private def rightStep : HolzerAction 1 1 := (0, fun _ => .right)

private def advanceOnOne : HolzerMachine Bool 1 1 :=
  ⟨0, ∅, fun _ v => if v 0 = .letter true then {rightStep} else ∅⟩

private theorem step_motion (w : List Bool) (t : ℕ)
    {c d : HolzerConfig 1 1 w.length}
    (h : HolzerStep (HolzerUniformExecution advanceOnOne) w t c d) :
    HolzerObserve w c 0 = .letter true ∧
      ∀ i, HolzerPositions d i = HolzerPositions c i + 1 := by
  obtain ⟨u, δ, hδ, hmem, _, hpos⟩ := h
  have he : δ = advanceOnOne.instruction := Option.some.inj hδ.symm
  subst δ
  change u ∈ (if HolzerObserve w c 0 = .letter true then {rightStep} else ∅) ∧ _ at hmem
  by_cases hb : HolzerObserve w c 0 = .letter true
  · have hu : u = rightStep := by simpa only [hb, ite_eq_left, Finset.mem_singleton] using hmem.1
    subst u
    exact ⟨hb, fun i => by
      have hi := hpos i
      change ((d.pos i).val : ℤ) = (c.pos i).val + 1 at hi
      change (d.pos i).val = (c.pos i).val + 1
      omega⟩
  · simp [hb] at hmem

private theorem run_position (w : List Bool) (t : ℕ) (c : HolzerConfig 1 1 w.length)
    (h : HolzerRun (HolzerUniformExecution advanceOnOne) w t c) (i : Fin 1) :
    HolzerPositions c i = t + 1 := by
  induction t generalizing c with
  | zero =>
    change c = HolzerInitial advanceOnOne.start at h
    subst c
    rfl
  | succ t ih =>
    obtain ⟨d, hd, hs⟩ := h
    rw [(step_motion w t hs).2 i, ih d hd]

private theorem advance_det : HolzerDeterministic advanceOnOne.instruction := by
  intro s v a b ha hb
  by_cases h : v 0 = .letter true
  · have he (u) (hu : u ∈ advanceOnOne.instruction s v) : u = rightStep := by
      simpa [advanceOnOne, h] using hu
    exact (he a ha.1).trans (he b hb.1).symm
  · have hf := ha.1
    simp [advanceOnOne, h] at hf

private theorem advance_live :
    ∃ c, HolzerRun (HolzerUniformExecution advanceOnOne) [true] 1 c := by
  let c : HolzerConfig 1 1 ([true] : List Bool).length := ⟨0, fun _ => 2⟩
  let start : HolzerConfig 1 1 ([true] : List Bool).length := HolzerInitial 0
  refine ⟨c, start, rfl, rightStep, advanceOnOne.instruction, rfl, ?_, rfl, ?_⟩
  · have hv : ∀ i : Fin 1, HolzerObserve [true] (HolzerInitial 0 : HolzerConfig 1 1 1) i =
        .letter true := fun _ => rfl
    refine ⟨?_, fun i => ?_⟩
    · change rightStep ∈ (if HolzerObserve [true] start 0 = .letter true then
        {rightStep} else ∅)
      have ht : HolzerObserve [true] start 0 = .letter true := rfl
      rw [ite_eq_left ht]
      exact Finset.mem_singleton_self _
    · rw [hv i]
      constructor <;> intro h <;> cases h
  · intro i
    rfl

/-- Defined-time independence does not make the zero reference
live at every realized time (Holzer, Theorem 8, converse proof). -/
theorem definedTime_zeroReference_shortfall :
    ∃ M : HolzerMachine Bool 1 1,
      HolzerDeterministic M.instruction ∧
      HolzerP (HolzerUniformExecution M) ∧
      (∃ c, HolzerRun (HolzerUniformExecution M) [true] 1 c) ∧
      ∀ d, ¬ HolzerRun (HolzerUniformExecution M) [false] 1 d := by
  refine ⟨advanceOnOne, advance_det, ?_, advance_live, ?_⟩
  · intro w v _ t c d hc hd
    funext i
    rw [run_position w t c hc i, run_position v t d hd i]
  · rintro d ⟨c, hc, hs⟩
    change c = HolzerInitial advanceOnOne.start at hc
    subst c
    have h := (step_motion [false] 0 hs).1
    change HolzerTapeSym.letter false = .letter true at h
    cases h


end Agafonov.Closing.Holzer
