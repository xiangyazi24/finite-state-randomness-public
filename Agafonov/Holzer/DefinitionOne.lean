import Agafonov.Holzer.Trajectory

/-!
# Definition 1: the function formulation of P and F

Holzer (2002), Definition 1.  A reach relation has equal positions across words of a common
length exactly when a single function of the length, the time and the head index supplies
them.  Both P and F are instances.
-/

namespace Agafonov.Holzer

/-- Equal positions across words of equal length is the same as a position schedule. -/
theorem holzerHasSchedule_iff {α : Type} {k q : ℕ}
    (R : (w : List α) → ℕ → HolzerConfig k q w.length → Prop) :
    (∀ (w v : List α), w.length = v.length →
      ∀ (t : ℕ) (c : HolzerConfig k q w.length) (d : HolzerConfig k q v.length),
        R w t c → R v t d → HolzerPositions c = HolzerPositions d) ↔
      HolzerHasSchedule R := by
  classical
  constructor
  · intro h
    refine ⟨fun n t => if hx : ∃ (w : List α) (c : HolzerConfig k q w.length),
      w.length = n ∧ R w t c then HolzerPositions hx.choose_spec.choose else fun _ => 0, ?_⟩
    intro w t c hc
    have hx : ∃ (w' : List α) (c' : HolzerConfig k q w'.length),
        w'.length = w.length ∧ R w' t c' := ⟨w, c, rfl, hc⟩
    dsimp only
    rw [dif_pos hx]
    obtain ⟨hl, hr⟩ := hx.choose_spec.choose_spec
    exact h w hx.choose hl.symm t c _ hc hr
  · rintro ⟨f, hf⟩ w v hlen t c d hc hd
    exact (hf w t c hc).trans ((congrArg (fun n => f n t) hlen).trans (hf v t d hd).symm)

/-- Holzer, Definition 1: P and F are the existence of a position schedule. -/
theorem holzerDefinitionOne_holds : HolzerDefinitionOneStatement :=
  fun _ _ _ _ _ _ _ => ⟨holzerHasSchedule_iff _, holzerHasSchedule_iff _⟩

#print axioms Agafonov.Holzer.holzerDefinitionOne_holds

end Agafonov.Holzer
