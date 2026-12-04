import Agafonov.Algthermo.FiniteTurnControl
import Agafonov.Algthermo.PushdownSlices

/-! A linear trace clock for controls with a uniform bound on intervals
that do not consume input, for either snapshot convention. -/

namespace Agafonov.Algthermo.Storage

/-- Find the first physical cut with the prescribed read rank. -/
private theorem Control.trace_rank_entry {C : Type} (M : Control C) (w : Word)
    {t r : ℕ} {c : C} (h : M.trace w t = some (c, r)) :
    ∃ j ≤ t, ∃ d : C, M.trace w j = some (d, r) ∧
      (j = 0 ∨ ∃ e : C, M.trace w (j - 1) = some (e, r - 1) ∧ 0 < r) := by
  induction t generalizing r c with
  | zero => exact ⟨0, le_rfl, c, h, Or.inl rfl⟩
  | succ t ih =>
    obtain ⟨e, u, he⟩ := M.trace_exists_before w (Nat.le_succ t) h
    rcases M.trace_adjacent_cases w t e c u r he h with hs | hr
    · obtain ⟨j, hj, d, hd, H⟩ := ih (hs.2.2 ▸ he)
      exact ⟨j, hj.trans (Nat.le_succ t), d, hd, H⟩
    · obtain ⟨_, b, hb, ha, hu⟩ := hr
      refine ⟨t + 1, le_rfl, c, h, Or.inr ⟨e, ?_, ?_⟩⟩
      · simpa [hu] using he
      · omega

theorem Control.bounded_trace_clock {C : Type} (M : Control C)
    {d : ℕ} (hb : M.Bounded d) (w : Word) {t r : ℕ} {c : C}
    (h : M.trace w t = some (c, r)) : t ≤ (d + 1) * r + d := by
  induction t using Nat.strong_induction_on generalizing c r with
  | h t ih =>
    obtain ⟨j, hj, e, he, hentry⟩ := M.trace_rank_entry w h
    have htail : t - j ≤ d := by
      apply hb w j (t - j) e c r he
      rwa [Nat.add_sub_of_le hj]
    rcases hentry with rfl | ⟨z, hz, hp⟩
    · calc
        t ≤ d := by simpa using htail
        _ ≤ (d + 1) * r + d := Nat.le_add_left _ _
    · have hjp : 0 < j := by
        by_contra H
        have H' : j = 0 := by omega
        subst j
        have hr : 0 = r := by simpa [Control.trace] using congrArg (Option.map Prod.snd) he
        omega
      have hprev := ih (j - 1) (by omega) hz
      have H : (d + 1) * r = (d + 1) * (r - 1) + (d + 1) := by
        conv_lhs =>
          rw [show r = (r - 1) + 1 by omega, Nat.mul_succ]
      omega

theorem snapshotClock_le_of_bounded (G : PushdownGambler) {d : ℕ}
    (hb : G.toPushdown.control.Bounded d) (w : Word)
    (hd : G.toPushdown.control.Defined G.timing w) :
    snapshotClock G w w.length ≤ (d + 1) * (w.length + 1) := by
  obtain ⟨c, hc⟩ := snapshotClock_trace G w w.length le_rfl hd
  have h := G.toPushdown.control.bounded_trace_clock hb w hc
  rw [Nat.mul_succ]
  omega

end Agafonov.Algthermo.Storage

#print axioms Agafonov.Algthermo.Storage.Control.bounded_trace_clock
#print axioms Agafonov.Algthermo.Storage.snapshotClock_le_of_bounded
