module
public import Agafonov.Algthermo.PushdownBlockEntropy
@[expose] public section

/-! A block preserves every cell strictly below its entire height trajectory. -/

namespace Agafonov.Algthermo.Storage

theorem snapshotClock_zero (G : PushdownGambler) (w : Word) :
    snapshotClock G w 0 = 0 := by
  have ht := G.toPushdown.control.time_eq_first_candidate G.timing w 0 0
    ⟨G.start, rfl, G.start_late⟩ (fun _ _ => Nat.zero_le _)
  simp [snapshotClock, ht]

private theorem advance_preserves_bottom (M : Pushdown) (c d : M.Config)
    (e : Option Bit) (p : ℕ) (hp : p ≤ c.tail.length)
    (h : M.control.advance c e = some d) :
    (c.top :: c.tail).reverse.take p = (d.top :: d.tail).reverse.take p := by
  cases hw : M.table c.state c.top e with
  | none => simp [Pushdown.control, hw] at h
  | some out =>
      obtain ⟨q, l⟩ := out
      cases he : l ++ c.tail with
      | nil => simp [Pushdown.control, hw, he] at h
      | cons a tail =>
          have hd : (⟨q, a, tail⟩ : M.Config) = d := by
            simpa [Pushdown.control, hw, he] using h
          subst d
          change (c.top :: c.tail).reverse.take p = (a :: tail).reverse.take p
          rw [← he, List.reverse_cons, List.reverse_append]
          have hpr : p ≤ c.tail.reverse.length := by simpa using hp
          rw [List.take_append_of_le_length hpr, List.take_append_of_le_length hpr]

private theorem stack_cells_preserved_step (G : PushdownGambler) (w : Word)
    (s p : ℕ) (hbelow : p < (stackAt G w s).length)
    {d : G.toPushdown.Config} {r : ℕ}
    (he : G.toPushdown.control.trace w (s+1) = some (d,r)) :
    (stackAt G w s).take p = (stackAt G w (s+1)).take p := by
  obtain ⟨a, u, ha⟩ :=
    G.toPushdown.control.trace_exists_before w (Nat.le_succ s) he
  have hp : p ≤ a.tail.length := by
    have : p < a.tail.length + 1 := by simpa [stackAt, ha] using hbelow
    omega
  simp only [stackAt, ha, he]
  rcases G.toPushdown.control.trace_adjacent_cases w s a d u r ha he with h | h
  · exact advance_preserves_bottom G.toPushdown a d none p hp h.2.1
  · obtain ⟨_, b, _, hab, _⟩ := h
    exact advance_preserves_bottom G.toPushdown a d (some b) p hp hab

theorem stack_cells_preserved (G : PushdownGambler) (w : Word) (s e p : ℕ)
    (hse : s ≤ e)
    (he : ∃ c r, G.toPushdown.control.trace w e = some (c,r))
    (hlow : ∀ t, s ≤ t → t ≤ e → p < (stackAt G w t).length) :
    (stackAt G w s).take p = (stackAt G w e).take p := by
  induction e with
  | zero =>
      have : s = 0 := by omega
      subst s
      rfl
  | succ e ih =>
      by_cases hs : s = e+1
      · subst s
        rfl
      · have hse' : s ≤ e := by omega
        obtain ⟨d,r,hr⟩ := he
        have he' := G.toPushdown.control.trace_exists_before w (Nat.le_succ e) hr
        have hlow' : ∀ t, s ≤ t → t ≤ e → p < (stackAt G w t).length :=
          fun t ht ht' => hlow t ht (ht'.trans (Nat.le_succ e))
        exact (ih hse' he' hlow').trans
          (stack_cells_preserved_step G w e p (hlow' e hse' le_rfl) hr)

end Agafonov.Algthermo.Storage
