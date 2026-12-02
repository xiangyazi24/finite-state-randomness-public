import Agafonov.Algthermo.StorageAlternatives
import Agafonov.Algthermo.PushdownSlices

/-!
# Height geometry of finite-turn pushdown computations

A natural-valued height trajectory without late up-then-down turns is
eventually nondecreasing. For a fully defined pushdown run this applies at
machine time, including silent transitions. A block whose stack never falls
below its starting height has a consumed segment of length at most one.

These geometric statements are independent of the separate entropy and
dimension estimates.
-/

namespace Agafonov.Algthermo.Storage

/-- After the last up-then-down turn, the height of a natural-valued
trajectory is eventually nondecreasing. Choose a least tail height; any
subsequent drop would have to follow a rise above that value. -/
private theorem eventually_nondecreasing_of_no_turn
    (a : ℕ → ℕ) (T : ℕ)
    (hno : ∀ t ≥ T, ¬ ∃ u h₀ h h' : ℕ,
      u < t ∧ a u = h₀ ∧ h₀ < h ∧
      (∀ j, u < j → j ≤ t → a j = h) ∧
      a (t + 1) = h' ∧ h' < h) :
    ∃ U, T ≤ U ∧ ∀ t ≥ U, a t ≤ a (t + 1) := by
  classical
  let values : Set ℕ := {m | ∃ t, T ≤ t ∧ a t = m}
  have hvalues : values.Nonempty := by
    refine ⟨a T, ?_⟩
    exact ⟨T, le_rfl, rfl⟩
  let m : ℕ := sInf values
  have hmem : m ∈ values := Nat.sInf_mem hvalues
  change ∃ U, T ≤ U ∧ a U = m at hmem
  obtain ⟨U, hTU, hUm⟩ := hmem
  have hlower : ∀ t ≥ T, m ≤ a t := by
    intro t ht
    exact Nat.sInf_le (show a t ∈ values from ⟨t, ht, rfl⟩)
  have hinv : ∀ n : ℕ,
      (a (U + n) = m ∨
        ∃ v, v < U + n ∧ a v < a (U + n) ∧
          ∀ j, v < j → j ≤ U + n → a j = a (U + n)) ∧
      a (U + n) ≤ a (U + n + 1) := by
    intro n
    induction n with
    | zero =>
        constructor
        · left
          simpa using hUm
        · have hstep : a U ≤ a (U + 1) := by
            rw [hUm]
            exact hlower (U + 1) (by omega)
          simpa using hstep
    | succ n ih =>
        change
          (a (U + n + 1) = m ∨
            ∃ v, v < U + n + 1 ∧ a v < a (U + n + 1) ∧
              ∀ j, v < j → j ≤ U + n + 1 →
                a j = a (U + n + 1)) ∧
          a (U + n + 1) ≤ a (U + n + 2)
        obtain ⟨hshape, hstep⟩ := ih
        have hshapeNext :
            a (U + n + 1) = m ∨
              ∃ v, v < U + n + 1 ∧ a v < a (U + n + 1) ∧
                ∀ j, v < j → j ≤ U + n + 1 →
                  a j = a (U + n + 1) := by
          by_cases heq : a (U + n + 1) = a (U + n)
          · rcases hshape with hmin | ⟨v, hv, hsmall, hflat⟩
            · exact Or.inl (heq.trans hmin)
            · right
              refine ⟨v, by omega, ?_, ?_⟩
              · calc
                  a v < a (U + n) := hsmall
                  _ = a (U + n + 1) := heq.symm
              · intro j hj hjle
                by_cases hjlast : j = U + n + 1
                · subst j
                  rfl
                · have hjprev : j ≤ U + n := by omega
                  calc
                    a j = a (U + n) := hflat j hj hjprev
                    _ = a (U + n + 1) := heq.symm
          · right
            have hup : a (U + n) < a (U + n + 1) := by omega
            refine ⟨U + n, by omega, hup, ?_⟩
            intro j hj hjle
            have hjlast : j = U + n + 1 := by omega
            subst j
            rfl
        constructor
        · exact hshapeNext
        · rcases hshapeNext with hmin | ⟨v, hv, hsmall, hflat⟩
          · rw [hmin]
            exact hlower (U + n + 2) (by omega)
          · apply Nat.le_of_not_gt
            intro hdown
            have hturn :
                ∃ u h₀ h h' : ℕ, u < U + n + 1 ∧
                  a u = h₀ ∧ h₀ < h ∧
                  (∀ j, u < j → j ≤ U + n + 1 → a j = h) ∧
                  a (U + n + 2) = h' ∧ h' < h :=
              ⟨v, a v, a (U + n + 1), a (U + n + 2),
                hv, rfl, hsmall, hflat, rfl, hdown⟩
            exact (hno (U + n + 1) (by omega)) hturn
  refine ⟨U, hTU, ?_⟩
  intro t ht
  have heq : U + (t - U) = t := Nat.add_sub_of_le ht
  simpa only [heq] using (hinv (t - U)).2

/-- A finite-turn pushdown computation which is defined at every machine
time eventually has nondecreasing stack height. -/
theorem height_eventually_nondecreasing_of_finiteTurns
    (M : Pushdown) (x : Tape)
    (hdefined : ∀ t, ∃ h, M.height x t = some h)
    (hfinite : finiteTurns M x) :
    ∃ U, ∀ t ≥ U, ∃ h h' : ℕ,
      M.height x t = some h ∧
      M.height x (t + 1) = some h' ∧ h ≤ h' := by
  let a : ℕ → ℕ := fun t => (M.height x t).getD 0
  have hsome (t : ℕ) : M.height x t = some (a t) := by
    obtain ⟨h, hh⟩ := hdefined t
    simp [a, hh]
  obtain ⟨T, hT⟩ := hfinite
  have hno : ∀ t ≥ T, ¬ ∃ u h₀ h h' : ℕ,
      u < t ∧ a u = h₀ ∧ h₀ < h ∧
      (∀ j, u < j → j ≤ t → a j = h) ∧
      a (t + 1) = h' ∧ h' < h := by
    intro t ht hturn
    obtain ⟨u, h₀, h, h', hu, hprev, hrise, hflat, hnext, hfall⟩ := hturn
    apply hT t ht
    refine ⟨u, h₀, h, h', hu, ?_, hrise, ?_, ?_, hfall⟩
    · calc
        M.height x u = some (a u) := hsome u
        _ = some h₀ := congrArg some hprev
    · intro j hj hjle
      calc
        M.height x j = some (a j) := hsome j
        _ = some h := congrArg some (hflat j hj hjle)
    · calc
        M.height x (t + 1) = some (a (t + 1)) := hsome (t + 1)
        _ = some h' := congrArg some hnext
  obtain ⟨U, _hTU, hmono⟩ :=
    eventually_nondecreasing_of_no_turn a T hno
  refine ⟨U, ?_⟩
  intro t ht
  exact ⟨a t, a (t + 1), hsome t, hsome (t + 1), hmono t ht⟩

/-- Eventual nondecrease of defined adjacent heights excludes every late turn. -/
theorem finiteTurns_of_eventual_height_nondecrease
    (M : Pushdown) (x : Tape)
    (hmono : ∃ U, ∀ t ≥ U, ∃ h h' : ℕ,
      M.height x t = some h ∧
      M.height x (t + 1) = some h' ∧ h ≤ h') :
    finiteTurns M x := by
  obtain ⟨U, hU⟩ := hmono
  refine ⟨U, ?_⟩
  intro t ht hturn
  obtain ⟨u, _h₀, h, h', hu, _hprev, _hrise, hflat, hnext, hfall⟩ :=
    hturn
  obtain ⟨a, b, ha, hb, hab⟩ := hU t ht
  have hae : a = h :=
    Option.some.inj (ha.symm.trans (hflat t hu le_rfl))
  have hbe : b = h' :=
    Option.some.inj (hb.symm.trans hnext)
  omega

/-- Folding minima over values all above the initial value leaves that
initial value unchanged. -/
private theorem foldl_min_of_lower_bound (a : ℕ) :
    ∀ l : List ℕ, (∀ v ∈ l, a ≤ v) → l.foldl min a = a := by
  intro l
  induction l with
  | nil =>
      intro _
      rfl
  | cons v vs ih =>
      intro h
      have hv : a ≤ v := h v (by simp)
      have hvs : ∀ w ∈ vs, a ≤ w := by
        intro w hw
        exact h w (by simp [hw])
      change vs.foldl min (min a v) = a
      rw [min_eq_left hv]
      exact ih hvs

/-- If every height visited during a block is at least its starting height,
the block minimum is attained at the start. -/
theorem minHeight_eq_start_of_block_lower_bound
    (G : PushdownGambler) (w : Word) (k i : ℕ)
    (hbound : ∀ t ∈ blockTimes G w k i,
      (stackAt G w (snapshotClock G w (i * k))).length ≤
        (stackAt G w t).length) :
    minHeight G w k i =
      (stackAt G w (snapshotClock G w (i * k))).length := by
  unfold minHeight
  apply foldl_min_of_lower_bound
  intro n hn
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hn
  exact hbound t ht

/-- When a block minimum equals its starting height, the consumed segment
has at most one cell regardless of the earlier stack contents. -/
theorem consumedSegment_length_le_one_of_minHeight
    (G : PushdownGambler) (w : Word) (k i : ℕ)
    (hmin : minHeight G w k i =
      (stackAt G w (snapshotClock G w (i * k))).length) :
    (consumedSegment G w k i).length ≤ 1 := by
  unfold consumedSegment
  rw [hmin]
  simp only [List.length_drop]
  omega

/-- A lower bound throughout the block implies a one-cell bound for the
consumed segment. -/
theorem consumedSegment_length_le_one_of_block_lower_bound
    (G : PushdownGambler) (w : Word) (k i : ℕ)
    (hbound : ∀ t ∈ blockTimes G w k i,
      (stackAt G w (snapshotClock G w (i * k))).length ≤
        (stackAt G w t).length) :
    (consumedSegment G w k i).length ≤ 1 :=
  consumedSegment_length_le_one_of_minHeight G w k i
    (minHeight_eq_start_of_block_lower_bound G w k i hbound)

end Agafonov.Algthermo.Storage

#print axioms Agafonov.Algthermo.Storage.height_eventually_nondecreasing_of_finiteTurns
#print axioms Agafonov.Algthermo.Storage.finiteTurns_of_eventual_height_nondecrease
#print axioms Agafonov.Algthermo.Storage.minHeight_eq_start_of_block_lower_bound
#print axioms Agafonov.Algthermo.Storage.consumedSegment_length_le_one_of_minHeight
#print axioms Agafonov.Algthermo.Storage.consumedSegment_length_le_one_of_block_lower_bound
