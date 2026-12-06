module
public import Agafonov.Algthermo.PushdownBlockEntropy
@[expose] public section

/-! Extremal times at which a block visits or crosses a prescribed stack height. -/

namespace Agafonov.Algthermo.Storage
noncomputable section

private theorem rangeTimes_pairwise (s n : ℕ) :
    (List.range' s n).Pairwise (· ≤ ·) := by
  induction n generalizing s with
  | zero => simp
  | succ n ih =>
      rw [List.range'_succ, List.pairwise_cons]
      refine ⟨?_, ih (s+1)⟩
      intro a ha
      obtain ⟨i, _, hi⟩ := List.mem_range'.mp ha
      omega

private theorem mem_le_lastD {l : List ℕ} (h : l.Pairwise (· ≤ ·))
    {x : ℕ} (hx : x ∈ l) (d : ℕ) : x ≤ l.getLastD d := by
  induction l generalizing d with
  | nil => simp at hx
  | cons a tail ih =>
      rw [List.pairwise_cons] at h
      rw [List.getLastD_cons]
      rcases List.mem_cons.mp hx with heq | htail
      · subst x
        cases ht : tail.getLast? with
        | none => simp [List.getLastD_eq_getLast?, ht]
        | some t =>
            simpa [List.getLastD_eq_getLast?, ht] using
              h.1 t (List.mem_of_getLast? ht)
      · exact ih h.2 htail a

private theorem foldMin_source (l : List ℕ) (s : ℕ) :
    l.foldl min s ∈ s :: l := by
  induction l generalizing s with
  | nil => simp
  | cons a l ih =>
      simp only [List.foldl_cons]
      rcases List.mem_cons.mp (ih (min s a)) with eq | mem
      · rcases Nat.le_total s a with h | h
        · exact List.mem_cons.mpr (Or.inl (eq.trans (Nat.min_eq_left h)))
        · exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl (eq.trans (Nat.min_eq_right h)))))
      · exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr mem)))

theorem block_time_mem_iff (G : PushdownGambler) (w : Word) (k j t : ℕ) :
    t ∈ blockTimes G w k j ↔
      snapshotClock G w (j*k) ≤ t ∧ t ≤ snapshotClock G w ((j+1)*k) := by
  unfold blockTimes
  constructor
  · intro ht
    obtain ⟨i, hi, eq⟩ := List.mem_range'.mp ht
    omega
  · rintro ⟨hs, he⟩
    apply List.mem_range'.mpr
    exact ⟨t - snapshotClock G w (j*k), by omega, by omega⟩

theorem block_minHeight_attained (G : PushdownGambler) (w : Word) (k j : ℕ)
    (hs : snapshotClock G w (j*k) ≤ snapshotClock G w ((j+1)*k)) :
    ∃ t ∈ blockTimes G w k j, minHeight G w k j = (stackAt G w t).length := by
  unfold minHeight
  rcases List.mem_cons.mp (foldMin_source _ _) with eq | member
  · exact ⟨snapshotClock G w (j*k), (block_time_mem_iff G w k j _).mpr ⟨le_rfl, hs⟩,eq⟩
  · obtain ⟨t, ht, eq⟩ := List.mem_map.mp member
    exact ⟨t,ht,eq.symm⟩

private def lowTimes (G : PushdownGambler) (w : Word) (k j p : ℕ) : List ℕ :=
  (blockTimes G w k j).filter (fun t => decide ((stackAt G w t).length ≤ p))

private theorem lowTimes_pairwise (G : PushdownGambler) (w : Word) (k j p : ℕ) :
    (lowTimes G w k j p).Pairwise (· ≤ ·) := by
  apply List.Pairwise.filter
  unfold blockTimes
  apply rangeTimes_pairwise

theorem le_lastVisit_of_mem (G : PushdownGambler) (w : Word) (k j p u : ℕ)
    (hu : u ∈ blockTimes G w k j) (hp : (stackAt G w u).length ≤ p) :
    u ≤ lastVisit G w k j p := by
  have hmem : u ∈ lowTimes G w k j p := by simp [lowTimes, hu, hp]
  simpa [lastVisit, lowTimes, List.getLastD_eq_getLast?] using
    mem_le_lastD (lowTimes_pairwise G w k j p) hmem 0

theorem lastVisit_mono (G : PushdownGambler) (w : Word) (k j : ℕ) :
    Monotone (lastVisit G w k j) := by
  intro p z hpz
  cases h : (lowTimes G w k j p).getLast? with
  | none =>
      change (lowTimes G w k j p).getLast?.getD 0 ≤ lastVisit G w k j z
      simp [h]
  | some t =>
      have hmem := List.mem_of_getLast? h
      have ht : t ∈ blockTimes G w k j ∧ (stackAt G w t).length ≤ p := by
        simpa [lowTimes] using hmem
      have heq : lastVisit G w k j p = t := by
        change (lowTimes G w k j p).getLast?.getD 0 = t
        simp [h]
      rw [heq]
      exact le_lastVisit_of_mem G w k j z t ht.1 (ht.2.trans hpz)

theorem lastVisit_spec (G : PushdownGambler) (w : Word) (k j p : ℕ)
    (hd : G.toPushdown.control.Defined G.timing w)
    (hblock : (j+1)*k ≤ w.length) (hp : minHeight G w k j ≤ p) :
    let s := snapshotClock G w (j*k)
    let e := snapshotClock G w ((j+1)*k)
    let t := lastVisit G w k j p
    s ≤ t ∧ t ≤ e ∧ (stackAt G w t).length ≤ p ∧
      ∀ u, t < u → u ≤ e → p < (stackAt G w u).length := by
  dsimp only
  have hse := snapshotClock_mono_of_defined G w hd
    (Nat.mul_le_mul_right k (Nat.le_succ j)) hblock
  obtain ⟨a, ha, ea⟩ := block_minHeight_attained G w k j hse
  have amem : a ∈ lowTimes G w k j p := by
    simp [lowTimes, ha, ← ea, hp]
  have hne : lowTimes G w k j p ≠ [] := List.ne_nil_of_mem amem
  have hv : lastVisit G w k j p ∈ lowTimes G w k j p := by
    change (lowTimes G w k j p).getLast?.getD 0 ∈ lowTimes G w k j p
    rw [List.getLast?_eq_some_getLast hne]
    exact List.getLast_mem hne
  have hdata : lastVisit G w k j p ∈ blockTimes G w k j ∧
      (stackAt G w (lastVisit G w k j p)).length ≤ p := by
    simpa [lowTimes] using hv
  obtain ⟨hts, hte⟩ := (block_time_mem_iff G w k j _).mp hdata.1
  refine ⟨hts, hte, hdata.2, ?_⟩
  intro u htu hue
  apply Nat.lt_of_not_ge
  intro hlow
  have hu := (block_time_mem_iff G w k j u).mpr ⟨hts.trans htu.le, hue⟩
  exact (Nat.not_le_of_lt htu) (le_lastVisit_of_mem G w k j p u hu hlow)

/-- A time comparison inside the defined trace gives the same order on
the corresponding read ranks. -/
theorem cursorAt_mono_before (G : PushdownGambler) (w : Word)
    {t u e : ℕ} (htu : t ≤ u) (hue : u ≤ e)
    (he : ∃ c r, G.toPushdown.control.trace w e = some (c,r)) :
    cursorAt G w t ≤ cursorAt G w u := by
  obtain ⟨c, r, hc⟩ := he
  obtain ⟨a, ra, ha⟩ :=
    G.toPushdown.control.trace_exists_before w (htu.trans hue) hc
  obtain ⟨b, rb, hb⟩ :=
    G.toPushdown.control.trace_exists_before w hue hc
  simpa [cursorAt, ha, hb] using
    (G.toPushdown.control.trace_rank_order w htu ha hb)

/-- There is at most one paid read in one physical transition. -/
theorem cursorAt_succ_le_before (G : PushdownGambler) (w : Word)
    {t e : ℕ} (ht : t+1 ≤ e)
    (he : ∃ c r, G.toPushdown.control.trace w e = some (c,r)) :
    cursorAt G w (t+1) ≤ cursorAt G w t + 1 := by
  obtain ⟨c, r, hc⟩ := he
  obtain ⟨a, ra, ha⟩ :=
    G.toPushdown.control.trace_exists_before w ((Nat.le_succ t).trans ht) hc
  obtain ⟨b, rb, hb⟩ :=
    G.toPushdown.control.trace_exists_before w ht hc
  rcases G.toPushdown.control.trace_adjacent_cases w t a b ra rb ha hb with h | h
  · simp [cursorAt, ha, hb, h.2.2]
  · obtain ⟨_, _, _, _, hh⟩ := h
    simp [cursorAt, ha, hb, hh]

/-- A one-step overlap in physical time cannot double-charge a read
when the later interval omits its first read. -/
theorem paidRanks_disjoint_of_end_le_succ (G : PushdownGambler) (w : Word)
    {a b c d e : ℕ} (hab : b ≤ c+1) (hbe : b ≤ e) (hce : c ≤ e)
    (he : ∃ z r, G.toPushdown.control.trace w e = some (z,r)) :
    Disjoint (Finset.Ico (cursorAt G w a + 1) (cursorAt G w b))
      (Finset.Ico (cursorAt G w c + 1) (cursorAt G w d)) := by
  apply Finset.disjoint_left.mpr
  intro i hi hj
  have hlt := (Finset.mem_Ico.mp hi).2
  have hge := (Finset.mem_Ico.mp hj).1
  have ht : cursorAt G w b ≤ cursorAt G w c+1 := by
    by_cases h : c+1 ≤ e
    · exact (cursorAt_mono_before G w hab h he).trans
        (cursorAt_succ_le_before G w h he)
    · have hbc : b ≤ c := by omega
      exact (cursorAt_mono_before G w hbc hce he).trans (Nat.le_succ _ )
  omega

end
end Agafonov.Algthermo.Storage
