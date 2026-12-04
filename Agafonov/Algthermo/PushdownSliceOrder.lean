import Agafonov.Algthermo.PushdownBlockEntropy
import Mathlib.Data.List.Pairwise
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-! Orders on stack positions consumed from a common residue, and the
corresponding order of the last visits to their heights. -/

namespace Agafonov.Algthermo.Storage

open scoped BigOperators

private theorem owner_le_index (G : PushdownGambler) (w : Word) (k i p : ℕ) :
    owner G w k i p ≤ i := by
  induction i with
  | zero => simp [owner]
  | succ i ih =>
      rw [owner]
      split
      · exact ih.trans (Nat.le_succ i)
      · exact le_rfl

private theorem later_owner_of_consumed (G : PushdownGambler)
    (w : Word) (k i j p : ℕ) (hj : j ≤ i) (hp : minHeight G w k i ≤ p)
    (d : ℕ) : j < owner G w k (i + 1 + d) p := by
  induction d with
  | zero =>
      rw [Nat.add_zero, owner, if_neg (Nat.not_lt.mpr hp)]
      exact Nat.lt_succ_of_le hj
  | succ d ih =>
      rw [Nat.add_succ, owner]
      split
      · exact ih
      · exact lt_of_le_of_lt hj (by omega)

/-- A later slice of the same residue lies strictly below the earlier
block's minimum, not just disjointly from its already consumed cells. -/
theorem slice_positions_later_below (G : PushdownGambler) (w : Word)
    (k i i' j p q : ℕ) (hlt : i < i')
    (hp : p ∈ slicePositions G w k i j)
    (hq : q ∈ slicePositions G w k i' j) :
    q < minHeight G w k i ∧ minHeight G w k i ≤ p := by
  have H := List.mem_filter.mp hp
  have J := List.mem_filter.mp hq
  have hpi : owner G w k i p = j := of_decide_eq_true H.2
  have hqi : owner G w k i' q = j := of_decide_eq_true J.2
  have hj : j ≤ i := hpi ▸ owner_le_index G w k i p
  obtain ⟨s, _, E⟩ := List.mem_range'.mp H.1
  refine ⟨?_, by omega⟩
  apply Nat.lt_of_not_ge
  intro hqmin
  have hindex : i' = i + 1 + (i' - (i+1)) := by omega
  have howner := later_owner_of_consumed G w k i j q hj hqmin (i' - (i+1))
  rw [← hindex, hqi] at howner
  exact (lt_irrefl _ howner)

/-- A last-visit clock is bounded by any ceiling shared by the times in its block. -/
theorem lastVisit_le_of_blockTimes (G : PushdownGambler) (w : Word)
    (k i p a : ℕ) (h : ∀ t ∈ blockTimes G w k i, t ≤ a) :
    lastVisit G w k i p ≤ a := by
  unfold lastVisit
  cases ht : (List.filter (fun t => decide ((stackAt G w t).length ≤ p)) (blockTimes G w k i)).getLast? with
  | some t =>
    change t ≤ a
    exact h t (List.mem_filter.mp (List.mem_of_getLast? ht)).1
  | none => exact Nat.zero_le _

/-- Enlarging a height threshold can only advance the last visit. -/
theorem lastVisit_mono_height (G : PushdownGambler) (w : Word) (k i : ℕ) :
    Monotone (lastVisit G w k i) := by
  intro a b hab
  let A := (blockTimes G w k i).filter (fun t => decide ((stackAt G w t).length ≤ a))
  let B := (blockTimes G w k i).filter (fun t => decide ((stackAt G w t).length ≤ b))
  change A.getLast?.getD 0 ≤ B.getLast?.getD 0
  cases hA : A.getLast? with
  | none => exact Nat.zero_le _
  | some x =>
      have hx : x ∈ A := List.mem_of_getLast? hA
      have hxA := List.mem_filter.mp hx
      have hxB : x ∈ B := List.mem_filter.mpr
        ⟨hxA.1, decide_eq_true ((of_decide_eq_true hxA.2).trans hab)⟩
      have hBn : B ≠ [] := List.ne_nil_of_mem hxB
      have hsort : B.Pairwise (· ≤ ·) := by
        apply List.Pairwise.filter
        unfold blockTimes
        exact List.pairwise_le_range'
      rw [List.getLast?_eq_some_getLast hBn]
      exact hsort.rel_getLast hxB


/-- The least block height is witnessed at a time in the block. -/
theorem exists_blockTime_height_le (G : PushdownGambler) (w : Word)
    (k i p : ℕ) (hclock : snapshotClock G w (i*k) ≤ snapshotClock G w ((i+1)*k))
    (hp : minHeight G w k i ≤ p) :
    ∃ t ∈ blockTimes G w k i, (stackAt G w t).length ≤ p := by
  have hs : snapshotClock G w (i*k) ∈ blockTimes G w k i := by
    unfold blockTimes
    exact List.mem_range'.mpr ⟨0, by omega, by simp⟩
  by_cases hs' : (stackAt G w (snapshotClock G w (i*k))).length ≤ p
  · exact ⟨_, hs, hs'⟩
  · have hfold : ∀ (l : List ℕ) (a : ℕ), p < a → (∀ b ∈ l, p < b) →
        p < l.foldl min a := by
        intro l
        induction l with
        | nil => intro _ h _; exact h
        | cons b l ih =>
            intro a ha hb
            change p < l.foldl min (min a b)
            apply ih
            · exact lt_min ha (hb b (by simp))
            · intro c hc
              exact hb c (by simp [hc])
    by_cases H : ∃ t ∈ blockTimes G w k i, (stackAt G w t).length ≤ p
    · exact H
    · have hf : p < minHeight G w k i := by
        unfold minHeight
        apply hfold _ _ (Nat.lt_of_not_ge hs')
        intro b hb
        obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hb
        exact Nat.lt_of_not_ge (fun h => H ⟨t, ht, h⟩)
      exact False.elim ((Nat.not_lt_of_ge hp) hf)

/-- When its height threshold is attained, the last visit is a member
of the time interval, so it cannot equal a default coming from an empty list. -/
theorem lastVisit_mem_blockTimes (G : PushdownGambler) (w : Word)
    (k i p : ℕ) (hclock : snapshotClock G w (i*k) ≤ snapshotClock G w ((i+1)*k))
    (hp : minHeight G w k i ≤ p) :
    lastVisit G w k i p ∈ blockTimes G w k i := by
  obtain ⟨t, ht, hh⟩ := exists_blockTime_height_le G w k i p hclock hp
  let l := (blockTimes G w k i).filter (fun s => decide ((stackAt G w s).length ≤ p))
  have htn : t ∈ l := List.mem_filter.mpr ⟨ht, decide_eq_true hh⟩
  have hne : l ≠ [] := List.ne_nil_of_mem htn
  change l.getLast?.getD 0 ∈ _
  rw [List.getLast?_eq_some_getLast hne]
  exact (List.mem_filter.mp (List.getLast_mem hne)).1

private theorem origin_minHeight_le (G : PushdownGambler) (w : Word)
    (k i j p : ℕ) (hj : j < i) (howner : owner G w k i p = j+1) :
    minHeight G w k j ≤ p := by
  obtain ⟨d, rfl⟩ : ∃ d, i = j + 1 + d := ⟨i-(j+1), by omega⟩
  induction d with
  | zero =>
      rw [Nat.add_zero, owner] at howner
      split at howner
      next hp =>
        have hown := owner_le_index G w k j p
        omega
      next hp => exact Nat.le_of_not_lt hp
  | succ d ih =>
      rw [Nat.add_succ, owner] at howner
      split at howner
      · exact ih (by omega) howner
      · omega

private theorem cursorAt_eq_of_trace (G : PushdownGambler) (w : Word)
    (t : ℕ) (c : G.toPushdown.Config) (r : ℕ)
    (ht : G.toPushdown.control.trace w t = some (c,r)) :
    cursorAt G w t = r := by simp [cursorAt, ht]

private theorem cursorAt_mono_to (G : PushdownGambler) (w : Word) (s t : ℕ)
    (hst : s ≤ t) (ht : ∃ c r, G.toPushdown.control.trace w t = some (c,r)) :
    cursorAt G w s ≤ cursorAt G w t := by
  obtain ⟨c,r,hc⟩ := ht
  obtain ⟨d,u,hd⟩ := Control.trace_exists_before G.toPushdown.control w hst hc
  rw [cursorAt_eq_of_trace G w s d u hd, cursorAt_eq_of_trace G w t c r hc]
  exact Control.trace_rank_order G.toPushdown.control w hst hd hc

private theorem cursorAt_succ_le (G : PushdownGambler) (w : Word) (s : ℕ) :
    cursorAt G w (s+1) ≤ cursorAt G w s + 1 := by
  cases ht : G.toPushdown.control.trace w (s+1) with
  | none => simp [cursorAt, ht]
  | some z =>
      obtain ⟨d,u⟩ := z
      obtain ⟨c,r,hc⟩ := Control.trace_exists_before G.toPushdown.control w
        (Nat.le_succ s) ht
      rw [cursorAt_eq_of_trace G w (s+1) d u ht, cursorAt_eq_of_trace G w s c r hc]
      rcases Control.trace_adjacent_cases G.toPushdown.control w s c d r u hc ht with H | H
      · exact H.2.2 ▸ Nat.le_succ r
      · obtain ⟨_,_,_,_,he⟩ := H
        exact he ▸ le_rfl

/-- Actual read ranks charged to one positive-owner slice. The first
read, if any, is omitted. -/
noncomputable def slicePaidRanks (G : PushdownGambler) (w : Word) (k i j : ℕ) : Finset ℕ :=
  let ps := slicePositions G w k i (j+1)
  match ps.head?, ps.getLast? with
  | some a, some b =>
      Finset.Ico (cursorAt G w (lastVisit G w k j a) + 1)
        (cursorAt G w (min (lastVisit G w k j b + 1) (snapshotClock G w ((j+1)*k))))
  | _, _ => ∅

/-- The formal slice-cost function sums over exactly the paid ranks. -/
theorem sliceCost_eq_paidRanks_sum (G : PushdownGambler) (w : Word)
    (k i j : ℕ) :
    sliceCost G w k i j = ∑ r ∈ slicePaidRanks G w k i j, readCost G w r := by
  unfold sliceCost slicePaidRanks
  dsimp only
  cases (slicePositions G w k i (j+1)).head? <;>
    cases (slicePositions G w k i (j+1)).getLast? <;>
    rfl

private theorem slice_paid_endpoints (G : PushdownGambler) (w : Word)
    (k i j r : ℕ) (hr : r ∈ slicePaidRanks G w k i j) :
    ∃ a b, a ∈ slicePositions G w k i (j+1) ∧ b ∈ slicePositions G w k i (j+1) ∧
      cursorAt G w (lastVisit G w k j a) + 1 ≤ r ∧
      r < cursorAt G w (min (lastVisit G w k j b + 1)
        (snapshotClock G w ((j+1)*k))) := by
  unfold slicePaidRanks at hr
  dsimp only at hr
  split at hr
  next a b ha hb =>
    exact ⟨a,b,List.mem_of_head? ha,List.mem_of_getLast? hb,
      (Finset.mem_Ico.mp hr).1,(Finset.mem_Ico.mp hr).2⟩
  next _ _ _ => simp at hr

/-- Each paid slice read belongs to its residue's block of read ranks. -/
theorem slicePaidRanks_subset_block (G : PushdownGambler) (w : Word) (k i j : ℕ)
    (hji : j < i) (hEnd : (j+1)*k ≤ w.length)
    (hd : G.toPushdown.control.Defined G.timing w) :
    slicePaidRanks G w k i j ⊆ Finset.Ico (j*k) ((j+1)*k) := by
  intro r hr
  obtain ⟨a,b,ha,_,hl,hu⟩ := slice_paid_endpoints G w k i j r hr
  let e := snapshotClock G w ((j+1)*k)
  let s := snapshotClock G w (j*k)
  have hclock : s ≤ e := snapshotClock_mono_of_defined G w hd
    (Nat.mul_le_mul_right k (Nat.le_succ j)) hEnd
  have hown : owner G w k i a = j+1 := of_decide_eq_true (List.mem_filter.mp ha).2
  have hlam := lastVisit_mem_blockTimes G w k j a hclock (origin_minHeight_le G w k i j a hji hown)
  obtain ⟨d,hd'⟩ := snapshotClock_trace G w ((j+1)*k) hEnd hd
  obtain ⟨c,hc⟩ := snapshotClock_trace G w (j*k)
    ((Nat.mul_le_mul_right k (Nat.le_succ j)).trans hEnd) hd
  have hbounds : s ≤ lastVisit G w k j a ∧ lastVisit G w k j a ≤ e := by
    unfold blockTimes at hlam
    change lastVisit G w k j a ∈ List.range' s (e+1-s) at hlam
    obtain ⟨x,hx,hval⟩ := List.mem_range'.mp hlam
    omega
  have hde : ∃ c r, G.toPushdown.control.trace w e = some (c,r) := ⟨d,_,hd'⟩
  obtain ⟨f,u,hf⟩ := Control.trace_exists_before G.toPushdown.control w hbounds.2 hd'
  have hlow := cursorAt_mono_to G w _ _ hbounds.1 ⟨f,u,hf⟩
  have hupp := cursorAt_mono_to G w (min (lastVisit G w k j b + 1) e) e
    (min_le_right _ _) hde
  rw [cursorAt_eq_of_trace G w s c _ hc] at hlow
  rw [cursorAt_eq_of_trace G w e d _ hd'] at hupp
  exact Finset.mem_Ico.mpr ⟨by omega, hu.trans_le hupp⟩

/-- Two different consumers of the same residue pay disjoint read ranks. -/
theorem slicePaidRanks_disjoint_same_owner (G : PushdownGambler) (w : Word)
    (k i i' j : ℕ) (hi : i < i') (hEnd : (j+1)*k ≤ w.length)
    (hd : G.toPushdown.control.Defined G.timing w) :
    Disjoint (slicePaidRanks G w k i j) (slicePaidRanks G w k i' j) := by
  apply Finset.disjoint_left.mpr
  intro r hr hr'
  obtain ⟨a,_,ha,_,hl,_⟩ := slice_paid_endpoints G w k i j r hr
  obtain ⟨_,b,_,hb,_,hu⟩ := slice_paid_endpoints G w k i' j r hr'
  have hba : b ≤ a := by
    obtain ⟨hbm, hma⟩ := slice_positions_later_below G w k i i' (j+1) a b hi ha hb
    omega
  have ht := lastVisit_mono_height G w k j hba
  let e := snapshotClock G w ((j+1)*k)
  have hs : snapshotClock G w (j*k) ≤ e := snapshotClock_mono_of_defined G w hd
    (Nat.mul_le_mul_right k (Nat.le_succ j)) hEnd
  have hlast (z : ℕ) : lastVisit G w k j z ≤ e := by
    apply lastVisit_le_of_blockTimes
    intro t hmem
    unfold blockTimes at hmem
    obtain ⟨u, hu, E⟩ := List.mem_range'.mp hmem
    dsimp [e] at hs ⊢
    omega
  obtain ⟨c,hc⟩ := snapshotClock_trace G w ((j+1)*k) hEnd hd
  have hh : ∃ d u, G.toPushdown.control.trace w
      (min (lastVisit G w k j a+1) e) = some (d,u) :=
    Control.trace_exists_before G.toPushdown.control w (min_le_right _ _) hc
  have hmid := cursorAt_mono_to G w _ _
    (min_le_min_right e (Nat.succ_le_succ ht)) hh
  have hcap : cursorAt G w (min (lastVisit G w k j a+1) e) ≤
      cursorAt G w (lastVisit G w k j a) + 1 := by
    by_cases he : lastVisit G w k j a + 1 ≤ e
    · rw [min_eq_left he]
      exact cursorAt_succ_le G w _
    · have hh' : e = lastVisit G w k j a := by have := hlast a; omega
      rw [min_eq_right (by omega : e ≤ lastVisit G w k j a + 1), hh']
      exact Nat.le_succ _
  exact (Nat.not_lt_of_ge (hmid.trans (hcap.trans hl))) hu


/-- The total charge of the positive-owner slices is at most the original
word's log cost: their paid read ranks are used at most once. -/
theorem pushCost_le_logMass (G : PushdownGambler) (w : Word) (k N : ℕ)
    (hw : w.length = N*k) (hpos : 0 < G.wordMass w) :
    pushCost G w k N ≤ logBits (1/G.wordMass w) := by
  classical
  let U := (Finset.range N).sigma (fun i => Finset.range i)
  let A (u : Σ _ : ℕ, ℕ) := slicePaidRanks G w k u.1 u.2
  have hd := defined_of_wordMass_pos G w hpos
  have hj (u : Σ _ : ℕ, ℕ) (hu : u ∈ U) :
      u.1 < N ∧ u.2 < u.1 := by
    have h := Finset.mem_sigma.mp hu
    exact ⟨Finset.mem_range.mp h.1, Finset.mem_range.mp h.2⟩
  have hEnd (u : Σ _ : ℕ, ℕ) (hu : u ∈ U) : (u.2+1)*k ≤ w.length := by
    rw [hw]
    exact Nat.mul_le_mul_right k (by have := hj u hu; omega)
  have hsub (u : Σ _ : ℕ, ℕ) (hu : u ∈ U) :
      A u ⊆ Finset.Ico (u.2*k) ((u.2+1)*k) :=
    slicePaidRanks_subset_block G w k u.1 u.2 (hj u hu).2 (hEnd u hu) hd
  have hdisj : Set.PairwiseDisjoint (↑U : Set (Σ _ : ℕ, ℕ)) A := by
    rintro ⟨i,j⟩ hu ⟨i',j'⟩ hv huv
    have hu' : (⟨i,j⟩ : Σ _ : ℕ, ℕ) ∈ U := hu
    have hv' : (⟨i',j'⟩ : Σ _ : ℕ, ℕ) ∈ U := hv
    by_cases hEq : j = j'
    · subst j'
      have hdiff : i ≠ i' := by
        intro he
        subst i'
        exact huv rfl
      rcases lt_or_gt_of_ne hdiff with hh | hh
      · exact slicePaidRanks_disjoint_same_owner G w k i i' j hh (hEnd _ hu') hd
      · exact (slicePaidRanks_disjoint_same_owner G w k i' i j hh (hEnd _ hv') hd).symm
    · have hdisj' : Disjoint (Finset.Ico (j*k) ((j+1)*k))
          (Finset.Ico (j'*k) ((j'+1)*k)) := by
        apply Finset.disjoint_left.mpr
        intro r hr hr'
        obtain ⟨hl,hh⟩ := Finset.mem_Ico.mp hr
        obtain ⟨hl',hh'⟩ := Finset.mem_Ico.mp hr'
        rcases lt_or_gt_of_ne hEq with h | h
        · have hmul := Nat.mul_le_mul_right k (Nat.succ_le_of_lt h)
          simp only [Nat.succ_eq_add_one] at hmul
          omega
        · have hmul := Nat.mul_le_mul_right k (Nat.succ_le_of_lt h)
          simp only [Nat.succ_eq_add_one] at hmul
          omega
      exact hdisj'.mono (hsub _ hu') (hsub _ hv')
  have huni : U.biUnion A ⊆ Finset.range w.length := by
    intro r hr
    obtain ⟨u,hu,hr'⟩ := Finset.mem_biUnion.mp hr
    exact Finset.mem_range.mpr ((Finset.mem_Ico.mp (hsub u hu hr')).2.trans_le (hEnd u hu))
  calc
    _ = ∑ u ∈ U, ∑ r ∈ A u, readCost G w r := by
      change (∑ i ∈ Finset.range N, ∑ j ∈ Finset.range i, sliceCost G w k i j) = _
      unfold U
      rw [Finset.sum_sigma]
      simp only [A, sliceCost_eq_paidRanks_sum]
    _ = ∑ r ∈ U.biUnion A, readCost G w r := (Finset.sum_biUnion hdisj).symm
    _ ≤ ∑ r ∈ Finset.range w.length, readCost G w r :=
      Finset.sum_le_sum_of_subset_of_nonneg huni (fun r hr _ =>
        readCost_nonneg_of_pos G w hpos r (Finset.mem_range.mp hr))
    _ = _ := readCost_sum_eq_logMass G w hpos

end Agafonov.Algthermo.Storage

#print axioms Agafonov.Algthermo.Storage.slice_positions_later_below
#print axioms Agafonov.Algthermo.Storage.lastVisit_le_of_blockTimes
#print axioms Agafonov.Algthermo.Storage.lastVisit_mono_height
#print axioms Agafonov.Algthermo.Storage.exists_blockTime_height_le
#print axioms Agafonov.Algthermo.Storage.lastVisit_mem_blockTimes
#print axioms Agafonov.Algthermo.Storage.sliceCost_eq_paidRanks_sum
#print axioms Agafonov.Algthermo.Storage.slicePaidRanks_subset_block
#print axioms Agafonov.Algthermo.Storage.slicePaidRanks_disjoint_same_owner

#print axioms Agafonov.Algthermo.Storage.pushCost_le_logMass
