module
public import Agafonov.Algthermo.PushdownSliceOrder
public import Agafonov.Algthermo.StorageMassBounds
public import Mathlib.Data.List.Sort
@[expose] public section

/-! Stack owners, slice reconstruction, and locality of internal betting snapshots. -/

namespace Agafonov.Algthermo.Storage.FiniteWordPieces

open scoped BigOperators Classical

noncomputable section

def blockSliceOwners (G : PushdownGambler) (w : Word)
    (k i : ℕ) : List ℕ :=
  (List.range (i+1)).filter fun j =>
    !(slicePositions G w k i j).isEmpty

def sliceBegin (G : PushdownGambler) (w : Word)
    (k i j : ℕ) : ℕ :=
  lastVisit G w k j
    ((slicePositions G w k i (j+1)).head?.getD 0)

def sliceEnd (G : PushdownGambler) (w : Word)
    (k i j : ℕ) : ℕ :=
  min
    (lastVisit G w k j
      ((slicePositions G w k i (j+1)).getLast?.getD 0) + 1)
    (snapshotClock G w ((j+1)*k))

def sliceDuration (G : PushdownGambler) (w : Word)
    (k i j : ℕ) : ℕ :=
  sliceEnd G w k i j - sliceBegin G w k i j

def sliceInput (G : PushdownGambler) (w : Word)
    (k i j : ℕ) : Word :=
  (w.drop (cursorAt G w (sliceBegin G w k i j))).take
    (cursorAt G w (sliceEnd G w k i j) -
      cursorAt G w (sliceBegin G w k i j))

def traceConfig (G : PushdownGambler) (w : Word) (t : ℕ) :
    G.toPushdown.Config :=
  ((G.toPushdown.control.trace w t).map Prod.fst).getD G.start

def sliceContent (G : PushdownGambler) (w : Word)
    (k i j : ℕ) : List (Fin G.symbols) :=
  (slicePositions G w k i j).filterMap fun p =>
    (stackAt G w (snapshotClock G w (i*k)))[p-1]?

def positiveSlices (G : PushdownGambler) (w : Word)
    (k N : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.range N).product (Finset.range N)).filter fun ij =>
    ij.2 < ij.1 ∧ slicePositions G w k ij.1 (ij.2+1) ≠ []

-- Use slicePaidRanks: it also handles empty slices by returning the empty set.

def sliceHistoryWager (G : PushdownGambler)
    (q : Fin G.states) (z : Fin G.symbols) : Word → Wager :=
  storageHistoryWager (localControl G.toPushdown q z)
    G.timing (fun c => G.bet c.state c.top)

theorem owner_le_index
    (G : PushdownGambler) (w : Word) (k i p : ℕ) :
    owner G w k i p ≤ i := by
  induction i with
  | zero => simp [owner]
  | succ i ih =>
      rw [owner]
      split
      · exact ih.trans (Nat.le_succ i)
      · exact le_rfl

theorem owner_monotone
    (G : PushdownGambler) (w : Word) (k i : ℕ) :
    Monotone (owner G w k i) := by
  induction i with
  | zero =>
      intro a b _
      rfl
  | succ i ih =>
      intro a b hab
      simp only [owner]
      split <;> split
      · exact ih hab
      · exact (owner_le_index G w k i a).trans (Nat.le_succ i)
      · omega
      · exact le_rfl

theorem sliceGeom_head_mem (l : List ℕ) (hne : l ≠ []) :
    l.head?.getD 0 ∈ l := by
  cases h : l.head? with
  | none => exact False.elim (hne (List.head?_eq_none_iff.mp h))
  | some a => exact List.mem_of_head? h

theorem sliceGeom_last_mem (l : List ℕ) (hne : l ≠ []) :
    l.getLast?.getD 0 ∈ l := by
  cases h : l.getLast? with
  | none => exact False.elim (hne (List.getLast?_eq_none_iff.mp h))
  | some a => exact List.mem_of_getLast? h

theorem slicePositions_eq_range
    (G : PushdownGambler) (w : Word) (k i j : ℕ)
    (hne : slicePositions G w k i j ≠ []) :
    let ps := slicePositions G w k i j
    let a := ps.head?.getD 0
    let b := ps.getLast?.getD 0
    a ≤ b ∧ ps = List.range' a (b+1-a) := by
  let ps := slicePositions G w k i j
  let a := ps.head?.getD 0
  let b := ps.getLast?.getD 0
  change a ≤ b ∧ ps = List.range' a (b+1-a)
  have hsort : ps.Pairwise (· < ·) := by
    unfold ps slicePositions
    apply List.Pairwise.filter
    exact List.pairwise_lt_range'
  have hle : ps.Pairwise (· ≤ ·) := hsort.imp Nat.le_of_lt
  have ha : a ∈ ps := sliceGeom_head_mem ps hne
  have hb : b ∈ ps := sliceGeom_last_mem ps hne
  have hbounds (q : ℕ) (hq : q ∈ ps) : a ≤ q ∧ q ≤ b := by
    dsimp only [a, b]
    rw [List.head?_eq_some_head hne, List.getLast?_eq_some_getLast hne]
    exact ⟨hle.rel_head hq, hle.rel_getLast hq⟩
  have hab := (hbounds b hb).1
  refine ⟨hab, ?_⟩
  apply List.Pairwise.eq_of_mem_iff hsort List.pairwise_lt_range'
  intro q
  constructor
  · intro hq
    obtain ⟨hqa,hqb⟩ := hbounds q hq
    exact List.mem_range'_1.mpr ⟨hqa, by omega⟩
  · intro hq
    obtain ⟨hqa,hqb'⟩ := List.mem_range'_1.mp hq
    have hqb : q ≤ b := by omega
    have hma := List.mem_filter.mp ha
    have hmb := List.mem_filter.mp hb
    obtain ⟨hal,_⟩ := List.mem_range'_1.mp hma.1
    obtain ⟨_,hbu⟩ := List.mem_range'_1.mp hmb.1
    have hoa : owner G w k i a = j := of_decide_eq_true hma.2
    have hob : owner G w k i b = j := of_decide_eq_true hmb.2
    have hmono := owner_monotone G w k i
    have hl := hmono hqa
    have hu := hmono hqb
    rw [hoa] at hl
    rw [hob] at hu
    exact List.mem_filter.mpr
      ⟨List.mem_range'_1.mpr ⟨hal.trans hqa,hqb.trans_lt hbu⟩,
        decide_eq_true (le_antisymm hu hl)⟩

theorem snapshotClock_zero (G : PushdownGambler) (w : Word) :
    snapshotClock G w 0 = 0 := by
  have ht : G.toPushdown.control.atSnapshot G.timing w 0 0 :=
    ⟨G.start, rfl, G.start_late⟩
  have htime := Control.time_eq_first_candidate G.toPushdown.control
    G.timing w 0 0 ht (fun t _ => Nat.zero_le t)
  unfold snapshotClock
  rw [htime]; rfl

theorem sliceGeom_height_trace (G : PushdownGambler) (w : Word)
    (t : ℕ) (c : G.toPushdown.Config) (r : ℕ)
    (ht : G.toPushdown.control.trace w t = some (c,r)) :
    (stackAt G w t).length = c.tail.length+1 := by
  simp [stackAt,ht]

private theorem sliceGeom_advance_take (M : Pushdown) (c d : M.Config)
    (e : Option Bit) (p : ℕ) (h : M.control.advance c e = some d)
    (hp : p ≤ c.tail.length) :
    (c.top :: c.tail).reverse.take p = (d.top :: d.tail).reverse.take p := by
  cases ht : M.table c.state c.top e with
  | none => simp [Pushdown.control,ht] at h
  | some out =>
      rcases out with ⟨q,l⟩
      cases hl : l ++ c.tail with
      | nil => simp [Pushdown.control,ht,hl] at h
      | cons b bs =>
          have hd : (⟨q,b,bs⟩ : M.Config) = d := by
            simpa [Pushdown.control,ht,hl] using h
          subst d
          have hr : p ≤ c.tail.reverse.length := by simpa using hp
          calc
            (c.top :: c.tail).reverse.take p = c.tail.reverse.take p := by
              rw [List.reverse_cons]
              exact List.take_append_of_le_length hr
            _ = (b :: bs).reverse.take p := by
              rw [← hl,List.reverse_append,List.take_append_of_le_length hr]

theorem stack_cells_preserved
    (G : PushdownGambler) (w : Word) (s e p : ℕ)
    (hse : s ≤ e)
    (he : ∃ c r, G.toPushdown.control.trace w e = some (c,r))
    (hheight :
      ∀ t, s ≤ t → t ≤ e → p < (stackAt G w t).length) :
    (stackAt G w s).take p = (stackAt G w e).take p := by
  obtain ⟨f,r,hf⟩ := he
  have haux : ∀ n : ℕ, s+n ≤ e →
      (stackAt G w s).take p = (stackAt G w (s+n)).take p := by
    intro n
    induction n with
    | zero =>
        intro _
        rfl
    | succ n ih =>
        intro hn
        have hprev : s+n ≤ e := by omega
        obtain ⟨c,u,hc⟩ := Control.trace_exists_before
          G.toPushdown.control w hprev hf
        obtain ⟨d,v,hnext⟩ := Control.trace_exists_before
          G.toPushdown.control w hn hf
        have hnext' : G.toPushdown.control.trace w (s+n+1) = some (d,v) := by
          simpa only [Nat.add_assoc] using hnext
        have hheight' := hheight (s+n) (by omega) hprev
        rw [sliceGeom_height_trace G w (s+n) c u hc] at hheight'
        have hp : p ≤ c.tail.length := by omega
        have hstep : (c.top :: c.tail).reverse.take p =
            (d.top :: d.tail).reverse.take p := by
          rcases Control.trace_adjacent_cases G.toPushdown.control w
            (s+n) c d u v hc hnext' with h | h
          · exact sliceGeom_advance_take G.toPushdown c d none p h.2.1 hp
          · obtain ⟨_,a,_,ha,_⟩ := h
            exact sliceGeom_advance_take G.toPushdown c d (some a) p ha hp
        have hstack : (stackAt G w (s+n)).take p =
            (stackAt G w (s+(n+1))).take p := by
          unfold stackAt
          rw [hc,hnext]
          exact hstep
        exact (ih hprev).trans hstack
  have h := haux (e-s) (by omega)
  rw [Nat.add_sub_of_le hse] at h
  exact h

theorem sliceGeom_position_data (G : PushdownGambler) (w : Word)
    (k i j p : ℕ) (hp : p ∈ slicePositions G w k i j) :
    minHeight G w k i ≤ p ∧
      p ≤ (stackAt G w (snapshotClock G w (i*k))).length ∧
      owner G w k i p = j := by
  have h := List.mem_filter.mp hp
  obtain ⟨hl,hu⟩ := List.mem_range'_1.mp h.1
  exact ⟨hl,by omega,of_decide_eq_true h.2⟩

theorem sliceGeom_min_pos (G : PushdownGambler) (w : Word)
    (k i : ℕ) (hd : G.toPushdown.control.Defined G.timing w)
    (hb : (i+1)*k ≤ w.length) : 1 ≤ minHeight G w k i := by
  have hc := snapshotClock_mono_of_defined G w hd
    (Nat.mul_le_mul_right k (Nat.le_succ i)) hb
  by_contra h
  have hm : minHeight G w k i ≤ 0 := by omega
  obtain ⟨t,ht,hh⟩ := exists_blockTime_height_le G w k i 0 hc hm
  change t ∈ List.range' (snapshotClock G w (i*k))
    (snapshotClock G w ((i+1)*k)+1-snapshotClock G w (i*k)) at ht
  obtain ⟨_,ht'⟩ := List.mem_range'_1.mp ht
  have hte : t ≤ snapshotClock G w ((i+1)*k) := by omega
  obtain ⟨f,hf⟩ := snapshotClock_trace G w ((i+1)*k) hb hd
  obtain ⟨c,r,hr⟩ := Control.trace_exists_before G.toPushdown.control w hte hf
  rw [sliceGeom_height_trace G w t c r hr] at hh
  omega

private theorem sliceGeom_owner_take (G : PushdownGambler) (w : Word)
    (k i j p : ℕ) (hd : G.toPushdown.control.Defined G.timing w)
    (hb : i*k ≤ w.length) (hji : j ≤ i)
    (hown : owner G w k i p = j) :
    (stackAt G w (snapshotClock G w (j*k))).take p =
      (stackAt G w (snapshotClock G w (i*k))).take p := by
  induction i with
  | zero =>
      have hj : j = 0 := by omega
      subst j
      rfl
  | succ i ih =>
      by_cases hj : j = i+1
      · rw [hj]
      · have hj' : j ≤ i := by omega
        have hbelow : p < minHeight G w k i := by
          by_contra h
          have hh := hown
          rw [owner,ite_eq_right h] at hh
          exact hj hh.symm
        have hown' : owner G w k i p = j := by
          rw [owner,ite_eq_left hbelow] at hown
          exact hown
        have hbi : i*k ≤ w.length :=
          (Nat.mul_le_mul_right k (Nat.le_succ i)).trans hb
        have hclock := snapshotClock_mono_of_defined G w hd
          (Nat.mul_le_mul_right k (Nat.le_succ i)) hb
        obtain ⟨c,hc⟩ := snapshotClock_trace G w ((i+1)*k) hb hd
        have hstep := stack_cells_preserved G w
          (snapshotClock G w (i*k)) (snapshotClock G w ((i+1)*k)) p
          hclock ⟨c,_,hc⟩
          (fun t hs he => hbelow.trans_le (block_minHeight_le_at G w k i t hs he))
        exact (ih hbi hj' hown').trans hstep

private theorem sliceGeom_origin_min (G : PushdownGambler) (w : Word)
    (k i j p : ℕ) (hji : j < i) (hown : owner G w k i p = j+1) :
    minHeight G w k j ≤ p := by
  induction i with
  | zero => omega
  | succ i ih =>
      by_cases h : p < minHeight G w k i
      · rw [owner,ite_eq_left h] at hown
        have H := owner_le_index G w k i p
        exact ih (by omega) hown
      · rw [owner,ite_eq_right h] at hown
        have H : j = i := by omega
        subst j
        exact Nat.le_of_not_lt h

theorem owner_initial_cells
    (G : PushdownGambler) (w : Word) (k i p : ℕ)
    (hd : G.toPushdown.control.Defined G.timing w)
    (hblock : (i+1)*k ≤ w.length)
    (hp : p ∈ slicePositions G w k i 0) :
    1 ≤ p ∧ p ≤ G.start.tail.length+1 ∧
      (stackAt G w (snapshotClock G w (i*k)))[p-1]? =
        ((G.start.top :: G.start.tail).reverse)[p-1]? := by
  obtain ⟨hlo,hhi,hown⟩ := sliceGeom_position_data G w k i 0 p hp
  have hpos : 1 ≤ p := (sliceGeom_min_pos G w k i hd hblock).trans hlo
  have hi : i*k ≤ w.length :=
    (Nat.mul_le_mul_right k (Nat.le_succ i)).trans hblock
  have ht := sliceGeom_owner_take G w k i 0 p hd hi (Nat.zero_le i) hown
  rw [Nat.zero_mul, snapshotClock_zero] at ht
  change ((G.start.top :: G.start.tail).reverse).take p =
    (stackAt G w (snapshotClock G w (i*k))).take p at ht
  have hlen := congrArg List.length ht
  simp only [List.length_take, List.length_reverse, List.length_cons] at hlen
  have hb : p ≤ G.start.tail.length+1 := by omega
  have heq := congrArg (fun l : List (Fin G.symbols) => l[p-1]?) ht
  simp only [List.getElem?_take_of_lt (by omega : p-1 < p)] at heq
  exact ⟨hpos,hb,heq.symm⟩

theorem owner_residue_cells
    (G : PushdownGambler) (w : Word) (k i j p : ℕ)
    (hd : G.toPushdown.control.Defined G.timing w)
    (hblock : (i+1)*k ≤ w.length)
    (hji : j < i)
    (hp : p ∈ slicePositions G w k i (j+1)) :
    minHeight G w k j ≤ p ∧
      p ≤ (stackAt G w
        (snapshotClock G w ((j+1)*k))).length ∧
      (stackAt G w (snapshotClock G w (i*k)))[p-1]? =
        (stackAt G w
          (snapshotClock G w ((j+1)*k)))[p-1]? := by
  obtain ⟨hlo,hhi,hown⟩ := sliceGeom_position_data G w k i (j+1) p hp
  have hpos : 1 ≤ p := (sliceGeom_min_pos G w k i hd hblock).trans hlo
  have hi : i*k ≤ w.length :=
    (Nat.mul_le_mul_right k (Nat.le_succ i)).trans hblock
  have ht := sliceGeom_owner_take G w k i (j+1) p hd hi
    (Nat.succ_le_of_lt hji) hown
  have hlen := congrArg List.length ht
  simp only [List.length_take] at hlen
  have hb : p ≤ (stackAt G w (snapshotClock G w ((j+1)*k))).length := by omega
  have heq := congrArg (fun l : List (Fin G.symbols) => l[p-1]?) ht
  simp only [List.getElem?_take_of_lt (by omega : p-1 < p)] at heq
  exact ⟨sliceGeom_origin_min G w k i j p hji hown,hb,heq.symm⟩

theorem sliceGeom_range_lookup {A : Type} (l : List A)
    (a n : ℕ) (ha : 1 ≤ a) (hn : a-1+n ≤ l.length) :
    (List.range' a n).filterMap (fun p => l[p-1]?) =
      (l.drop (a-1)).take n := by
  induction n generalizing a with
  | zero => simp
  | succ n ih =>
      have hi : a-1 < l.length := by omega
      have hdrop : l.drop (a-1) = l[a-1] :: l.drop a := by
        rw [List.drop_eq_getElem_cons hi, show a-1+1 = a by omega]
      have hr := ih (a+1) (by omega) (by omega)
      change (List.range' (a+1) n).filterMap (fun p => l[p-1]?) =
        (l.drop a).take n at hr
      rw [List.range'_succ, List.filterMap_cons,
        List.getElem?_eq_getElem hi, hr, hdrop]; rfl

theorem sliceGeom_filterMap_congr {A B : Type} (l : List A)
    (f g : A → Option B) (h : ∀ a ∈ l, f a = g a) :
    l.filterMap f = l.filterMap g := by
  induction l with
  | nil => rfl
  | cons a l ih =>
      have ha : f a = g a := h a (by simp)
      have ht : l.filterMap f = l.filterMap g :=
        ih (fun b hb => h b (List.mem_cons.mpr (Or.inr hb)))
      simp only [List.filterMap_cons, ha, ht]

theorem slices_partition_consumedSegment
    (G : PushdownGambler) (w : Word) (k i : ℕ)
    (hd : G.toPushdown.control.Defined G.timing w)
    (hblock : (i+1)*k ≤ w.length) :
    ((blockSliceOwners G w k i).map
      (sliceContent G w k i)).flatten =
        consumedSegment G w k i := by
  let l := stackAt G w (snapshotClock G w (i*k))
  let m := minHeight G w k i
  let ps := List.range' m (l.length+1-m)
  let os := blockSliceOwners G w k i
  let f := slicePositions G w k i
  have hm : 1 ≤ m := sliceGeom_min_pos G w k i hd hblock
  have hclock := snapshotClock_mono_of_defined G w hd
    (Nat.mul_le_mul_right k (Nat.le_succ i)) hblock
  have hml : m ≤ l.length :=
    block_minHeight_le_at G w k i (snapshotClock G w (i*k)) le_rfl hclock
  have hmem (j p : ℕ) : p ∈ f j ↔ p ∈ ps ∧ owner G w k i p = j := by
    change p ∈ ps.filter (fun q => decide (owner G w k i q = j)) ↔ _
    constructor
    · intro h
      obtain ⟨hp,ho⟩ := List.mem_filter.mp h
      exact ⟨hp,of_decide_eq_true ho⟩
    · rintro ⟨hp,ho⟩
      exact List.mem_filter.mpr ⟨hp,decide_eq_true ho⟩
  have hsort : ps.Pairwise (· < ·) := List.pairwise_lt_range'
  have hos : os.Pairwise (· < ·) := by
    unfold os blockSliceOwners
    apply List.Pairwise.filter
    exact List.pairwise_lt_range
  have hflat : (os.flatMap f).Pairwise (· < ·) := by
    apply List.pairwise_flatMap.mpr
    refine ⟨?_,?_⟩
    · intro j _
      change (ps.filter (fun p => decide (owner G w k i p = j))).Pairwise (· < ·)
      apply List.Pairwise.filter
      exact hsort
    · refine hos.imp ?_
      intro j j' hj p hp q hq
      have hpj := ((hmem j p).mp hp).2
      have hqj := ((hmem j' q).mp hq).2
      by_contra h
      have H := owner_monotone G w k i (show q ≤ p by omega)
      rw [hpj,hqj] at H
      omega
  have hpart : os.flatMap f = ps := by
    apply List.Pairwise.eq_of_mem_iff hflat hsort
    intro p
    rw [List.mem_flatMap]
    constructor
    · rintro ⟨j,_,hp⟩
      exact ((hmem j p).mp hp).1
    · intro hp
      let j := owner G w k i p
      have hpj : p ∈ f j := (hmem j p).mpr ⟨hp,rfl⟩
      have hne : f j ≠ [] := List.ne_nil_of_mem hpj
      have hj : j ≤ i := owner_le_index G w k i p
      have hjos : j ∈ os := by
        unfold os blockSliceOwners
        apply List.mem_filter.mpr
        refine ⟨List.mem_range.mpr (by omega),?_⟩
        change (!(f j).isEmpty) = true
        have hn : (f j).isEmpty = false := List.isEmpty_eq_false_iff.mpr hne
        rw [hn]; rfl
      exact ⟨j,hjos,hpj⟩
  change os.flatMap (fun j => (f j).filterMap (fun p => l[p-1]?)) =
    l.drop (m-1)
  rw [← List.filterMap_flatMap, hpart]
  change (List.range' m (l.length+1-m)).filterMap (fun p => l[p-1]?) =
    l.drop (m-1)
  rw [sliceGeom_range_lookup l m (l.length+1-m) hm (by omega)]
  apply List.take_of_length_le
  rw [List.length_drop]
  omega

theorem blockSliceOwners_length_le
    (G : PushdownGambler) (w : Word) (k i : ℕ) :
    (blockSliceOwners G w k i).length ≤ i+1 := by
  unfold blockSliceOwners
  exact (List.length_filter_le _ _).trans (by simp)

-- Use lastVisit_mono_height for monotonicity of last-visit clocks.



end
end Agafonov.Algthermo.Storage.FiniteWordPieces
