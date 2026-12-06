module
public import Agafonov.Algthermo.PushdownCompression
public import Agafonov.Algthermo.PushdownSliceOrder
public import Agafonov.Algthermo.PushdownSilentClock
public import Mathlib.Data.List.Sort
@[expose] public section

/-! Bottom-based slice geometry, preservation of stack cells, and
disjointness of the interiors of slice time intervals. -/

namespace Agafonov.Algthermo.Storage

open scoped BigOperators Classical

noncomputable section

def compressorSliceOwners (G : PushdownGambler) (w : Word)
    (k i : ℕ) : List ℕ :=
  (List.range (i+1)).filter fun j =>
    !(slicePositions G w k i j).isEmpty

def compressorSliceContent (G : PushdownGambler) (w : Word)
    (k i j : ℕ) : List (Fin G.symbols) :=
  (slicePositions G w k i j).filterMap fun p =>
    (stackAt G w (snapshotClock G w (i*k)))[p-1]?

def compressorSliceBegin (G : PushdownGambler) (w : Word)
    (k i j : ℕ) : ℕ :=
  lastVisit G w k j ((slicePositions G w k i (j+1)).head?.getD 0)

def compressorSliceEnd (G : PushdownGambler) (w : Word)
    (k i j : ℕ) : ℕ :=
  min (lastVisit G w k j
    ((slicePositions G w k i (j+1)).getLast?.getD 0) + 1)
    (snapshotClock G w ((j+1)*k))

def compressorSliceDuration (G : PushdownGambler) (w : Word)
    (k i j : ℕ) : ℕ :=
  compressorSliceEnd G w k i j - compressorSliceBegin G w k i j

def compressorReadWord (w : Word) (a b : ℕ) : Word :=
  (w.drop a).take (b-a)

def compressorTraceConfig (G : PushdownGambler) (w : Word)
    (t : ℕ) : G.toPushdown.Config :=
  ((G.toPushdown.control.trace w t).map Prod.fst).getD G.start

def compressorSliceInput (G : PushdownGambler) (w : Word)
    (k i j : ℕ) : Word :=
  compressorReadWord w (cursorAt G w (compressorSliceBegin G w k i j))
    (cursorAt G w (compressorSliceEnd G w k i j))

/-- The second coordinate is the positive owner minus one. -/
def compressorPositiveSlices (G : PushdownGambler) (w : Word)
    (k N : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.range N).product (Finset.range N)).filter fun ij =>
    ij.2 < ij.1 ∧ slicePositions G w k ij.1 (ij.2+1) ≠ []

/-- Index a transition by its starting time and discard the first step. -/
def compressorSliceInterior (G : PushdownGambler) (w : Word)
    (k i j : ℕ) : Finset ℕ :=
  Finset.Ico (compressorSliceBegin G w k i j + 1)
    (compressorSliceEnd G w k i j)

theorem compressor_owner_le_index (G : PushdownGambler) (w : Word)
    (k i p : ℕ) : owner G w k i p ≤ i := by
  induction i with
  | zero => simp [owner]
  | succ i ih =>
    rw [owner]
    split
    · exact ih.trans (Nat.le_succ i)
    · exact le_rfl

theorem compressor_owner_monotone (G : PushdownGambler) (w : Word)
    (k i : ℕ) : Monotone (owner G w k i) := by
  induction i with
  | zero => intro p q _; exact le_rfl
  | succ i ih =>
    intro p q hpq
    simp only [owner]
    split <;> split
    · exact ih hpq
    · exact (compressor_owner_le_index G w k i p).trans (Nat.le_succ i)
    · omega
    · exact le_rfl

private theorem geometry_mem_range (a b p : ℕ) :
    p ∈ List.range' a (b+1-a) ↔ a ≤ p ∧ p ≤ b := by
  constructor
  · intro hp
    obtain ⟨d,hd,he⟩ := List.mem_range'.mp hp
    simp only [Nat.one_mul] at he
    omega
  · rintro ⟨ha,hb⟩
    apply List.mem_range'.mpr
    refine ⟨p-a,by omega,?_⟩
    rw [Nat.one_mul, Nat.add_sub_of_le ha]

theorem geometry_slice_mem (G : PushdownGambler) (w : Word)
    (k i j p : ℕ) :
    p ∈ slicePositions G w k i j ↔
      minHeight G w k i ≤ p ∧
      p ≤ (stackAt G w (snapshotClock G w (i*k))).length ∧
      owner G w k i p = j := by
  unfold slicePositions
  dsimp only
  rw [List.mem_filter, geometry_mem_range]
  constructor
  · rintro ⟨⟨h₁,h₂⟩,h₃⟩
    exact ⟨h₁,h₂,of_decide_eq_true h₃⟩
  · rintro ⟨h₁,h₂,h₃⟩
    exact ⟨⟨h₁,h₂⟩,decide_eq_true h₃⟩

private theorem geometry_slice_sorted (G : PushdownGambler) (w : Word)
    (k i j : ℕ) : (slicePositions G w k i j).Pairwise (· < ·) := by
  unfold slicePositions
  apply List.Pairwise.filter
  exact List.pairwise_lt_range'

theorem geometry_slice_endpoints (G : PushdownGambler) (w : Word)
    (k i j : ℕ) (hne : slicePositions G w k i j ≠ []) :
    let ps := slicePositions G w k i j
    let a := ps.head?.getD 0
    let b := ps.getLast?.getD 0
    a ∈ ps ∧ b ∈ ps ∧ ∀ p ∈ ps, a ≤ p ∧ p ≤ b := by
  dsimp only
  rw [List.head?_eq_some_head hne, List.getLast?_eq_some_getLast hne]
  simp only [Option.getD_some]
  have hs : (slicePositions G w k i j).Pairwise (· ≤ ·) :=
    (geometry_slice_sorted G w k i j).imp (fun h => h.le)
  exact ⟨List.head_mem hne, List.getLast_mem hne,
    fun p hp => ⟨hs.rel_head hp, hs.rel_getLast hp⟩⟩

theorem compressor_slice_positions_range (G : PushdownGambler)
    (w : Word) (k i j : ℕ) (hne : slicePositions G w k i j ≠ []) :
    let ps := slicePositions G w k i j
    let a := ps.head?.getD 0
    let b := ps.getLast?.getD 0
    a ≤ b ∧ ps = List.range' a (b+1-a) := by
  let ps := slicePositions G w k i j
  let a := ps.head?.getD 0
  let b := ps.getLast?.getD 0
  change a ≤ b ∧ ps = List.range' a (b+1-a)
  have H := geometry_slice_endpoints G w k i j hne
  change a ∈ ps ∧ b ∈ ps ∧ ∀ p ∈ ps, a ≤ p ∧ p ≤ b at H
  have hab := (H.2.2 b H.2.1).1
  refine ⟨hab,?_⟩
  apply List.Pairwise.eq_of_mem_iff (geometry_slice_sorted G w k i j)
    List.pairwise_lt_range'
  intro p
  rw [geometry_mem_range]
  constructor
  · exact H.2.2 p
  · rintro ⟨hap,hpb⟩
    have ha := (geometry_slice_mem G w k i j a).mp H.1
    have hb := (geometry_slice_mem G w k i j b).mp H.2.1
    have hl := compressor_owner_monotone G w k i hap
    have hu := compressor_owner_monotone G w k i hpb
    rw [ha.2.2] at hl
    rw [hb.2.2] at hu
    exact (geometry_slice_mem G w k i j p).mpr
      ⟨ha.1.trans hap,hpb.trans hb.2.1,le_antisymm hu hl⟩

theorem compressor_snapshotClock_zero (G : PushdownGambler) (w : Word) :
    snapshotClock G w 0 = 0 := by
  have h : G.toPushdown.control.time G.timing w 0 = some 0 :=
    Control.time_eq_first_candidate G.toPushdown.control G.timing w 0 0
      ⟨G.start,rfl,G.start_late⟩ (fun _ _ => Nat.zero_le _)
  simp [snapshotClock,h]

private theorem geometry_clock_block (G : PushdownGambler) (w : Word)
    (k i : ℕ) (hd : G.toPushdown.control.Defined G.timing w)
    (hb : (i+1)*k ≤ w.length) :
    snapshotClock G w (i*k) ≤ snapshotClock G w ((i+1)*k) :=
  snapshotClock_mono_of_defined G w hd (Nat.mul_le_mul_right k (Nat.le_succ i)) hb

theorem geometry_stack_length (G : PushdownGambler) (w : Word)
    (t r : ℕ) (c : G.toPushdown.Config)
    (h : G.toPushdown.control.trace w t = some (c,r)) :
    (stackAt G w t).length = c.tail.length+1 := by
  simp [stackAt,h]

private theorem geometry_trace_before (G : PushdownGambler) (w : Word)
    (t r : ℕ) (hd : G.toPushdown.control.Defined G.timing w)
    (hr : r ≤ w.length) (ht : t ≤ snapshotClock G w r) :
    ∃ c u, G.toPushdown.control.trace w t = some (c,u) := by
  obtain ⟨c,hc⟩ := snapshotClock_trace G w r hr hd
  exact Control.trace_exists_before G.toPushdown.control w ht hc

theorem compressor_minHeight_pos (G : PushdownGambler) (w : Word)
    (k i : ℕ) (hd : G.toPushdown.control.Defined G.timing w)
    (hb : (i+1)*k ≤ w.length) : 1 ≤ minHeight G w k i := by
  have hc := geometry_clock_block G w k i hd hb
  by_contra! hn
  have hz : minHeight G w k i ≤ 0 := by omega
  obtain ⟨t,ht,hh⟩ := exists_blockTime_height_le G w k i 0 hc hz
  have hte : t ≤ snapshotClock G w ((i+1)*k) := by
    unfold blockTimes at ht
    exact ((geometry_mem_range _ _ _).mp ht).2
  obtain ⟨c,r,htr⟩ := geometry_trace_before G w t ((i+1)*k) hd hb hte
  rw [geometry_stack_length G w t r c htr] at hh
  omega

private theorem geometry_advance_preserves (M : Pushdown)
    (c d : M.Config) (a : Option Bit) (p : ℕ)
    (h : M.control.advance c a = some d) (hp : p ≤ c.tail.length) :
    ((c.top::c.tail).reverse).take p = ((d.top::d.tail).reverse).take p := by
  cases ht : M.table c.state c.top a with
  | none => simp [Pushdown.control,ht] at h
  | some o =>
    rcases o with ⟨q,l⟩
    cases hs : l ++ c.tail with
    | nil => simp [Pushdown.control,ht,hs] at h
    | cons x xs =>
      have he : (⟨q,x,xs⟩ : M.Config) = d := by
        simpa [Pushdown.control,ht,hs] using h
      subst d
      change ((c.top::c.tail).reverse).take p = ((x::xs).reverse).take p
      have hrev : (x::xs).reverse = c.tail.reverse ++ l.reverse := by
        rw [← hs,List.reverse_append]
      have hlen : p ≤ c.tail.reverse.length := by
        simpa only [List.length_reverse] using hp
      rw [List.reverse_cons,hrev,List.take_append_of_le_length hlen,
        List.take_append_of_le_length hlen]

private theorem geometry_preserved_step (G : PushdownGambler) (w : Word)
    (t p : ℕ) (he : ∃ c r, G.toPushdown.control.trace w (t+1) = some (c,r))
    (hp : p < (stackAt G w t).length) :
    (stackAt G w t).take p = (stackAt G w (t+1)).take p := by
  obtain ⟨d,u,hd⟩ := he
  obtain ⟨c,r,hc⟩ := Control.trace_exists_before G.toPushdown.control w
    (Nat.le_succ t) hd
  have hlen : p ≤ c.tail.length := by
    rw [geometry_stack_length G w t r c hc] at hp
    exact Nat.le_of_lt_succ hp
  rw [stackAt,hc,stackAt,hd]
  rcases Control.trace_adjacent_cases G.toPushdown.control w t c d r u hc hd with H | H
  · exact geometry_advance_preserves G.toPushdown c d none p H.2.1 hlen
  · obtain ⟨_,a,_,ha,_⟩ := H
    exact geometry_advance_preserves G.toPushdown c d (some a) p ha hlen

theorem compressor_preserved_cells (G : PushdownGambler) (w : Word)
    (s e p : ℕ) (hse : s ≤ e)
    (he : ∃ c r, G.toPushdown.control.trace w e = some (c,r))
    (hh : ∀ t, s ≤ t → t ≤ e → p < (stackAt G w t).length) :
    (stackAt G w s).take p = (stackAt G w e).take p := by
  have aux : ∀ n : ℕ,
      (∃ c r, G.toPushdown.control.trace w (s+n) = some (c,r)) →
      (∀ t, s ≤ t → t ≤ s+n → p < (stackAt G w t).length) →
      (stackAt G w s).take p = (stackAt G w (s+n)).take p := by
    intro n
    induction n with
    | zero => intro _ _; simp
    | succ n ih =>
      intro hn hh'
      obtain ⟨d,r,hd⟩ := hn
      have ht : s+n ≤ s+(n+1) := by omega
      have he' := Control.trace_exists_before G.toPushdown.control w ht hd
      have H := ih he' (fun t hs ht' => hh' t hs (ht'.trans ht))
      have hlast : s+n+1 = s+(n+1) := by omega
      have hstep := geometry_preserved_step G w (s+n) p
        (by rw [hlast]; exact ⟨d,r,hd⟩)
        (hh' (s+n) (Nat.le_add_right _ _) ht)
      rw [hlast] at hstep
      exact H.trans hstep
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le hse
  exact aux n he hh

theorem compressor_owner_cells (G : PushdownGambler) (w : Word)
    (k i j p : ℕ) (hd : G.toPushdown.control.Defined G.timing w)
    (hb : i*k ≤ w.length) (hj : j ≤ i)
    (ho : owner G w k i p = j) :
    (stackAt G w (snapshotClock G w (j*k))).take p =
      (stackAt G w (snapshotClock G w (i*k))).take p := by
  induction i generalizing j with
  | zero =>
    have h : j = 0 := by omega
    subst j
    rfl
  | succ i ih =>
    by_cases hj' : j = i+1
    · rw [hj']
    · have hji : j ≤ i := by omega
      have hp : p < minHeight G w k i := by
        by_contra! hh
        rw [owner,ite_eq_right (Nat.not_lt.mpr hh)] at ho
        exact hj' ho.symm
      rw [owner,ite_eq_left hp] at ho
      have hki : i*k ≤ (i+1)*k := Nat.mul_le_mul_right k (Nat.le_succ i)
      have H := ih j (hki.trans hb) hji ho
      have hclock := geometry_clock_block G w k i hd hb
      obtain ⟨c,hc⟩ := snapshotClock_trace G w ((i+1)*k) hb hd
      exact H.trans (compressor_preserved_cells G w _ _ p hclock
        ⟨c,_,hc⟩ (fun t ht ht' => hp.trans_le (block_minHeight_le_at G w k i t ht ht')))

private theorem geometry_origin_minHeight (G : PushdownGambler) (w : Word)
    (k i j p : ℕ) (hj : j < i) (ho : owner G w k i p = j+1) :
    minHeight G w k j ≤ p := by
  obtain ⟨d, rfl⟩ : ∃ d, i = j + 1 + d := ⟨i-(j+1), by omega⟩
  induction d with
  | zero =>
    rw [Nat.add_zero, owner] at ho
    split at ho
    next hp =>
      have h := compressor_owner_le_index G w k j p
      omega
    next hp => exact Nat.le_of_not_lt hp
  | succ d ih =>
    rw [Nat.add_succ, owner] at ho
    split at ho
    · exact ih (by omega) ho
    · omega

private theorem geometry_take_bound {A : Type} (l r : List A) (p : ℕ)
    (h : l.take p = r.take p) (hp : p ≤ r.length) : p ≤ l.length := by
  have hlen := congrArg List.length h
  rw [List.length_take, List.length_take_of_le hp] at hlen
  calc
    p = min p l.length := hlen.symm
    _ ≤ l.length := Nat.min_le_right _ _

theorem geometry_take_letter {A : Type} (l r : List A) (p t : ℕ)
    (h : l.take p = r.take p) (ht : t < p) : l[t]? = r[t]? := by
  have he := congrArg (fun v : List A => v[t]?) h
  simpa only [List.getElem?_take_of_lt ht] using he

theorem compressor_residue_position (G : PushdownGambler) (w : Word)
    (k i j p : ℕ) (hd : G.toPushdown.control.Defined G.timing w)
    (hb : (i+1)*k ≤ w.length) (hj : j < i)
    (hp : p ∈ slicePositions G w k i (j+1)) :
    minHeight G w k j ≤ p ∧
    p ≤ (stackAt G w (snapshotClock G w ((j+1)*k))).length ∧
    (stackAt G w (snapshotClock G w (i*k)))[p-1]? =
      (stackAt G w (snapshotClock G w ((j+1)*k)))[p-1]? := by
  have H := (geometry_slice_mem G w k i (j+1) p).mp hp
  have hiw : i*k ≤ w.length :=
    (Nat.mul_le_mul_right k (Nat.le_succ i)).trans hb
  have he := compressor_owner_cells G w k i (j+1) p hd hiw
    (Nat.succ_le_of_lt hj) H.2.2
  have hbound := geometry_take_bound _ _ p he H.2.1
  have hp1 := (compressor_minHeight_pos G w k i hd hb).trans H.1
  exact ⟨geometry_origin_minHeight G w k i j p hj H.2.2,hbound,
    (geometry_take_letter _ _ p (p-1) he (by omega)).symm⟩

theorem geometry_range_cells {A : Type} (l : List A)
    (a n : ℕ) (ha : 1 ≤ a) (hn : a-1+n ≤ l.length) :
    ((List.range' a n).filterMap fun p => l[p-1]?) = (l.drop (a-1)).take n := by
  induction n generalizing a with
  | zero => simp
  | succ n ih =>
    have hi : a-1 < l.length := by omega
    have hnext : (a+1)-1 = (a-1)+1 := by omega
    have ht := ih (a+1) (by omega) (by omega)
    rw [List.range'_succ, List.filterMap_cons, List.getElem?_eq_getElem hi, ht,
      hnext, List.drop_eq_getElem_cons hi]; rfl

theorem geometry_filterMap_congr {A B : Type} (l : List A)
    (f g : A → Option B) (h : ∀ a ∈ l, f a = g a) :
    l.filterMap f = l.filterMap g := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.filterMap_cons, List.filterMap_cons, h a (by simp),
      ih (fun b hb => h b (List.mem_cons_of_mem _ hb))]

private theorem geometry_filterMap_take_eq {A : Type} (ps : List ℕ)
    (l r : List A) (b : ℕ) (h : l.take b = r.take b)
    (hp : ∀ p ∈ ps, 1 ≤ p ∧ p ≤ b) :
    (ps.filterMap fun p => l[p-1]?) = (ps.filterMap fun p => r[p-1]?) := by
  apply geometry_filterMap_congr
  intro p hp'
  obtain ⟨hp1,hpb⟩ := hp p hp'
  exact geometry_take_letter l r b (p-1) h (by omega)

theorem geometry_owners_mem (G : PushdownGambler) (w : Word)
    (k i j : ℕ) :
    j ∈ compressorSliceOwners G w k i ↔
      j ≤ i ∧ slicePositions G w k i j ≠ [] := by
  unfold compressorSliceOwners
  rw [List.mem_filter, List.mem_range]
  cases h : slicePositions G w k i j <;> simp

theorem compressor_slice_partition (G : PushdownGambler) (w : Word)
    (k i : ℕ) (hd : G.toPushdown.control.Defined G.timing w)
    (hb : (i+1)*k ≤ w.length) :
    ((compressorSliceOwners G w k i).map
      (compressorSliceContent G w k i)).flatten =
        consumedSegment G w k i := by
  let l := stackAt G w (snapshotClock G w (i*k))
  let m := minHeight G w k i
  let os := compressorSliceOwners G w k i
  let F := slicePositions G w k i
  have hos : os.Pairwise (· < ·) := by
    unfold os compressorSliceOwners
    exact List.Pairwise.filter _ List.pairwise_lt_range
  have hsort : ((os.map F).flatten).Pairwise (· < ·) := by
    apply List.pairwise_flatten.mpr
    constructor
    · intro L hL
      obtain ⟨j,_,rfl⟩ := List.mem_map.mp hL
      exact geometry_slice_sorted G w k i j
    · rw [List.pairwise_map]
      apply hos.imp
      intro a b hab p hp q hq
      have ha := (geometry_slice_mem G w k i a p).mp hp
      have hh := (geometry_slice_mem G w k i b q).mp hq
      by_contra! hqp
      have ho := compressor_owner_monotone G w k i hqp
      rw [ha.2.2,hh.2.2] at ho
      exact (not_le_of_gt hab) ho
  have hflat : (os.map F).flatten = List.range' m (l.length+1-m) := by
    apply List.Pairwise.eq_of_mem_iff hsort List.pairwise_lt_range'
    intro p
    rw [List.mem_flatten,geometry_mem_range]
    constructor
    · rintro ⟨L,hL,hp⟩
      obtain ⟨j,_,rfl⟩ := List.mem_map.mp hL
      have H := (geometry_slice_mem G w k i j p).mp hp
      exact ⟨H.1,H.2.1⟩
    · rintro ⟨hp,hq⟩
      let j := owner G w k i p
      have hmem : p ∈ F j := (geometry_slice_mem G w k i j p).mpr ⟨hp,hq,rfl⟩
      have hj : j ∈ os := (geometry_owners_mem G w k i j).mpr
        ⟨compressor_owner_le_index G w k i p,List.ne_nil_of_mem hmem⟩
      exact ⟨F j,List.mem_map_of_mem hj,hmem⟩
  have hm : 1 ≤ m := compressor_minHeight_pos G w k i hd hb
  have hmh : m ≤ l.length := block_minHeight_le_at G w k i _ le_rfl
    (geometry_clock_block G w k i hd hb)
  have he : m-1+(l.length+1-m) = l.length := by omega
  have H := congrArg (List.filterMap (fun p : ℕ => l[p-1]?)) hflat
  rw [List.filterMap_flatten,List.map_map,geometry_range_cells l m _ hm he.le] at H
  change ((compressorSliceOwners G w k i).map (compressorSliceContent G w k i)).flatten =
    (l.drop (m-1)).take (l.length+1-m) at H
  have hlen : (l.drop (m-1)).length ≤ l.length+1-m := by
    rw [List.length_drop]
    omega
  rw [List.take_of_length_le hlen] at H
  exact H

theorem compressor_initial_slice (G : PushdownGambler) (w : Word)
    (k i : ℕ) (hd : G.toPushdown.control.Defined G.timing w)
    (hb : (i+1)*k ≤ w.length) :
    ∃ a b : Fin (G.start.tail.length+2),
      compressorSliceContent G w k i 0 =
        (((G.start.top :: G.start.tail).reverse).drop a.val).take b.val := by
  let ps := slicePositions G w k i 0
  let l := stackAt G w (snapshotClock G w (i*k))
  let l₀ := (G.start.top::G.start.tail).reverse
  by_cases hne : ps = []
  · refine ⟨⟨0,by omega⟩,⟨0,by omega⟩,?_⟩
    change (ps.filterMap fun p => l[p-1]?) = (l₀.drop 0).take 0
    simp [hne]
  · let a := ps.head?.getD 0
    let b := ps.getLast?.getD 0
    have H := geometry_slice_endpoints G w k i 0 hne
    change a ∈ ps ∧ b ∈ ps ∧ ∀ p ∈ ps, a ≤ p ∧ p ≤ b at H
    have ha := (geometry_slice_mem G w k i 0 a).mp H.1
    have hb' := (geometry_slice_mem G w k i 0 b).mp H.2.1
    have ha1 := (compressor_minHeight_pos G w k i hd hb).trans ha.1
    have hiw := (Nat.mul_le_mul_right k (Nat.le_succ i)).trans hb
    have he := compressor_owner_cells G w k i 0 b hd hiw (Nat.zero_le _) hb'.2.2
    have hzero : stackAt G w (snapshotClock G w (0*k)) = l₀ := by
      simpa only [Nat.zero_mul,compressor_snapshotClock_zero] using
        (show stackAt G w 0 = l₀ from rfl)
    rw [hzero] at he
    have hbl : b ≤ l₀.length := geometry_take_bound _ _ _ he hb'.2.1
    have hl₀ : l₀.length = G.start.tail.length+1 := by simp [l₀]
    have hab := (H.2.2 b H.2.1).1
    have hR := (compressor_slice_positions_range G w k i 0 hne).2
    change ps = List.range' a (b+1-a) at hR
    refine ⟨⟨a-1,by omega⟩,⟨b+1-a,by omega⟩,?_⟩
    change (ps.filterMap fun p => l[p-1]?) = (l₀.drop (a-1)).take (b+1-a)
    calc
      _ = (ps.filterMap fun p => l₀[p-1]?) :=
        geometry_filterMap_take_eq ps l l₀ b he.symm
          (fun p hp => ⟨ha1.trans (H.2.2 p hp).1,(H.2.2 p hp).2⟩)
      _ = _ := by
        rw [hR]
        exact geometry_range_cells l₀ a _ ha1 (by omega)

theorem compressor_lastVisit_spec (G : PushdownGambler) (w : Word)
    (k j p : ℕ) (hd : G.toPushdown.control.Defined G.timing w)
    (hb : (j+1)*k ≤ w.length) (hp : minHeight G w k j ≤ p) :
    let s := snapshotClock G w (j*k)
    let e := snapshotClock G w ((j+1)*k)
    let t := lastVisit G w k j p
    s ≤ t ∧ t ≤ e ∧ (stackAt G w t).length ≤ p ∧
      ∀ u, t < u → u ≤ e → p < (stackAt G w u).length := by
  let s := snapshotClock G w (j*k)
  let e := snapshotClock G w ((j+1)*k)
  let L := (blockTimes G w k j).filter (fun t => decide ((stackAt G w t).length ≤ p))
  let t := lastVisit G w k j p
  change s ≤ t ∧ t ≤ e ∧ (stackAt G w t).length ≤ p ∧
    ∀ u, t < u → u ≤ e → p < (stackAt G w u).length
  have hc := geometry_clock_block G w k j hd hb
  obtain ⟨u,hu,hu'⟩ := exists_blockTime_height_le G w k j p hc hp
  have huL : u ∈ L := List.mem_filter.mpr ⟨hu,decide_eq_true hu'⟩
  have hn : L ≠ [] := List.ne_nil_of_mem huL
  have ht : t = L.getLast hn := by
    change L.getLast?.getD 0 = _
    simp only [List.getLast?_eq_some_getLast hn,Option.getD_some]
  have htL : t ∈ L := by rw [ht]; exact List.getLast_mem hn
  have H := List.mem_filter.mp htL
  have htB : t ∈ List.range' s (e+1-s) := H.1
  have ht' := (geometry_mem_range s e t).mp htB
  refine ⟨ht'.1,ht'.2,of_decide_eq_true H.2,?_⟩
  intro v htv hve
  by_contra! hv
  have hvB : v ∈ blockTimes G w k j :=
    (geometry_mem_range s e v).mpr ⟨ht'.1.trans htv.le,hve⟩
  have hvL : v ∈ L := List.mem_filter.mpr ⟨hvB,decide_eq_true hv⟩
  have hsort : L.Pairwise (· ≤ ·) := by
    unfold L
    apply List.Pairwise.filter
    unfold blockTimes
    exact List.pairwise_le_range'
  have hle : v ≤ t := by rw [ht]; exact hsort.rel_getLast hvL
  exact (not_le_of_gt htv) hle

theorem compressor_height_step (G : PushdownGambler) (w : Word)
    (t E : ℕ) (he : ∃ c r, G.toPushdown.control.trace w E = some (c,r))
    (ht : t+1 ≤ E) :
    (stackAt G w (t+1)).length ≤
      (stackAt G w t).length + replacementBound G.toPushdown := by
  obtain ⟨z,v,hz⟩ := he
  obtain ⟨d,u,hd⟩ := Control.trace_exists_before G.toPushdown.control w ht hz
  obtain ⟨c,r,hc⟩ := Control.trace_exists_before G.toPushdown.control w
    (Nat.le_succ t) hd
  rw [geometry_stack_length G w (t+1) u d hd,geometry_stack_length G w t r c hc]
  rcases Control.trace_adjacent_cases G.toPushdown.control w t c d r u hc hd with H | H
  · exact advance_height_le G.toPushdown c d none H.2.1
  · obtain ⟨_,a,_,ha,_⟩ := H
    exact advance_height_le G.toPushdown c d (some a) ha

theorem geometry_slice_end_data (G : PushdownGambler) (w : Word)
    (k i j : ℕ) (hd : G.toPushdown.control.Defined G.timing w)
    (hb : (i+1)*k ≤ w.length) (hj : j < i)
    (hne : slicePositions G w k i (j+1) ≠ []) :
    let ps := slicePositions G w k i (j+1)
    let a := ps.head?.getD 0
    let b := ps.getLast?.getD 0
    a ≤ b ∧ minHeight G w k j ≤ a ∧ minHeight G w k j ≤ b ∧
      b ≤ (stackAt G w (snapshotClock G w ((j+1)*k))).length := by
  have H := geometry_slice_endpoints G w k i (j+1) hne
  have ha := compressor_residue_position G w k i j _ hd hb hj H.1
  have hc := compressor_residue_position G w k i j _ hd hb hj H.2.1
  exact ⟨(H.2.2 _ H.2.1).1,ha.1,hc.1,hc.2.1⟩

theorem geometry_origin_word_bound (w : Word) (k i j : ℕ)
    (hb : (i+1)*k ≤ w.length) (hj : j < i) : (j+1)*k ≤ w.length :=
  (Nat.mul_le_mul_right k (Nat.succ_le_succ hj.le)).trans hb

theorem geometry_cursor_of_trace (G : PushdownGambler) (w : Word)
    (t r : ℕ) (c : G.toPushdown.Config)
    (h : G.toPushdown.control.trace w t = some (c,r)) :
    cursorAt G w t = r := by simp [cursorAt,h]

theorem geometry_cursor_mono (G : PushdownGambler) (w : Word)
    (s t : ℕ) (hst : s ≤ t)
    (ht : ∃ c r, G.toPushdown.control.trace w t = some (c,r)) :
    cursorAt G w s ≤ cursorAt G w t := by
  obtain ⟨c,r,hc⟩ := ht
  obtain ⟨d,u,hd⟩ := Control.trace_exists_before G.toPushdown.control w hst hc
  rw [geometry_cursor_of_trace G w s u d hd, geometry_cursor_of_trace G w t r c hc]
  exact Control.trace_rank_order G.toPushdown.control w hst hd hc



end
end Agafonov.Algthermo.Storage
