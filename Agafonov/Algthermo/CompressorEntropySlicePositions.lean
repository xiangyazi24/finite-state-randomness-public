module
public import Agafonov.Algthermo.CompressorEntropyGeometry
public import Agafonov.Algthermo.PushdownCompression
public import Agafonov.Algthermo.PushdownSliceOrder
public import Agafonov.Algthermo.PushdownSilentClock
public import Mathlib.Data.List.Sort
@[expose] public section

/-!
# Slice time and height bounds for compressor entropy

Bounds on the times and stack heights at which the slices of a finite word begin and end.
-/

namespace Agafonov.Algthermo.Storage

open scoped BigOperators Classical

noncomputable section

theorem compressor_slice_time_bounds (G : PushdownGambler) (w : Word)
    (k i j : ℕ) (hd : G.toPushdown.control.Defined G.timing w)
    (hb : (i+1)*k ≤ w.length) (hj : j < i)
    (hne : slicePositions G w k i (j+1) ≠ []) :
    let s := compressorSliceBegin G w k i j
    let e := compressorSliceEnd G w k i j
    snapshotClock G w (j*k) ≤ s ∧ s ≤ e ∧
      e ≤ snapshotClock G w ((j+1)*k) := by
  let ps := slicePositions G w k i (j+1)
  let a := ps.head?.getD 0
  let b := ps.getLast?.getD 0
  let s := lastVisit G w k j a
  let t := lastVisit G w k j b
  let E := snapshotClock G w ((j+1)*k)
  change snapshotClock G w (j*k) ≤ s ∧ s ≤ min (t+1) E ∧ min (t+1) E ≤ E
  have H := geometry_slice_end_data G w k i j hd hb hj hne
  have hjw := geometry_origin_word_bound w k i j hb hj
  have ha := compressor_lastVisit_spec G w k j a hd hjw H.2.1
  have ht := lastVisit_mono_height G w k j H.1
  exact ⟨ha.1,le_min (ht.trans (Nat.le_succ t)) ha.2.1,min_le_right _ _⟩

theorem compressor_slice_height_bounds (G : PushdownGambler) (w : Word)
    (k i j : ℕ) (hd : G.toPushdown.control.Defined G.timing w)
    (hb : (i+1)*k ≤ w.length) (hj : j < i)
    (hne : slicePositions G w k i (j+1) ≠ []) :
    let ps := slicePositions G w k i (j+1)
    let a := ps.head?.getD 0
    let b := ps.getLast?.getD 0
    let s := compressorSliceBegin G w k i j
    let e := compressorSliceEnd G w k i j
    let h := (stackAt G w s).length
    let B := replacementBound G.toPushdown+2
    h ≤ a ∧ a-h < B ∧ b ≤ (stackAt G w e).length ∧
      (stackAt G w e).length-b < B ∧
      (∀ t, s ≤ t → t ≤ e → h ≤ (stackAt G w t).length) := by
  let ps := slicePositions G w k i (j+1)
  let a := ps.head?.getD 0
  let b := ps.getLast?.getD 0
  let s := lastVisit G w k j a
  let t := lastVisit G w k j b
  let E := snapshotClock G w ((j+1)*k)
  let e := min (t+1) E
  let h := (stackAt G w s).length
  let B := replacementBound G.toPushdown+2
  change h ≤ a ∧ a-h < B ∧ b ≤ (stackAt G w e).length ∧
    (stackAt G w e).length-b < B ∧
    (∀ u, s ≤ u → u ≤ e → h ≤ (stackAt G w u).length)
  have H := geometry_slice_end_data G w k i j hd hb hj hne
  change a ≤ b ∧ minHeight G w k j ≤ a ∧ minHeight G w k j ≤ b ∧
    b ≤ (stackAt G w E).length at H
  have hjw := geometry_origin_word_bound w k i j hb hj
  have ha := compressor_lastVisit_spec G w k j a hd hjw H.2.1
  have ht := compressor_lastVisit_spec G w k j b hd hjw H.2.2.1
  change snapshotClock G w (j*k) ≤ s ∧ s ≤ E ∧ h ≤ a ∧
    (∀ u, s < u → u ≤ E → a < (stackAt G w u).length) at ha
  change snapshotClock G w (j*k) ≤ t ∧ t ≤ E ∧ (stackAt G w t).length ≤ b ∧
    (∀ u, t < u → u ≤ E → b < (stackAt G w u).length) at ht
  obtain ⟨c,hc⟩ := snapshotClock_trace G w ((j+1)*k) hjw hd
  have htr : ∃ c r, G.toPushdown.control.trace w E = some (c,r) := ⟨c,_,hc⟩
  have hB : 0 < B := by dsimp only [B]; omega
  have hstart : a-h < B := by
    by_cases hs : s = E
    · have hbS : b ≤ (stackAt G w s).length := by
        rw [hs]
        exact H.2.2.2
      have hEq : h = a := le_antisymm ha.2.2.1 (H.1.trans hbS)
      rw [hEq,Nat.sub_self]
      exact hB
    · have hs' : s+1 ≤ E := by have := ha.2.1; omega
      have hlow := ha.2.2.2 (s+1) (Nat.lt_succ_self s) hs'
      have hstep := compressor_height_step G w s E htr hs'
      change (stackAt G w (s+1)).length ≤ h+replacementBound G.toPushdown at hstep
      dsimp only [B]
      omega
  have hend : b ≤ (stackAt G w e).length ∧ (stackAt G w e).length-b < B := by
    by_cases ht' : t+1 ≤ E
    · have he : e = t+1 := min_eq_left ht'
      have hlow := ht.2.2.2 (t+1) (Nat.lt_succ_self t) ht'
      have hstep := compressor_height_step G w t E htr ht'
      rw [he]
      refine ⟨hlow.le,?_⟩
      dsimp only [B]
      have hupper := ht.2.2.1
      omega
    · have hEq : t = E := by have := ht.2.1; omega
      have he : e = E := min_eq_right (by omega)
      rw [he]
      have hupper : (stackAt G w E).length ≤ b := by
        rw [← hEq]
        exact ht.2.2.1
      exact ⟨H.2.2.2,by rw [Nat.sub_eq_zero_of_le hupper]; exact hB⟩
  refine ⟨ha.2.2.1,hstart,hend.1,hend.2,?_⟩
  intro u hsu hue
  by_cases hu : u = s
  · subst u
    exact le_rfl
  · exact ha.2.2.1.trans
      (ha.2.2.2 u (lt_of_le_of_ne hsu (Ne.symm hu)) (hue.trans (min_le_right _ _))).le

theorem compressor_slice_rank_bounds (G : PushdownGambler) (w : Word)
    (k i j : ℕ) (hd : G.toPushdown.control.Defined G.timing w)
    (hb : (i+1)*k ≤ w.length) (hj : j < i)
    (hne : slicePositions G w k i (j+1) ≠ []) :
    let u := cursorAt G w (compressorSliceBegin G w k i j)
    let v := cursorAt G w (compressorSliceEnd G w k i j)
    j*k ≤ u ∧ u ≤ v ∧ v ≤ (j+1)*k ∧
      (compressorSliceInput G w k i j).length = v-u := by
  let s := compressorSliceBegin G w k i j
  let e := compressorSliceEnd G w k i j
  let u := cursorAt G w s
  let v := cursorAt G w e
  change j*k ≤ u ∧ u ≤ v ∧ v ≤ (j+1)*k ∧
    (compressorSliceInput G w k i j).length = v-u
  have H := compressor_slice_time_bounds G w k i j hd hb hj hne
  change snapshotClock G w (j*k) ≤ s ∧ s ≤ e ∧ e ≤ snapshotClock G w ((j+1)*k) at H
  have hjw := geometry_origin_word_bound w k i j hb hj
  have hjw' := (Nat.mul_le_mul_right k (Nat.le_succ j)).trans hjw
  obtain ⟨c,hc⟩ := snapshotClock_trace G w (j*k) hjw' hd
  obtain ⟨d,hd'⟩ := snapshotClock_trace G w ((j+1)*k) hjw hd
  have hs := Control.trace_exists_before G.toPushdown.control w (H.2.1.trans H.2.2) hd'
  have he := Control.trace_exists_before G.toPushdown.control w H.2.2 hd'
  have hlow := geometry_cursor_mono G w _ _ H.1 hs
  have hmid := geometry_cursor_mono G w s e H.2.1 he
  have hupp := geometry_cursor_mono G w e _ H.2.2 ⟨d,_,hd'⟩
  rw [geometry_cursor_of_trace G w _ _ c hc] at hlow
  rw [geometry_cursor_of_trace G w _ _ d hd'] at hupp
  refine ⟨hlow,hmid,hupp,?_⟩
  change ((w.drop u).take (v-u)).length = v-u
  rw [List.length_take,List.length_drop]
  exact min_eq_left (Nat.sub_le_sub_right (hupp.trans hjw) u)

theorem compressor_slice_reconstruction (G : PushdownGambler) (w : Word)
    (k i j : ℕ) (hd : G.toPushdown.control.Defined G.timing w)
    (hb : (i+1)*k ≤ w.length) (hj : j < i)
    (hne : slicePositions G w k i (j+1) ≠ []) :
    let ps := slicePositions G w k i (j+1)
    let s := compressorSliceBegin G w k i j
    let e := compressorSliceEnd G w k i j
    let c := compressorTraceConfig G w s
    let x := compressorSliceInput G w k i j
    let off := ps.head?.getD 0 - (stackAt G w s).length
    let trim := (stackAt G w e).length - ps.getLast?.getD 0
    ∃ d : G.toPushdown.Config,
      (localControl G.toPushdown c.state c.top).trace x (e-s) =
        some (d,x.length) ∧
      compressorSliceContent G w k i (j+1) =
        (((d.top :: d.tail).reverse).take (d.tail.length+1-trim)).drop off := by
  let M := G.toPushdown
  let ps := slicePositions G w k i (j+1)
  let s := compressorSliceBegin G w k i j
  let e := compressorSliceEnd G w k i j
  let c := compressorTraceConfig G w s
  let x := compressorSliceInput G w k i j
  let a := ps.head?.getD 0
  let b := ps.getLast?.getD 0
  let u := cursorAt G w s
  let v := cursorAt G w e
  let E := snapshotClock G w ((j+1)*k)
  let t := lastVisit G w k j b
  let startHeight := (stackAt G w s).length
  let off := a - startHeight
  let trim := (stackAt G w e).length - b
  change ∃ d : M.Config,
    (localControl M c.state c.top).trace x (e-s) =
      some (d,x.length) ∧
    compressorSliceContent G w k i (j+1) =
      (((d.top :: d.tail).reverse).take (d.tail.length+1-trim)).drop off
  have hTime := compressor_slice_time_bounds G w k i j hd hb hj hne
  change snapshotClock G w (j*k) ≤ s ∧ s ≤ e ∧ e ≤ E at hTime
  have hEnd := geometry_origin_word_bound w k i j hb hj
  have hData := geometry_slice_end_data G w k i j hd hb hj hne
  change a ≤ b ∧ minHeight G w k j ≤ a ∧ minHeight G w k j ≤ b ∧
    b ≤ (stackAt G w E).length at hData
  have hEnds := geometry_slice_endpoints G w k i (j+1) hne
  change a ∈ ps ∧ b ∈ ps ∧ (∀ q ∈ ps, a ≤ q ∧ q ≤ b) at hEnds
  have hRange := (compressor_slice_positions_range G w k i (j+1) hne).2
  change ps = List.range' a (b+1-a) at hRange
  have hMinPos := compressor_minHeight_pos G w k i hd hb
  have hSliceA := (geometry_slice_mem G w k i (j+1) a).mp hEnds.1
  have ha1 : 1 ≤ a := hMinPos.trans hSliceA.1
  have hRank := compressor_slice_rank_bounds G w k i j hd hb hj hne
  change j*k ≤ u ∧ u ≤ v ∧ v ≤ (j+1)*k ∧ x.length = v-u at hRank
  obtain ⟨cE,hTraceE⟩ := snapshotClock_trace G w ((j+1)*k) hEnd hd
  obtain ⟨cEnd,rEnd,hTraceEnd⟩ :=
    Control.trace_exists_before M.control w hTime.2.2 hTraceE
  obtain ⟨cStart,rStart,hTraceStart⟩ :=
    Control.trace_exists_before M.control w
      (hTime.2.1.trans hTime.2.2) hTraceE
  change G.toPushdown.control.trace w s = some (cStart,rStart) at hTraceStart
  have hu : u = rStart := by
    change cursorAt G w s = rStart
    exact geometry_cursor_of_trace G w s rStart cStart hTraceStart
  have hv : v = rEnd := by
    change cursorAt G w e = rEnd
    exact geometry_cursor_of_trace G w e rEnd cEnd hTraceEnd
  have hcfg : c = cStart := by
    change ((G.toPushdown.control.trace w s).map Prod.fst).getD G.start = cStart
    rw [hTraceStart]
    rfl
  have hTraceStart' : M.control.trace w s = some (c,rStart) := by
    rw [hcfg]
    exact hTraceStart
  let c0 : M.Config := ⟨c.state,c.top,[]⟩
  have hbase : M.addStackTail c0 c.tail = c := by
    simp [Pushdown.addStackTail, c0]
    cases c
    rfl
  have hstartGlobal : M.control.trace w s =
      some (M.addStackTail c0 c.tail,u) := by
    rw [hbase]
    simpa [hu] using hTraceStart'
  have huLen : u ≤ w.length :=
    (hRank.2.1.trans hRank.2.2.1).trans hEnd
  let preWord := w.take u
  let suffixWord := w.drop u
  have hpreLen : preWord.length = u := by
    exact List.length_take_of_le huLen
  have hword : preWord ++ suffixWord = w := by
    simp [preWord,suffixWord]
  have hstart : M.control.trace (preWord ++ suffixWord) s =
      some (M.addStackTail c0 c.tail,preWord.length) := by
    simpa [hword,hpreLen] using hstartGlobal
  have hStartHeight : startHeight = c.tail.length+1 := by
    change (stackAt G w s).length = c.tail.length + 1
    exact geometry_stack_length G w s rStart c hTraceStart'
  have hHeight := compressor_slice_height_bounds G w k i j hd hb hj hne
  change startHeight ≤ a ∧ a-startHeight < replacementBound M+2 ∧
    b ≤ (stackAt G w e).length ∧
    (stackAt G w e).length-b < replacementBound M+2 ∧
    (∀ z, s ≤ z → z ≤ e → startHeight ≤ (stackAt G w z).length) at hHeight
  rcases hHeight with ⟨hStartLeA,_,hbl,_,hmin⟩
  have hkeep : ∀ l ≤ e-s, ∀ z r,
      M.control.trace (preWord ++ suffixWord) (s+l) = some (z,r) →
        c.tail.length ≤ z.tail.length := by
    intro l hl z r hz
    have hz' : M.control.trace w (s+l) = some (z,r) := by
      simpa [hword] using hz
    have hstack : (stackAt G w (s+l)).length = z.tail.length+1 := by
      exact geometry_stack_length G w (s+l) r z hz'
    have hlow := hmin (s+l) (by omega) (by omega)
    rw [hStartHeight] at hlow
    rw [hstack] at hlow
    omega
  have hrank : u + (v-u) = rEnd := by
    rw [← hv]
    omega
  have hEndStrip : M.control.trace (preWord ++ suffixWord) (s+(e-s)) =
      some (cEnd,preWord.length+(v-u)) := by
    have htimeEq : s+(e-s) = e := by omega
    rw [hword,htimeEq,hpreLen,hrank]
    exact hTraceEnd
  obtain ⟨d,hlocalSuffix,hcfgEnd⟩ :=
    M.trace_append_strip c0 c.tail preWord suffixWord s hstart (e-s)
      hkeep cEnd (v-u) hEndStrip
  have hlocalSuffix' :
      (localControl M c.state c.top).trace suffixWord (e-s) = some (d,v-u) := by
    simpa [Pushdown.rebasedControl,localControl,c0] using hlocalSuffix
  have hletters : ∀ q < v-u, suffixWord[q]? = x[q]? := by
    intro q hq
    change (w.drop u)[q]? = ((w.drop u).take (v-u))[q]?
    simp only [List.getElem?_take_of_lt hq]
  have hlocalInput :
      (localControl M c.state c.top).trace x (e-s) = some (d,x.length) := by
    have htrans := Control.trace_transfer_of_rank
      (localControl M c.state c.top) suffixWord x (e-s) d (v-u)
      hlocalSuffix' hletters
    simpa [hRank.2.2.2] using htrans
  let L := stackAt G w e
  have hstackE : L = c.tail.reverse ++ (d.top :: d.tail).reverse := by
    dsimp [L,stackAt]
    rw [hTraceEnd,hcfgEnd]
    simp [Pushdown.addStackTail,List.reverse_append]
  have hglobalLen : L.length = c.tail.length + (d.tail.length+1) := by
    rw [hstackE]
    simp
  have hLast := compressor_lastVisit_spec G w k j b hd hEnd hData.2.2.1
  change snapshotClock G w (j*k) ≤ t ∧ t ≤ E ∧
    (stackAt G w t).length ≤ b ∧
    (∀ z, t < z → z ≤ E → b < (stackAt G w z).length) at hLast
  have hPres' : (stackAt G w e).take b = (stackAt G w E).take b := by
    by_cases htcut : t+1 ≤ E
    · have htcut' : lastVisit G w k j (ps.getLast?.getD 0)+1 ≤
          snapshotClock G w ((j+1)*k) := by
        simpa [t,E,b,ps] using htcut
      have heq : e = t+1 := by
        dsimp [e,compressorSliceEnd]
        exact min_eq_left htcut'
      apply compressor_preserved_cells G w e E b
      · rw [heq]
        exact htcut
      · exact ⟨cE,_,hTraceE⟩
      · intro z hsz hze
        have htz : t < z := by rw [heq] at hsz; omega
        exact hLast.2.2.2 z htz hze
    · have htE : t = E := by omega
      have heq : e = E := by
        dsimp [e,compressorSliceEnd]
        have hLE : snapshotClock G w ((j+1)*k) ≤
            lastVisit G w k j (ps.getLast?.getD 0)+1 := by
          simpa [t,E,b,ps] using (show E ≤ t+1 by omega)
        exact min_eq_right hLE
      simp [heq]
  have hPres : L.take b = (stackAt G w E).take b := by
    exact hPres'
  have hlettersEnd : ∀ p, p ∈ ps →
      (stackAt G w (snapshotClock G w (i*k)))[p-1]? = L[p-1]? := by
    intro p hp
    have hres := compressor_residue_position G w k i j p hd hb hj hp
    have hpos := hEnds.2.2 p hp
    have hpOne : 1 ≤ p := le_trans ha1 hpos.1
    have hTake := geometry_take_letter L (stackAt G w E) b (p-1) hPres (by omega)
    exact hres.2.2.trans hTake.symm
  have hcontent : compressorSliceContent G w k i (j+1) =
      ps.filterMap (fun p => L[p-1]?) := by
    change (ps.filterMap fun p =>
      (stackAt G w (snapshotClock G w (i*k)))[p-1]?) =
        ps.filterMap (fun p => L[p-1]?)
    apply geometry_filterMap_congr
    exact hlettersEnd
  have hblL : b ≤ L.length := by simpa [L] using hbl
  have hcontentRange : compressorSliceContent G w k i (j+1) =
      (L.drop (a-1)).take (b+1-a) := by
    rw [hcontent,hRange]
    exact geometry_range_cells L a (b+1-a) ha1 (by omega)
  have hBaseLen : c.tail.length = startHeight-1 := by
    rw [hStartHeight]
    omega
  have hdropBase : c.tail.reverse.drop (a-1) = [] := by
    apply List.drop_eq_nil_of_le
    rw [List.length_reverse,hBaseLen]
    omega
  have hshift : (a-1) - c.tail.reverse.length = off := by
    rw [List.length_reverse,hBaseLen]
    dsimp [off]
    omega
  have hdrop : L.drop (a-1) = (d.top :: d.tail).reverse.drop off := by
    rw [hstackE,List.drop_append,hdropBase,List.nil_append,hshift]
  have htrim : trim = L.length-b := by rfl
  have htakeLen : off + (b+1-a) = d.tail.length+1-trim := by
    dsimp [off]
    rw [htrim,hglobalLen,hStartHeight]
    omega
  have hcontentSettled : compressorSliceContent G w k i (j+1) =
      (((d.top :: d.tail).reverse).take (d.tail.length+1-trim)).drop off := by
    calc
      compressorSliceContent G w k i (j+1) = (L.drop (a-1)).take (b+1-a) := hcontentRange
      _ = (((d.top :: d.tail).reverse).drop off).take (b+1-a) := by rw [hdrop]
      _ = (((d.top :: d.tail).reverse).take (off+(b+1-a))).drop off := by rw [List.take_drop]
      _ = _ := by rw [htakeLen]
  exact ⟨d,hlocalInput,hcontentSettled⟩

theorem compressor_slice_paid_ranks (G : PushdownGambler) (w : Word)
    (k i j : ℕ) (hne : slicePositions G w k i (j+1) ≠ []) :
    slicePaidRanks G w k i j =
      Finset.Ico (cursorAt G w (compressorSliceBegin G w k i j)+1)
        (cursorAt G w (compressorSliceEnd G w k i j)) := by
  unfold slicePaidRanks compressorSliceBegin compressorSliceEnd
  dsimp only
  simp only [List.head?_eq_some_head hne,List.getLast?_eq_some_getLast hne,Option.getD_some]

private theorem geometry_positive_mem (G : PushdownGambler) (w : Word)
    (k N : ℕ) (p : ℕ × ℕ) (hp : p ∈ compressorPositiveSlices G w k N) :
    p.1 < N ∧ p.2 < p.1 ∧ slicePositions G w k p.1 (p.2+1) ≠ [] := by
  have H := Finset.mem_filter.mp hp
  exact ⟨Finset.mem_range.mp (Finset.mem_product.mp H.1).1,H.2.1,H.2.2⟩

private theorem geometry_positive_word_bound (G : PushdownGambler) (w : Word)
    (k N : ℕ) (hw : w.length = N*k) (p : ℕ × ℕ)
    (hp : p ∈ compressorPositiveSlices G w k N) : (p.1+1)*k ≤ w.length := by
  rw [hw]
  exact Nat.mul_le_mul_right k (Nat.succ_le_of_lt (geometry_positive_mem G w k N p hp).1)

theorem compressor_slice_interiors_disjoint (G : PushdownGambler)
    (w : Word) (k N : ℕ) (hw : w.length = N*k)
    (hd : G.toPushdown.control.Defined G.timing w)
    (p q : ℕ × ℕ) (hp : p ∈ compressorPositiveSlices G w k N)
    (hq : q ∈ compressorPositiveSlices G w k N) (hne : p ≠ q) :
    Disjoint (compressorSliceInterior G w k p.1 p.2)
      (compressorSliceInterior G w k q.1 q.2) := by
  have hp' := geometry_positive_mem G w k N p hp
  have hq' := geometry_positive_mem G w k N q hq
  have hpb := geometry_positive_word_bound G w k N hw p hp
  have hqb := geometry_positive_word_bound G w k N hw q hq
  have hpt := compressor_slice_time_bounds G w k p.1 p.2 hd hpb hp'.2.1 hp'.2.2
  have hqt := compressor_slice_time_bounds G w k q.1 q.2 hd hqb hq'.2.1 hq'.2.2
  apply Finset.disjoint_left.mpr
  intro r hpr hqr
  change r ∈ Finset.Ico (compressorSliceBegin G w k p.1 p.2+1)
    (compressorSliceEnd G w k p.1 p.2) at hpr
  change r ∈ Finset.Ico (compressorSliceBegin G w k q.1 q.2+1)
    (compressorSliceEnd G w k q.1 q.2) at hqr
  obtain ⟨hpl,hpu⟩ := Finset.mem_Ico.mp hpr
  obtain ⟨hql,hqu⟩ := Finset.mem_Ico.mp hqr
  by_cases h : p.2 = q.2
  · rcases p with ⟨i,j⟩
    rcases q with ⟨i',j'⟩
    change j = j' at h
    subst j'
    have hi : i ≠ i' := by intro he; subst i'; exact hne rfl
    rcases lt_or_gt_of_ne hi with hlt | hlt
    · have ha := (geometry_slice_endpoints G w k i (j+1) hp'.2.2).1
      have hb := (geometry_slice_endpoints G w k i' (j+1) hq'.2.2).2.1
      have hpos := slice_positions_later_below G w k i i' (j+1) _ _ hlt ha hb
      have hlast := lastVisit_mono_height G w k j (hpos.1.le.trans hpos.2)
      have hend : compressorSliceEnd G w k i' j ≤ compressorSliceBegin G w k i j+1 :=
        (min_le_left _ _).trans (Nat.succ_le_succ hlast)
      exact (not_lt_of_ge (hend.trans hpl)) hqu
    · have ha := (geometry_slice_endpoints G w k i' (j+1) hq'.2.2).1
      have hb := (geometry_slice_endpoints G w k i (j+1) hp'.2.2).2.1
      have hpos := slice_positions_later_below G w k i' i (j+1) _ _ hlt ha hb
      have hlast := lastVisit_mono_height G w k j (hpos.1.le.trans hpos.2)
      have hend : compressorSliceEnd G w k i j ≤ compressorSliceBegin G w k i' j+1 :=
        (min_le_left _ _).trans (Nat.succ_le_succ hlast)
      exact (not_lt_of_ge (hend.trans hql)) hpu
  · rcases lt_or_gt_of_ne h with hlt | hlt
    · have hmul := Nat.mul_le_mul_right k (Nat.succ_le_of_lt hlt)
      have hqend : q.2*k ≤ w.length :=
        (Nat.mul_le_mul_right k (Nat.le_succ q.2)).trans
          (geometry_origin_word_bound w k q.1 q.2 hqb hq'.2.1)
      have hc := snapshotClock_mono_of_defined G w hd hmul hqend
      have he := hpt.2.2.trans (hc.trans hqt.1)
      exact (not_lt_of_ge (he.trans ((Nat.le_succ _).trans hql))) hpu
    · have hmul := Nat.mul_le_mul_right k (Nat.succ_le_of_lt hlt)
      have hpend : p.2*k ≤ w.length :=
        (Nat.mul_le_mul_right k (Nat.le_succ p.2)).trans
          (geometry_origin_word_bound w k p.1 p.2 hpb hp'.2.1)
      have hc := snapshotClock_mono_of_defined G w hd hmul hpend
      have he := hqt.2.2.trans (hc.trans hpt.1)
      exact (not_lt_of_ge (he.trans ((Nat.le_succ _).trans hpl))) hqu

theorem compressor_positive_slice_count (G : PushdownGambler) (w : Word)
    (k N : ℕ) :
    (compressorPositiveSlices G w k N).card ≤
      ∑ i ∈ Finset.range N, (compressorSliceOwners G w k i).length := by
  classical
  let S := compressorPositiveSlices G w k N
  let T := (Finset.range N).sigma (fun i => (compressorSliceOwners G w k i).toFinset)
  let f : ℕ × ℕ → (Σ _ : ℕ, ℕ) := fun p => ⟨p.1,p.2+1⟩
  have hmap : Set.MapsTo f (↑S : Set (ℕ × ℕ)) (↑T : Set (Σ _ : ℕ, ℕ)) := by
    intro p hp
    have H := geometry_positive_mem G w k N p hp
    change f p ∈ T
    apply Finset.mem_sigma.mpr
    exact ⟨Finset.mem_range.mpr H.1,List.mem_toFinset.mpr
      ((geometry_owners_mem G w k p.1 (p.2+1)).mpr
        ⟨Nat.succ_le_of_lt H.2.1,H.2.2⟩)⟩
  have hinj : Set.InjOn f (↑S : Set (ℕ × ℕ)) := by
    intro p _ q _ h
    apply Prod.ext
    · exact congrArg Sigma.fst h
    · exact Nat.succ.inj (congrArg (fun x : Σ _ : ℕ, ℕ => x.2) h)
  calc
    _ ≤ T.card := Finset.card_le_card_of_injOn f hmap hinj
    _ = ∑ i ∈ Finset.range N, (compressorSliceOwners G w k i).toFinset.card :=
      Finset.card_sigma _ _
    _ ≤ _ := Finset.sum_le_sum (fun i _ =>
      List.toFinset_card_le (compressorSliceOwners G w k i))

theorem compressor_slice_duration_sum (G : PushdownGambler) (w : Word)
    (k N : ℕ) (hw : w.length = N*k)
    (hd : G.toPushdown.control.Defined G.timing w) :
    (∑ p ∈ compressorPositiveSlices G w k N,
      compressorSliceDuration G w k p.1 p.2) ≤
      snapshotClock G w w.length + 2*N := by
  classical
  let S := compressorPositiveSlices G w k N
  let A := fun p : ℕ × ℕ => compressorSliceInterior G w k p.1 p.2
  have hdis : (↑S : Set (ℕ × ℕ)).PairwiseDisjoint A := by
    intro p hp q hq hn
    exact compressor_slice_interiors_disjoint G w k N hw hd p q hp hq hn
  have hsub : S.biUnion A ⊆ Finset.range (snapshotClock G w w.length) := by
    intro t ht
    obtain ⟨p,hp,ht'⟩ := Finset.mem_biUnion.mp ht
    have H := geometry_positive_mem G w k N p hp
    have hb := geometry_positive_word_bound G w k N hw p hp
    have he := (compressor_slice_time_bounds G w k p.1 p.2 hd hb H.2.1 H.2.2).2.2
    have hr := geometry_origin_word_bound w k p.1 p.2 hb H.2.1
    have hc := snapshotClock_mono_of_defined G w hd hr le_rfl
    exact Finset.mem_range.mpr ((Finset.mem_Ico.mp ht').2.trans_le (he.trans hc))
  have hcount : S.card ≤ 2*N :=
    (compressor_positive_slice_count G w k N).trans (slice_count_bound G w k N)
  have hsum : (∑ p ∈ S, (A p).card) ≤ snapshotClock G w w.length := by
    rw [← Finset.card_biUnion hdis]
    exact (Finset.card_le_card hsub).trans_eq (Finset.card_range _)
  calc
    _ ≤ ∑ p ∈ S, ((A p).card+1) := by
      apply Finset.sum_le_sum
      intro p _
      unfold A compressorSliceInterior compressorSliceDuration
      rw [Nat.card_Ico]
      omega
    _ = (∑ p ∈ S, (A p).card)+S.card := by rw [Finset.sum_add_distrib]; simp
    _ ≤ _ := Nat.add_le_add hsum hcount


end
end Agafonov.Algthermo.Storage
