module
public import Agafonov.Algthermo.FiniteWordSliceGeometry
@[expose] public section

/-!
# Positive slices of a finite word

Visit positions and the geometry of the slices cut out by a stack height, used in the
finite-word entropy inequality for pushdown gamblers.
-/

namespace Agafonov.Algthermo.Storage.FiniteWordPieces

open scoped BigOperators Classical

noncomputable section

theorem lastVisit_spec
    (G : PushdownGambler) (w : Word) (k j p : ℕ)
    (hd : G.toPushdown.control.Defined G.timing w)
    (hblock : (j+1)*k ≤ w.length)
    (hp : minHeight G w k j ≤ p) :
    let s := snapshotClock G w (j*k)
    let e := snapshotClock G w ((j+1)*k)
    let t := lastVisit G w k j p
    s ≤ t ∧ t ≤ e ∧ (stackAt G w t).length ≤ p ∧
      ∀ u, t < u → u ≤ e → p < (stackAt G w u).length := by
  let s := snapshotClock G w (j*k)
  let e := snapshotClock G w ((j+1)*k)
  let t := lastVisit G w k j p
  change s ≤ t ∧ t ≤ e ∧ (stackAt G w t).length ≤ p ∧
    ∀ u, t < u → u ≤ e → p < (stackAt G w u).length
  have hclock : s ≤ e :=
    snapshotClock_mono_of_defined G w hd
      (Nat.mul_le_mul_right k (Nat.le_succ j)) hblock
  obtain ⟨z,hz,hzh⟩ := exists_blockTime_height_le G w k j p hclock hp
  let L := (blockTimes G w k j).filter
    (fun u => decide ((stackAt G w u).length ≤ p))
  have hzL : z ∈ L := List.mem_filter.mpr ⟨hz,decide_eq_true hzh⟩
  have hn : L ≠ [] := List.ne_nil_of_mem hzL
  have ht : t = L.getLast hn := by
    change L.getLast?.getD 0 = _
    rw [List.getLast?_eq_some_getLast hn]; rfl
  have htL : t ∈ L := ht.symm ▸ List.getLast_mem hn
  have htm := List.mem_filter.mp htL
  have htmem : t ∈ List.range' s (e+1-s) := htm.1
  obtain ⟨htlo,hthi⟩ := List.mem_range'_1.mp htmem
  have hte : t ≤ e := by omega
  refine ⟨htlo,hte,of_decide_eq_true htm.2,?_⟩
  intro u htu hue
  by_contra hbad
  have humem : u ∈ blockTimes G w k j := by
    change u ∈ List.range' s (e+1-s)
    exact List.mem_range'_1.mpr ⟨by omega,by omega⟩
  have huL : u ∈ L := List.mem_filter.mpr
    ⟨humem,decide_eq_true (by omega : (stackAt G w u).length ≤ p)⟩
  have hsort : L.Pairwise (· ≤ ·) := by
    unfold L blockTimes
    apply List.Pairwise.filter
    exact List.pairwise_le_range'
  have hmax := hsort.rel_getLast huL
  rw [← ht] at hmax
  omega

private theorem sliceGeom_height_step (G : PushdownGambler) (w : Word)
    (u : ℕ) {E : ℕ}
    (he : ∃ c r, G.toPushdown.control.trace w E = some (c,r))
    (hu : u+1 ≤ E) :
    (stackAt G w (u+1)).length ≤
      (stackAt G w u).length+replacementBound G.toPushdown := by
  obtain ⟨f,r,hf⟩ := he
  obtain ⟨c,a,hc⟩ := Control.trace_exists_before G.toPushdown.control w
    (show u ≤ E by omega) hf
  obtain ⟨d,b,hd⟩ := Control.trace_exists_before G.toPushdown.control w hu hf
  rw [sliceGeom_height_trace G w u c a hc,
    sliceGeom_height_trace G w (u+1) d b hd]
  rcases Control.trace_adjacent_cases G.toPushdown.control w u c d a b hc hd with H | H
  · exact advance_height_le G.toPushdown c d none H.2.1
  · obtain ⟨_,z,_,hz,_⟩ := H
    exact advance_height_le G.toPushdown c d (some z) hz

theorem positive_slice_geometry
    (G : PushdownGambler) (w : Word) (k i j : ℕ)
    (hd : G.toPushdown.control.Defined G.timing w)
    (hblock : (i+1)*k ≤ w.length)
    (hji : j < i)
    (hne : slicePositions G w k i (j+1) ≠ []) :
    let ps := slicePositions G w k i (j+1)
    let a := ps.head?.getD 0
    let b := ps.getLast?.getD 0
    let s := sliceBegin G w k i j
    let e := sliceEnd G w k i j
    let h := (stackAt G w s).length
    let B := replacementBound G.toPushdown+2
    snapshotClock G w (j*k) ≤ s ∧
      s ≤ e ∧ e ≤ snapshotClock G w ((j+1)*k) ∧
      h ≤ a ∧ a-h < B ∧
      b ≤ (stackAt G w e).length ∧
      (stackAt G w e).length-b < B ∧
      (∀ t, s ≤ t → t ≤ e → h ≤ (stackAt G w t).length) ∧
      cursorAt G w s ≤ cursorAt G w e ∧
      cursorAt G w e ≤ w.length ∧
      (sliceInput G w k i j).length =
        cursorAt G w e-cursorAt G w s ∧
      (sliceInput G w k i j).length ≤ k := by
  let ps := slicePositions G w k i (j+1)
  let a := ps.head?.getD 0
  let b := ps.getLast?.getD 0
  let s := sliceBegin G w k i j
  let e := sliceEnd G w k i j
  let t := lastVisit G w k j b
  let S := snapshotClock G w (j*k)
  let E := snapshotClock G w ((j+1)*k)
  let h := (stackAt G w s).length
  let R := replacementBound G.toPushdown
  have ha : a ∈ ps := sliceGeom_head_mem ps hne
  have hb : b ∈ ps := sliceGeom_last_mem ps hne
  have hab : a ≤ b := (slicePositions_eq_range G w k i (j+1) hne).1
  obtain ⟨ham,haE,_⟩ := owner_residue_cells G w k i j a hd hblock hji ha
  obtain ⟨hbm,hbE,_⟩ := owner_residue_cells G w k i j b hd hblock hji hb
  have hjend : (j+1)*k ≤ w.length :=
    (Nat.mul_le_mul_right k (by omega : j+1 ≤ i+1)).trans hblock
  have hjstart : j*k ≤ w.length :=
    (Nat.mul_le_mul_right k (Nat.le_succ j)).trans hjend
  have hsa := lastVisit_spec G w k j a hd hjend ham
  change S ≤ s ∧ s ≤ E ∧ h ≤ a ∧
    ∀ u, s < u → u ≤ E → a < (stackAt G w u).length at hsa
  have htb := lastVisit_spec G w k j b hd hjend hbm
  change S ≤ t ∧ t ≤ E ∧ (stackAt G w t).length ≤ b ∧
    ∀ u, t < u → u ≤ E → b < (stackAt G w u).length at htb
  have hst : s ≤ t := lastVisit_mono_height G w k j hab
  have heq : e = min (t+1) E := rfl
  have hse : s ≤ e := by
    rw [heq]
    exact le_min (hst.trans (Nat.le_succ t)) hsa.2.1
  have heE : e ≤ E := by rw [heq]; exact min_le_right _ _
  obtain ⟨f,hf⟩ := snapshotClock_trace G w ((j+1)*k) hjend hd
  have hstep (u : ℕ) (hu : u+1 ≤ E) :
      (stackAt G w (u+1)).length ≤ (stackAt G w u).length+R :=
    sliceGeom_height_step G w u ⟨f,_,hf⟩ hu
  have hoff : a-h < R+2 := by
    by_cases hsE : s = E
    · have hh : h = (stackAt G w E).length := congrArg
        (fun u => (stackAt G w u).length) hsE
      change a ≤ (stackAt G w E).length at haE
      omega
    · have hslt : s+1 ≤ E := by have := hsa.2.1; omega
      have H := hsa.2.2.2 (s+1) (by omega) hslt
      have H' := hstep s hslt
      change (stackAt G w (s+1)).length ≤ h+R at H'
      omega
  have htop : b ≤ (stackAt G w e).length ∧
      (stackAt G w e).length-b < R+2 := by
    by_cases htE : t = E
    · have hEE : e = E := by rw [heq, htE]; simp
      rw [hEE]
      change b ≤ (stackAt G w E).length at hbE
      have hh := htb.2.2.1
      rw [htE] at hh
      exact ⟨hbE,by omega⟩
    · have htlt : t+1 ≤ E := by have := htb.2.1; omega
      have hEt : e = t+1 := heq.trans (min_eq_left htlt)
      rw [hEt]
      have H := htb.2.2.2 (t+1) (by omega) htlt
      have H' := hstep t htlt
      have HH := htb.2.2.1
      exact ⟨H.le,by omega⟩
  have hheight : ∀ u, s ≤ u → u ≤ e → h ≤ (stackAt G w u).length := by
    intro u hsu hue
    by_cases hu : u = s
    · subst u
      exact le_rfl
    · exact hsa.2.2.1.trans (hsa.2.2.2 u (by omega) (hue.trans heE)).le
  obtain ⟨cs,rs,hcs⟩ := Control.trace_exists_before G.toPushdown.control w
    (hse.trans heE) hf
  obtain ⟨ce,re,hce⟩ := Control.trace_exists_before G.toPushdown.control w heE hf
  obtain ⟨c0,hc0⟩ := snapshotClock_trace G w (j*k) hjstart hd
  have hcur (u : ℕ) (c : G.toPushdown.Config) (r : ℕ)
      (ht : G.toPushdown.control.trace w u = some (c,r)) :
      cursorAt G w u = r := by simp [cursorAt,ht]
  have hrs : cursorAt G w s = rs := hcur s cs rs hcs
  have hre : cursorAt G w e = re := hcur e ce re hce
  have hlow : j*k ≤ rs := Control.trace_rank_order G.toPushdown.control w
    hsa.1 hc0 hcs
  have hmid : rs ≤ re := Control.trace_rank_order G.toPushdown.control w hse hcs hce
  have hhigh : re ≤ (j+1)*k := Control.trace_rank_order G.toPushdown.control w heE hce hf
  have hcurle : cursorAt G w s ≤ cursorAt G w e := by rw [hrs,hre]; exact hmid
  have hcurend : cursorAt G w e ≤ w.length := by rw [hre]; exact hhigh.trans hjend
  have hlen : (sliceInput G w k i j).length =
      cursorAt G w e-cursorAt G w s := by
    change ((w.drop (cursorAt G w s)).take
      (cursorAt G w e-cursorAt G w s)).length = _
    rw [List.length_take,List.length_drop]
    exact min_eq_left (by omega)
  have hlenk : (sliceInput G w k i j).length ≤ k := by
    rw [hlen,hrs,hre]
    rw [Nat.add_mul, Nat.one_mul] at hhigh
    omega
  exact ⟨hsa.1,hse,heE,hsa.2.2.1,hoff,htop.1,htop.2,
    hheight,hcurle,hcurend,hlen,hlenk⟩

theorem slice_reconstruct
    (G : PushdownGambler) (w : Word) (k i j : ℕ)
    (hd : G.toPushdown.control.Defined G.timing w)
    (hblock : (i+1)*k ≤ w.length)
    (hji : j < i)
    (hne : slicePositions G w k i (j+1) ≠ []) :
    let ps := slicePositions G w k i (j+1)
    let a := ps.head?.getD 0
    let b := ps.getLast?.getD 0
    let s := sliceBegin G w k i j
    let e := sliceEnd G w k i j
    let c := traceConfig G w s
    let x := sliceInput G w k i j
    let offset := a-(stackAt G w s).length
    let ups := (stackAt G w e).length-b
    ∃ d : G.toPushdown.Config,
      (localControl G.toPushdown c.state c.top).trace x (e-s) =
        some (d,x.length) ∧
      sliceContent G w k i (j+1) =
        (((d.top :: d.tail).reverse).take
          (d.tail.length+1-ups)).drop offset := by
  let ps := slicePositions G w k i (j+1)
  let a := ps.head?.getD 0
  let b := ps.getLast?.getD 0
  let s := sliceBegin G w k i j
  let e := sliceEnd G w k i j
  let E := snapshotClock G w ((j+1)*k)
  let u := cursorAt G w s
  let v := cursorAt G w e
  let c := traceConfig G w s
  let x := sliceInput G w k i j
  let offset := a-(stackAt G w s).length
  let ups := (stackAt G w e).length-b
  let M := G.toPushdown
  let init : M.Config := ⟨c.state,c.top,[]⟩
  change ∃ d : M.Config, (localControl M c.state c.top).trace x (e-s) =
    some (d,x.length) ∧ sliceContent G w k i (j+1) =
      (((d.top :: d.tail).reverse).take (d.tail.length+1-ups)).drop offset
  have hgeo := positive_slice_geometry G w k i j hd hblock hji hne
  dsimp only at hgeo
  obtain ⟨_,hse,heE,hha,_,hbheight,_,hheight,huv,hv,hlen,_⟩ := hgeo
  change s ≤ e at hse
  change e ≤ E at heE
  change (stackAt G w s).length ≤ a at hha
  change b ≤ (stackAt G w e).length at hbheight
  change u ≤ v at huv
  change v ≤ w.length at hv
  change x.length = v-u at hlen
  change ∀ t, s ≤ t → t ≤ e → (stackAt G w s).length ≤
    (stackAt G w t).length at hheight
  have hjend : (j+1)*k ≤ w.length :=
    (Nat.mul_le_mul_right k (by omega : j+1 ≤ i+1)).trans hblock
  obtain ⟨f0,hf0⟩ := snapshotClock_trace G w ((j+1)*k) hjend hd
  change G.toPushdown.control.trace w E = some (f0,(j+1)*k) at hf0
  obtain ⟨cs,rs,hcs⟩ := Control.trace_exists_before G.toPushdown.control w
    (hse.trans heE) hf0
  obtain ⟨f,re,hf⟩ := Control.trace_exists_before G.toPushdown.control w
    heE hf0
  have hc : c = cs := by simp [c, traceConfig, hcs]
  have hu : u = rs := by simp [u, cursorAt, hcs]
  have hv' : v = re := by simp [v, cursorAt, hf]
  have hs : M.control.trace w s = some (stackExtend M init c.tail,u) := by
    have heta (z : M.Config) : stackExtend M ⟨z.state,z.top,[]⟩ z.tail = z := by
      cases z; rfl
    have hinit : stackExtend M init c.tail = c := heta c
    rw [hinit,hc,hu]
    exact hcs
  have he : M.control.trace w (s+(e-s)) = some (f,u+x.length) := by
    rw [Nat.add_sub_of_le hse, show u+x.length = re by omega]
    exact hf
  have hH (n : ℕ) (hn : n ≤ e-s) (z : M.Config) (r : ℕ)
      (ht : M.control.trace w (s+n) = some (z,r)) : c.tail.length ≤ z.tail.length := by
    have H := hheight (s+n) (by omega) (by omega)
    rw [sliceGeom_height_trace G w s cs rs hcs,
      sliceGeom_height_trace G w (s+n) z r ht] at H
    rw [hc]
    omega
  have hreads (n : ℕ) (hn : n < x.length) : x[n]? = w[u+n]? := by
    change ((w.drop u).take (v-u))[n]? = w[u+n]?
    rw [List.getElem?_take_of_lt (by omega),List.getElem?_drop]
  obtain ⟨d,r,hgd,hld⟩ := segment_trace_locality M w x s u x.length
    (e-s) init f c.tail hs he hH hreads (e-s) le_rfl
  rw [Nat.add_sub_of_le hse] at hgd
  have hf' : M.control.trace w e = some (f,re) := hf
  have hpairs := Option.some.inj (hf'.symm.trans hgd)
  have hfd : f = stackExtend M d c.tail := congrArg Prod.fst hpairs
  have hrd : r = x.length := by
    have H : re = u+r := congrArg Prod.snd hpairs
    omega
  rw [hrd] at hld
  refine ⟨d,hld,?_⟩
  have hrange := slicePositions_eq_range G w k i (j+1) hne
  change a ≤ b ∧ ps = List.range' a (b+1-a) at hrange
  obtain ⟨hab,hps⟩ := hrange
  have ha : a ∈ ps := sliceGeom_head_mem ps hne
  have hb : b ∈ ps := sliceGeom_last_mem ps hne
  have hm := sliceGeom_min_pos G w k i hd hblock
  have haPos : 1 ≤ a :=
    hm.trans (sliceGeom_position_data G w k i (j+1) a ha).1
  have hbmin := (owner_residue_cells G w k i j b hd hblock hji hb).1
  let t := lastVisit G w k j b
  have hlast := lastVisit_spec G w k j b hd hjend hbmin
  change snapshotClock G w (j*k) ≤ t ∧ t ≤ E ∧
    (stackAt G w t).length ≤ b ∧
      ∀ z, t < z → z ≤ E → b < (stackAt G w z).length at hlast
  have hedef : e = min (t+1) E := rfl
  have htake : (stackAt G w e).take b = (stackAt G w E).take b := by
    by_cases h : e = E
    · rw [h]
    · have htE : t < E := by
        by_contra hh
        have hteq : t = E := by have := hlast.2.1; omega
        have heq : e = E := by rw [hedef,hteq]; simp
        exact h heq
      have heq : e = t+1 := hedef.trans (min_eq_left (by omega))
      apply stack_cells_preserved G w e E b heE ⟨f0,_,hf0⟩
      intro z hz hzE
      exact hlast.2.2.2 z (by omega) hzE
  have hpoint (p : ℕ) (hp : p ∈ ps) :
      (stackAt G w (snapshotClock G w (i*k)))[p-1]? =
        (stackAt G w e)[p-1]? := by
    have hpPos : 1 ≤ p :=
      hm.trans (sliceGeom_position_data G w k i (j+1) p hp).1
    have hpLe : p ≤ b := by
      have hq : p ∈ List.range' a (b+1-a) := hps ▸ hp
      have H := (List.mem_range'_1.mp hq).2
      omega
    have hget := congrArg (fun l : List (Fin G.symbols) => l[p-1]?) htake
    simp only [List.getElem?_take_of_lt (by omega : p-1 < b)] at hget
    exact (owner_residue_cells G w k i j p hd hblock hji hp).2.2.trans hget.symm
  have hcontent : sliceContent G w k i (j+1) =
      ((stackAt G w e).drop (a-1)).take (b+1-a) := by
    calc
      _ = ps.filterMap (fun p => (stackAt G w e)[p-1]?) := by
        unfold sliceContent
        exact sliceGeom_filterMap_congr ps _ _ hpoint
      _ = _ := by
        rw [hps]
        exact sliceGeom_range_lookup (stackAt G w e) a (b+1-a) haPos (by omega)
  let l := (d.top :: d.tail).reverse
  have hl : l.length = d.tail.length+1 := by simp [l]
  have hstack : stackAt G w e = c.tail.reverse ++ l := by
    unfold stackAt
    rw [hf,hfd]
    change (((d.top :: d.tail) ++ c.tail).reverse) = c.tail.reverse ++ l
    exact List.reverse_append
  have hbase : (stackAt G w s).length = c.tail.length+1 := by
    rw [sliceGeom_height_trace G w s cs rs hcs,hc]
  have hlength : (stackAt G w e).length = c.tail.length+l.length := by
    rw [hstack,List.length_append,List.length_reverse]
  have hdropIndex : a-1 = c.tail.reverse.length+offset := by
    rw [List.length_reverse]
    change a-1 = c.tail.length+(a-(stackAt G w s).length)
    omega
  have hdrop : (stackAt G w e).drop (a-1) = l.drop offset := by
    rw [hstack,hdropIndex,List.drop_length_add_append]
  have htrim : offset+(b+1-a) = d.tail.length+1-ups := by
    change a-(stackAt G w s).length+(b+1-a) =
      d.tail.length+1-((stackAt G w e).length-b)
    omega
  change sliceContent G w k i (j+1) = (l.take (d.tail.length+1-ups)).drop offset
  rw [hcontent,hdrop,List.take_drop,htrim]

private theorem sliceGeom_snapshot_take {C : Type} (M : Control C)
    (τ : Timing) (x : Word) (g : ℕ) (d : C)
    (h : M.snapshot τ x g = some d) :
    M.snapshot τ (x.take g) g = some d := by
  classical
  have hsome : (M.snapshot τ x g).isSome = true := by rw [h]; rfl
  obtain ⟨t,ht,c,hc,hstable⟩ := Control.time_spec_of_snapshot_some M τ x g hsome
  have hex : ∃ j, M.atSnapshot τ x g j := ⟨t,c,hc,hstable⟩
  have hfind : Nat.find hex = t := by simpa [Control.time,hex] using ht
  have hmin (j : ℕ) (hj : M.atSnapshot τ x g j) : t ≤ j := by
    rw [← hfind]
    exact Nat.find_min' hex hj
  have hfirst := Control.snapshot_eq_first_candidate M τ x g t c hc hstable hmin
  have hc' := Control.trace_transfer_of_rank M x (x.take g) t c g hc
    (fun j hj => (List.getElem?_take_of_lt hj).symm)
  have hnew : M.snapshot τ (x.take g) g = some c := by
    apply Control.snapshot_eq_first_candidate M τ (x.take g) g t c hc' hstable
    intro j hj
    obtain ⟨z,hz,hs⟩ := hj
    exact hmin j ⟨z,Control.trace_transfer_of_rank M (x.take g) x j z g hz
      (fun l hl => List.getElem?_take_of_lt hl),hs⟩
  exact hnew.trans (hfirst.symm.trans h)

theorem slice_tail_wager_agrees
    (G : PushdownGambler) (w : Word) (k i j g : ℕ)
    (hd : G.toPushdown.control.Defined G.timing w)
    (hblock : (i+1)*k ≤ w.length)
    (hji : j < i)
    (hne : slicePositions G w k i (j+1) ≠ [])
    (hg : 1 ≤ g)
    (hgm : g < (sliceInput G w k i j).length) :
    let s := sliceBegin G w k i j
    let u := cursorAt G w s
    let c := traceConfig G w s
    let x := sliceInput G w k i j
    sliceHistoryWager G c.state c.top (x.take g) =
      G.bet (pushdownReadConfig G w (u+g)).state
        (pushdownReadConfig G w (u+g)).top := by
  let s := sliceBegin G w k i j
  let e := sliceEnd G w k i j
  let u := cursorAt G w s
  let v := cursorAt G w e
  let c := traceConfig G w s
  let x := sliceInput G w k i j
  let M := G.toPushdown
  let init : M.Config := ⟨c.state,c.top,[]⟩
  change sliceHistoryWager G c.state c.top (x.take g) =
    G.bet (pushdownReadConfig G w (u+g)).state
      (pushdownReadConfig G w (u+g)).top
  have hgeo := positive_slice_geometry G w k i j hd hblock hji hne
  dsimp only at hgeo
  obtain ⟨_,hse,heE,_,_,_,_,hheight,huv,hv,hlen,_⟩ := hgeo
  change s ≤ e at hse
  change e ≤ snapshotClock G w ((j+1)*k) at heE
  change u ≤ v at huv
  change v ≤ w.length at hv
  change x.length = v-u at hlen
  change ∀ t, s ≤ t → t ≤ e → (stackAt G w s).length ≤
    (stackAt G w t).length at hheight
  have hgm' : g < x.length := hgm
  have hjend : (j+1)*k ≤ w.length :=
    (Nat.mul_le_mul_right k (by omega : j+1 ≤ i+1)).trans hblock
  obtain ⟨f0,hf0⟩ := snapshotClock_trace G w ((j+1)*k) hjend hd
  obtain ⟨cs,rs,hcs⟩ := Control.trace_exists_before G.toPushdown.control w
    (hse.trans heE) hf0
  obtain ⟨f,re,hf⟩ := Control.trace_exists_before G.toPushdown.control w
    heE hf0
  have hc : c = cs := by simp [c, traceConfig, hcs]
  have hu : u = rs := by simp [u, cursorAt, hcs]
  have hv' : v = re := by simp [v, cursorAt, hf]
  have hs : M.control.trace w s = some (stackExtend M init c.tail,u) := by
    have heta (z : M.Config) : stackExtend M ⟨z.state,z.top,[]⟩ z.tail = z := by
      cases z; rfl
    have hinit : stackExtend M init c.tail = c := heta c
    rw [hinit,hc,hu]
    exact hcs
  have he : M.control.trace w (s+(e-s)) = some (f,u+x.length) := by
    rw [Nat.add_sub_of_le hse, show u+x.length = re by omega]
    exact hf
  have hH (n : ℕ) (hn : n ≤ e-s) (z : M.Config) (r : ℕ)
      (ht : M.control.trace w (s+n) = some (z,r)) : c.tail.length ≤ z.tail.length := by
    have H := hheight (s+n) (by omega) (by omega)
    rw [sliceGeom_height_trace G w s cs rs hcs,
      sliceGeom_height_trace G w (s+n) z r ht] at H
    rw [hc]
    omega
  have hreads (n : ℕ) (hn : n < x.length) : x[n]? = w[u+n]? := by
    change ((w.drop u).take (v-u))[n]? = w[u+n]?
    rw [List.getElem?_take_of_lt (by omega),List.getElem?_drop]
  let t := snapshotClock G w (u+g)
  have hr : u+g ≤ w.length := by omega
  obtain ⟨⟨z,hz,hstable⟩,hmin⟩ := snapshotClock_first G w (u+g) hr hd
  change M.control.trace w t = some (z,u+g) at hz
  have hst : s ≤ t := by
    by_contra h
    have H := Control.trace_rank_order M.control w (show t ≤ s by omega) hz hcs
    omega
  have hte : t ≤ e := by
    by_contra h
    have H := Control.trace_rank_order M.control w (show e ≤ t by omega) hf hz
    omega
  obtain ⟨d,hglobal,hlocal⟩ := segment_snapshot_locality M G.timing
    w x s u x.length (e-s) init f c.tail hs he hH hreads g t hst
    (by omega) ⟨z,hz,hstable⟩ hmin
  have hlocal' : (localControl M c.state c.top).snapshot G.timing (x.take g) g =
      some d := sliceGeom_snapshot_take (segmentControl M init) G.timing x g d hlocal
  have hcfg : pushdownReadConfig G w (u+g) = stackExtend M d c.tail := by
    unfold pushdownReadConfig
    rw [hglobal]; rfl
  have hlen' : (x.take g).length = g := List.length_take_of_le hgm'.le
  unfold sliceHistoryWager storageHistoryWager
  rw [hlen',hlocal',hcfg]; rfl


end
end Agafonov.Algthermo.Storage.FiniteWordPieces
