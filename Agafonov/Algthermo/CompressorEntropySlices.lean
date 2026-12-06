module
public import Agafonov.Algthermo.CompressorEntropyBlocks
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
@[expose] public section

/-! Slice decoding from a one-cell initial stack, at most two raw
boundary bits, and the output between selected interior snapshots. -/

namespace Agafonov.Algthermo.Storage

open scoped BigOperators Classical

noncomputable section

def compressorOptionalWord : Option Bit → Word
  | none => []
  | some b => [b]

def compressorMiddleBegin (G : PushdownGambler) (w : Word)
    (k i j : ℕ) : ℕ :=
  min (cursorAt G w (compressorSliceBegin G w k i j)+1)
    (cursorAt G w (compressorSliceEnd G w k i j))

def compressorMiddleEnd (G : PushdownGambler) (w : Word)
    (k i j : ℕ) : ℕ :=
  let e := compressorSliceEnd G w k i j
  let v := cursorAt G w e
  max (compressorMiddleBegin G w k i j)
    (if snapshotClock G w v ≤ e then v else v-1)

def compressorFirstBit (G : PushdownGambler) (w : Word)
    (k i j : ℕ) : Option Bit :=
  let u := cursorAt G w (compressorSliceBegin G w k i j)
  if u < compressorMiddleBegin G w k i j then w[u]? else none

def compressorLastBit (G : PushdownGambler) (w : Word)
    (k i j : ℕ) : Option Bit :=
  let b := compressorMiddleEnd G w k i j
  if b < cursorAt G w (compressorSliceEnd G w k i j) then w[b]? else none

/-- The initial-slice alternative contains an offset and a length.
The residue alternative contains start state/top, two optional bits,
a nonempty-middle flag, the middle end state and two bounded trims. -/
abbrev CompressorSliceTag (C : Compressor) :=
  Sum (Fin (C.start.tail.length+2) × Fin (C.start.tail.length+2))
    (Fin C.states × Fin C.symbols × Option Bit × Option Bit × Bool ×
      Fin C.states × Fin (replacementBound C.toPushdown+2) ×
        Fin (replacementBound C.toPushdown+2))

/-- The duration and variable-length emitted word follow the finite tag. -/
abbrev CompressorSliceDescription (C : Compressor) :=
  CompressorSliceTag C × ℕ × Word

def compressorSliceTagCount (C : Compressor) : ℕ :=
  Fintype.card (CompressorSliceTag C)

/-- A nonempty middle is decoded using the first local snapshot as
its initial configuration. A reachable embedding suffices for local
losslessness, and the middle end state is recorded without its stack. -/
def compressorSliceInputMeaning (C : Compressor)
    (q : Fin C.states) (z : Fin C.symbols)
    (firstBit lastBit : Option Bit) (hasMiddle : Bool)
    (qf : Fin C.states) (out x : Word) : Prop :=
  ∃ v : Word, x = compressorOptionalWord firstBit ++ v ++
      compressorOptionalWord lastBit ∧
    (if hasMiddle then
      ∃ d : C.toPushdown.Config,
        (localControl C.toPushdown q z).snapshot C.timing
            (compressorOptionalWord firstBit)
            (compressorOptionalWord firstBit).length = some d ∧
        compressorReachableLocal C d ∧
        (C.toPushdown.rebasedControl d).Defined C.timing v ∧
        C.localOutput d v = out ∧ C.localEndState d v = qf
    else v = [] ∧ out = [])

def compressorSliceMeaning (C : Compressor)
    (d : CompressorSliceDescription C) (ss : List (Fin C.symbols)) : Prop :=
  match d.1 with
  | Sum.inl (a,b) =>
      ss = (((C.start.top :: C.start.tail).reverse).drop a.val).take b.val
  | Sum.inr (q,z,f,l,m,qf,off,trim) =>
      ∃ (x : Word) (c : C.toPushdown.Config),
        compressorSliceInputMeaning C q z f l m qf d.2.2 x ∧
        (localControl C.toPushdown q z).trace x d.2.1 = some (c,x.length) ∧
        ss = (((c.top :: c.tail).reverse).take
          (c.tail.length+1-trim.val)).drop off.val

private theorem slice_traceConfig_before_clock
    (G : PushdownGambler) (w : Word) (t r : ℕ)
    (hd : G.toPushdown.control.Defined G.timing w)
    (hr : r ≤ w.length) (ht : t ≤ snapshotClock G w r) :
    G.toPushdown.control.trace w t =
      some (compressorTraceConfig G w t, cursorAt G w t) := by
  obtain ⟨c, hc⟩ := snapshotClock_trace G w r hr hd
  obtain ⟨z, u, hz⟩ := Control.trace_exists_before G.toPushdown.control w ht hc
  simp [compressorTraceConfig, cursorAt, hz]

private theorem slice_stack_length_of_trace
    (G : PushdownGambler) (w : Word) (t r : ℕ)
    (c : G.toPushdown.Config)
    (hc : G.toPushdown.control.trace w t = some (c,r)) :
    (stackAt G w t).length = c.tail.length+1 := by
  simp [stackAt, hc]

private theorem slice_readWord_concat (w : Word) (a b c : ℕ)
    (hab : a ≤ b) (hbc : b ≤ c) (hc : c ≤ w.length) :
    compressorReadWord w a b ++ compressorReadWord w b c =
      compressorReadWord w a c := by
  have he : w.take a ++ (compressorReadWord w a b ++ compressorReadWord w b c) =
      w.take a ++ compressorReadWord w a c := by
    rw [← List.append_assoc,
      compressor_readWord_append w a b hab (hbc.trans hc),
      compressor_readWord_append w b c hbc hc,
      compressor_readWord_append w a c (hab.trans hbc) hc]
  exact List.append_cancel_left he

private theorem slice_readWord_boundary (w : Word) (a b : ℕ)
    (hab : a ≤ b) (hd : b-a ≤ 1) (hb : b ≤ w.length) :
    compressorReadWord w a b =
      compressorOptionalWord (if a < b then w[a]? else none) := by
  by_cases h : a < b
  · have he : b = a+1 := by omega
    subst b
    have hjoin : w.take a ++ compressorReadWord w a (a+1) =
        w.take a ++ (w[a]?).toList :=
      (compressor_readWord_append w a (a+1) (Nat.le_succ a) hb).trans
        List.take_add_one
    rw [List.append_cancel_left hjoin, ite_eq_left h]
    cases w[a]? <;> rfl
  · have he : b = a := by omega
    subst b
    simp [compressorReadWord, compressorOptionalWord]

private theorem slice_readWord_letter (w : Word) (a b r : ℕ)
    (hr : r < b-a) :
    (compressorReadWord w a b)[r]? = w[a+r]? := by
  unfold compressorReadWord
  rw [List.getElem?_take_of_lt hr, List.getElem?_drop]

theorem compressor_middle_rank_bounds (G : PushdownGambler) (w : Word)
    (k i j : ℕ) (hd : G.toPushdown.control.Defined G.timing w)
    (hb : (i+1)*k ≤ w.length) (hj : j < i)
    (hne : slicePositions G w k i (j+1) ≠ []) :
    let u := cursorAt G w (compressorSliceBegin G w k i j)
    let v := cursorAt G w (compressorSliceEnd G w k i j)
    let a := compressorMiddleBegin G w k i j
    let b := compressorMiddleEnd G w k i j
    u ≤ a ∧ a ≤ b ∧ b ≤ v ∧ a-u ≤ 1 ∧ v-b ≤ 1 := by
  have h := compressor_slice_rank_bounds G w k i j hd hb hj hne
  dsimp only at h ⊢
  have huv := h.2.1
  unfold compressorMiddleEnd compressorMiddleBegin
  dsimp only
  split <;> omega

theorem compressor_middle_snapshot_bounds (G : PushdownGambler) (w : Word)
    (k i j : ℕ) (hd : G.toPushdown.control.Defined G.timing w)
    (hb : (i+1)*k ≤ w.length) (hj : j < i)
    (hne : slicePositions G w k i (j+1) ≠ [])
    (hm : compressorMiddleBegin G w k i j < compressorMiddleEnd G w k i j) :
    let a := compressorMiddleBegin G w k i j
    let b := compressorMiddleEnd G w k i j
    compressorSliceBegin G w k i j ≤ snapshotClock G w a ∧
      snapshotClock G w a ≤ snapshotClock G w b ∧
      snapshotClock G w b ≤ compressorSliceEnd G w k i j := by
  let s := compressorSliceBegin G w k i j
  let e := compressorSliceEnd G w k i j
  let u := cursorAt G w s
  let v := cursorAt G w e
  let a := compressorMiddleBegin G w k i j
  let b := compressorMiddleEnd G w k i j
  change a < b at hm
  change s ≤ snapshotClock G w a ∧ snapshotClock G w a ≤ snapshotClock G w b ∧
    snapshotClock G w b ≤ e
  have htime := compressor_slice_time_bounds G w k i j hd hb hj hne
  change snapshotClock G w (j*k) ≤ s ∧ s ≤ e ∧
    e ≤ snapshotClock G w ((j+1)*k) at htime
  have hraw := compressor_slice_rank_bounds G w k i j hd hb hj hne
  change j*k ≤ u ∧ u ≤ v ∧ v ≤ (j+1)*k ∧
    (compressorSliceInput G w k i j).length = v-u at hraw
  have hr := compressor_middle_rank_bounds G w k i j hd hb hj hne
  change u ≤ a ∧ a ≤ b ∧ b ≤ v ∧ a-u ≤ 1 ∧ v-b ≤ 1 at hr
  have hjw : (j+1)*k ≤ w.length :=
    (Nat.mul_le_mul_right k (show j+1 ≤ i+1 by omega)).trans hb
  have hvw : v ≤ w.length := hraw.2.2.1.trans hjw
  have hbw : b ≤ w.length := hr.2.2.1.trans hvw
  have haw : a ≤ w.length := hr.2.1.trans hbw
  have haeq : a = u+1 := by
    change min (u+1) v = u+1
    exact min_eq_left (by omega)
  have hs := slice_traceConfig_before_clock G w s ((j+1)*k) hd hjw
    (htime.2.1.trans htime.2.2)
  have he := slice_traceConfig_before_clock G w e ((j+1)*k) hd hjw htime.2.2
  obtain ⟨ca, ha⟩ := snapshotClock_trace G w a haw hd
  obtain ⟨cb, hbtr⟩ := snapshotClock_trace G w b hbw hd
  have hsa : s ≤ snapshotClock G w a := by
    by_contra! hn
    have hle := Control.trace_rank_order G.toPushdown.control w hn.le ha hs
    change a ≤ u at hle
    omega
  have hbe : snapshotClock G w b ≤ e := by
    by_cases hlt : b < v
    · by_contra! hn
      have hle := Control.trace_rank_order G.toPushdown.control w hn.le he hbtr
      change v ≤ b at hle
      omega
    · have hbv : b = v := by omega
      have hvclock : snapshotClock G w v ≤ e := by
        by_contra! hn
        have hdef : b = max a (v-1) := by
          change max a (if snapshotClock G w v ≤ e then v else v-1) = _
          rw [ite_eq_right (not_le_of_gt hn)]
        omega
      simpa only [hbv] using hvclock
  exact ⟨hsa, snapshotClock_mono_of_defined G w hd hr.2.1 hbw, hbe⟩

theorem compressor_slice_input_split (G : PushdownGambler) (w : Word)
    (k i j : ℕ) (hd : G.toPushdown.control.Defined G.timing w)
    (hb : (i+1)*k ≤ w.length) (hj : j < i)
    (hne : slicePositions G w k i (j+1) ≠ []) :
    compressorSliceInput G w k i j =
      compressorOptionalWord (compressorFirstBit G w k i j) ++
      compressorReadWord w (compressorMiddleBegin G w k i j)
        (compressorMiddleEnd G w k i j) ++
      compressorOptionalWord (compressorLastBit G w k i j) := by
  let u := cursorAt G w (compressorSliceBegin G w k i j)
  let v := cursorAt G w (compressorSliceEnd G w k i j)
  let a := compressorMiddleBegin G w k i j
  let b := compressorMiddleEnd G w k i j
  have hraw := compressor_slice_rank_bounds G w k i j hd hb hj hne
  change j*k ≤ u ∧ u ≤ v ∧ v ≤ (j+1)*k ∧
    (compressorSliceInput G w k i j).length = v-u at hraw
  have hr := compressor_middle_rank_bounds G w k i j hd hb hj hne
  change u ≤ a ∧ a ≤ b ∧ b ≤ v ∧ a-u ≤ 1 ∧ v-b ≤ 1 at hr
  have hjw : (j+1)*k ≤ w.length :=
    (Nat.mul_le_mul_right k (show j+1 ≤ i+1 by omega)).trans hb
  have hvw : v ≤ w.length := hraw.2.2.1.trans hjw
  have hbw : b ≤ w.length := hr.2.2.1.trans hvw
  have haw : a ≤ w.length := hr.2.1.trans hbw
  have hf : compressorReadWord w u a =
      compressorOptionalWord (compressorFirstBit G w k i j) :=
    slice_readWord_boundary w u a hr.1 hr.2.2.2.1 haw
  have hl : compressorReadWord w b v =
      compressorOptionalWord (compressorLastBit G w k i j) :=
    slice_readWord_boundary w b v hr.2.2.1 hr.2.2.2.2 hvw
  change compressorReadWord w u v =
    compressorOptionalWord (compressorFirstBit G w k i j) ++
      compressorReadWord w a b ++ compressorOptionalWord (compressorLastBit G w k i j)
  rw [← hf, ← hl, slice_readWord_concat w u a b hr.1 hr.2.1 hbw,
    slice_readWord_concat w u b v (hr.1.trans hr.2.1) hr.2.2.1 hvw]

/-- The first selected snapshot after the first raw bit exists when
the middle is nonempty. Its local computation uses the one-cell
slice start, not the original preceding betting configuration. -/
theorem compressor_slice_first_snapshot (C : Compressor) (w : Word)
    (k i j : ℕ) (hb : (i+1)*k ≤ w.length) (hj : j < i)
    (hne : slicePositions C.storageGambler w k i (j+1) ≠ [])
    (hm : compressorMiddleBegin C.storageGambler w k i j <
      compressorMiddleEnd C.storageGambler w k i j) :
    let G := C.storageGambler
    let s := compressorSliceBegin G w k i j
    let c := compressorTraceConfig G w s
    let a := compressorMiddleBegin G w k i j
    let f := compressorOptionalWord (compressorFirstBit G w k i j)
    ∃ (d : C.toPushdown.Config) (base : List (Fin C.symbols)),
      (localControl C.toPushdown c.state c.top).snapshot C.timing f f.length =
        some d ∧
      C.atRead w a = C.toPushdown.addStackTail d base ∧
      base.length+1 = (stackAt G w s).length := by
  let G := C.storageGambler
  let s := compressorSliceBegin G w k i j
  let e := compressorSliceEnd G w k i j
  let c := compressorTraceConfig G w s
  let u := cursorAt G w s
  let v := cursorAt G w e
  let a := compressorMiddleBegin G w k i j
  let b := compressorMiddleEnd G w k i j
  let f := compressorOptionalWord (compressorFirstBit G w k i j)
  let t := snapshotClock G w a
  change a < b at hm
  change ∃ (d : C.toPushdown.Config) (base : List (Fin C.symbols)),
    (localControl C.toPushdown c.state c.top).snapshot C.timing f f.length = some d ∧
      C.atRead w a = C.toPushdown.addStackTail d base ∧
      base.length+1 = (stackAt G w s).length
  have hd := C.storageGambler_defined w
  have hr := compressor_middle_rank_bounds G w k i j hd hb hj hne
  change u ≤ a ∧ a ≤ b ∧ b ≤ v ∧ a-u ≤ 1 ∧ v-b ≤ 1 at hr
  have hraw := compressor_slice_rank_bounds G w k i j hd hb hj hne
  change j*k ≤ u ∧ u ≤ v ∧ v ≤ (j+1)*k ∧
    (compressorSliceInput G w k i j).length = v-u at hraw
  have hjw : (j+1)*k ≤ w.length :=
    (Nat.mul_le_mul_right k (show j+1 ≤ i+1 by omega)).trans hb
  have haw : a ≤ w.length := hr.2.1.trans (hr.2.2.1.trans (hraw.2.2.1.trans hjw))
  have htime := compressor_slice_time_bounds G w k i j hd hb hj hne
  change snapshotClock G w (j*k) ≤ s ∧ s ≤ e ∧
    e ≤ snapshotClock G w ((j+1)*k) at htime
  have hclock := compressor_middle_snapshot_bounds G w k i j hd hb hj hne hm
  change s ≤ t ∧ t ≤ snapshotClock G w b ∧ snapshotClock G w b ≤ e at hclock
  have hte : t ≤ e := hclock.2.1.trans hclock.2.2
  have htr := slice_traceConfig_before_clock G w s ((j+1)*k) hd hjw
    (htime.2.1.trans htime.2.2)
  change G.toPushdown.control.trace w s = some (c,u) at htr
  have hbase : c.tail.length+1 = (stackAt G w s).length :=
    (slice_stack_length_of_trace G w s u c htr).symm
  have hheight := (compressor_slice_height_bounds G w k i j hd hb hj hne).2.2.2.2
  change ∀ z, s ≤ z → z ≤ e → (stackAt G w s).length ≤ (stackAt G w z).length at hheight
  have hf : f = compressorReadWord w u a :=
    (slice_readWord_boundary w u a hr.1 hr.2.2.2.1 haw).symm
  have hflen : f.length = a-u := by
    rw [hf, compressor_readWord_length w u a hr.1 haw]
  obtain ⟨⟨ce, hce, hstable⟩, hmin⟩ := snapshotClock_first G w a haw hd
  let c0 : C.toPushdown.Config := ⟨c.state,c.top,[]⟩
  have hstart : C.toPushdown.control.trace w s =
      some (stackExtend C.toPushdown c0 c.tail,u) := by
    change G.toPushdown.control.trace w s = some (c,u)
    exact htr
  have hend : C.toPushdown.control.trace w (s+(t-s)) =
      some (ce,u+(a-u)) := by
    rw [Nat.add_sub_of_le hclock.1, Nat.add_sub_of_le hr.1]
    exact hce
  have hh (l : ℕ) (hl : l ≤ t-s) (z : C.toPushdown.Config) (r : ℕ)
      (hz : C.toPushdown.control.trace w (s+l) = some (z,r)) :
      c.tail.length ≤ z.tail.length := by
    have hsle : s ≤ s+l := Nat.le_add_right _ _
    have hele : s+l ≤ e := by omega
    have H := hheight (s+l) hsle hele
    rw [← hbase, slice_stack_length_of_trace G w (s+l) r z hz] at H
    exact Nat.le_of_succ_le_succ H
  have hreads (r : ℕ) (hrank : r < a-u) : f[r]? = w[u+r]? := by
    rw [hf]
    exact slice_readWord_letter w u a r hrank
  have hcandidate : C.toPushdown.control.atSnapshot C.timing w (u+(a-u)) t := by
    rw [Nat.add_sub_of_le hr.1]
    exact ⟨ce,hce,hstable⟩
  have hleast (l : ℕ)
      (hl : C.toPushdown.control.atSnapshot C.timing w (u+(a-u)) l) : t ≤ l := by
    rw [Nat.add_sub_of_le hr.1] at hl
    exact hmin l hl
  obtain ⟨d,hglobal,hlocal⟩ := segment_snapshot_locality C.toPushdown C.timing
    w f s u (a-u) (t-s) c0 ce c.tail hstart hend hh hreads (a-u) t
    hclock.1 (by omega) hcandidate hleast
  rw [Nat.add_sub_of_le hr.1] at hglobal
  refine ⟨d,c.tail,?_,?_,hbase⟩
  · rw [hflen]
    exact hlocal
  · unfold Compressor.atRead
    rw [hglobal]
    rfl

theorem compressor_slice_middle_defined (C : Compressor) (w : Word)
    (k i j : ℕ) (hb : (i+1)*k ≤ w.length) (hj : j < i)
    (hne : slicePositions C.storageGambler w k i (j+1) ≠ [])
    (hm : compressorMiddleBegin C.storageGambler w k i j <
      compressorMiddleEnd C.storageGambler w k i j)
    (d : C.toPushdown.Config) (base : List (Fin C.symbols))
    (hs : C.atRead w (compressorMiddleBegin C.storageGambler w k i j) =
      C.toPushdown.addStackTail d base)
    (hh : base.length+1 =
      (stackAt C.storageGambler w
        (compressorSliceBegin C.storageGambler w k i j)).length) :
    (C.toPushdown.rebasedControl d).Defined C.timing
      (compressorReadWord w (compressorMiddleBegin C.storageGambler w k i j)
        (compressorMiddleEnd C.storageGambler w k i j)) := by
  let G := C.storageGambler
  let a := compressorMiddleBegin G w k i j
  let b := compressorMiddleEnd G w k i j
  have hd := C.storageGambler_defined w
  have hr := compressor_middle_rank_bounds G w k i j hd hb hj hne
  have hraw := compressor_slice_rank_bounds G w k i j hd hb hj hne
  have hjw : (j+1)*k ≤ w.length :=
    (Nat.mul_le_mul_right k (show j+1 ≤ i+1 by omega)).trans hb
  have hbw : b ≤ w.length := hr.2.2.1.trans (hraw.2.2.1.trans hjw)
  have hc := compressor_middle_snapshot_bounds G w k i j hd hb hj hne hm
  have hheight := (compressor_slice_height_bounds G w k i j hd hb hj hne).2.2.2.2
  apply compressor_interval_local_defined C w a b hr.2.1 hbw d base hs
  intro t ht ht'
  have H := hheight t (hc.1.trans ht) (ht'.trans hc.2.2)
  calc
    base.length < base.length + 1 := Nat.lt_succ_self _
    _ = (stackAt C.storageGambler w
      (compressorSliceBegin C.storageGambler w k i j)).length := hh
    _ ≤ (stackAt C.storageGambler w t).length := H

theorem compressor_slice_input_meaning (C : Compressor) (w : Word)
    (k i j : ℕ) (hb : (i+1)*k ≤ w.length) (hj : j < i)
    (hne : slicePositions C.storageGambler w k i (j+1) ≠ []) :
    let G := C.storageGambler
    let c := compressorTraceConfig G w (compressorSliceBegin G w k i j)
    let a := compressorMiddleBegin G w k i j
    let b := compressorMiddleEnd G w k i j
    compressorSliceInputMeaning C c.state c.top
      (compressorFirstBit G w k i j) (compressorLastBit G w k i j)
      (decide (a < b)) (C.atRead w b).state (compressorRangeOutput C w a b)
      (compressorSliceInput G w k i j) := by
  let G := C.storageGambler
  let c := compressorTraceConfig G w (compressorSliceBegin G w k i j)
  let a := compressorMiddleBegin G w k i j
  let b := compressorMiddleEnd G w k i j
  change compressorSliceInputMeaning C c.state c.top
    (compressorFirstBit G w k i j) (compressorLastBit G w k i j)
    (decide (a < b)) (C.atRead w b).state (compressorRangeOutput C w a b)
    (compressorSliceInput G w k i j)
  have hd := C.storageGambler_defined w
  have hr := compressor_middle_rank_bounds G w k i j hd hb hj hne
  have hraw := compressor_slice_rank_bounds G w k i j hd hb hj hne
  have hjw : (j+1)*k ≤ w.length :=
    (Nat.mul_le_mul_right k (show j+1 ≤ i+1 by omega)).trans hb
  have hbw : b ≤ w.length := hr.2.2.1.trans (hraw.2.2.1.trans hjw)
  have haw : a ≤ w.length := hr.2.1.trans hbw
  refine ⟨compressorReadWord w a b,
    compressor_slice_input_split G w k i j hd hb hj hne, ?_⟩
  by_cases hm : a < b
  · have hm' : decide (a < b) = true := by simp [hm]
    rw [hm']
    change ∃ d : C.toPushdown.Config,
      (localControl C.toPushdown c.state c.top).snapshot C.timing
        (compressorOptionalWord (compressorFirstBit G w k i j))
        (compressorOptionalWord (compressorFirstBit G w k i j)).length = some d ∧
      compressorReachableLocal C d ∧
      (C.toPushdown.rebasedControl d).Defined C.timing (compressorReadWord w a b) ∧
      C.localOutput d (compressorReadWord w a b) = compressorRangeOutput C w a b ∧
      C.localEndState d (compressorReadWord w a b) = (C.atRead w b).state
    obtain ⟨d,base,hfirst,hs,hh⟩ := compressor_slice_first_snapshot C w k i j hb hj hne hm
    have hv := compressor_slice_middle_defined C w k i j hb hj hne hm d base hs hh
    have hlen : (w.take a).length = a := List.length_take_of_le haw
    have hap := C.atRead_append_left (w.take a) (w.drop a) a hlen.ge
    rw [List.take_append_drop] at hap
    have hreach : compressorReachableLocal C d := by
      refine ⟨w.take a,base,?_⟩
      rw [hlen, ← hap]
      exact hs
    exact ⟨d,hfirst,hreach,hv,
      compressor_interval_local_output C w a b hr.2.1 hbw d base hs hv,
      compressor_interval_local_end C w a b hr.2.1 hbw d base hs hv⟩
  · have hm' : decide (a < b) = false := by simp [hm]
    rw [hm']
    change compressorReadWord w a b = [] ∧ compressorRangeOutput C w a b = []
    have he : a = b := le_antisymm hr.2.1 (Nat.le_of_not_gt hm)
    simp [compressorReadWord, compressorRangeOutput, he]

theorem compressor_slice_input_unique (C : Compressor) (hC : C.Lossless)
    (q : Fin C.states) (z : Fin C.symbols) (f l : Option Bit)
    (m : Bool) (qf : Fin C.states) (out x y : Word)
    (hx : compressorSliceInputMeaning C q z f l m qf out x)
    (hy : compressorSliceInputMeaning C q z f l m qf out y) : x = y := by
  rcases hx with ⟨v,rfl,hv⟩
  rcases hy with ⟨v',rfl,hv'⟩
  cases m with
  | false =>
    have he : v = [] := hv.1
    have he' : v' = [] := hv'.1
    rw [he,he']
  | true =>
    obtain ⟨d,hd,hr,hdef,hout,hend⟩ := hv
    obtain ⟨d',hd',_,hdef',hout',hend'⟩ := hv'
    have he : d = d' := Option.some.inj (hd.symm.trans hd')
    subst d'
    obtain ⟨u,base,hu⟩ := hr
    have hword := C.local_decoding_unique hC u v v' d base hu hdef hdef'
      (hout.trans hout'.symm) (hend.trans hend'.symm)
    rw [hword]

theorem compressor_slice_meaning_unique (C : Compressor) (hC : C.Lossless)
    (d : CompressorSliceDescription C) (ss tt : List (Fin C.symbols))
    (hs : compressorSliceMeaning C d ss) (ht : compressorSliceMeaning C d tt) :
    ss = tt := by
  rcases d with ⟨tag,t,out⟩
  cases tag with
  | inl ab =>
    rcases ab with ⟨a,b⟩
    change ss = (((C.start.top :: C.start.tail).reverse).drop a.val).take b.val at hs
    change tt = (((C.start.top :: C.start.tail).reverse).drop a.val).take b.val at ht
    exact hs.trans ht.symm
  | inr tag =>
    rcases tag with ⟨q,z,f,l,m,qf,off,trim⟩
    obtain ⟨x,c,hx,hcx,hss⟩ := hs
    obtain ⟨y,c',hy,hcy,htt⟩ := ht
    have he := compressor_slice_input_unique C hC q z f l m qf out x y hx hy
    subst y
    have hcfg : c = c' :=
      congrArg Prod.fst (Option.some.inj (hcx.symm.trans hcy))
    subst c'
    exact hss.trans htt.symm

theorem compressor_positive_slice_description (C : Compressor) (w : Word)
    (k i j : ℕ) (hb : (i+1)*k ≤ w.length) (hj : j < i)
    (hne : slicePositions C.storageGambler w k i (j+1) ≠ []) :
    let G := C.storageGambler
    ∃ d : CompressorSliceDescription C,
      compressorSliceMeaning C d (compressorSliceContent G w k i (j+1)) ∧
      d.2.1 = compressorSliceDuration G w k i j ∧
      d.2.2 = compressorRangeOutput C w
        (compressorMiddleBegin G w k i j) (compressorMiddleEnd G w k i j) := by
  let G := C.storageGambler
  let ps := slicePositions G w k i (j+1)
  let s := compressorSliceBegin G w k i j
  let e := compressorSliceEnd G w k i j
  let c := compressorTraceConfig G w s
  let a := compressorMiddleBegin G w k i j
  let b := compressorMiddleEnd G w k i j
  let x := compressorSliceInput G w k i j
  have hd := C.storageGambler_defined w
  have hh := compressor_slice_height_bounds G w k i j hd hb hj hne
  let off : Fin (replacementBound C.toPushdown+2) :=
    ⟨ps.head?.getD 0 - (stackAt G w s).length, hh.2.1⟩
  let trim : Fin (replacementBound C.toPushdown+2) :=
    ⟨(stackAt G w e).length - ps.getLast?.getD 0, hh.2.2.2.1⟩
  obtain ⟨d,htrace,hcontent⟩ := compressor_slice_reconstruction G w k i j hd hb hj hne
  let tag : CompressorSliceTag C := Sum.inr
    (c.state,c.top,compressorFirstBit G w k i j,compressorLastBit G w k i j,
      decide (a < b),(C.atRead w b).state,off,trim)
  let D : CompressorSliceDescription C :=
    (tag,compressorSliceDuration G w k i j,compressorRangeOutput C w a b)
  refine ⟨D,?_,rfl,rfl⟩
  change ∃ (y : Word) (z : C.toPushdown.Config),
    compressorSliceInputMeaning C c.state c.top
      (compressorFirstBit G w k i j) (compressorLastBit G w k i j)
      (decide (a < b)) (C.atRead w b).state (compressorRangeOutput C w a b) y ∧
    (localControl C.toPushdown c.state c.top).trace y
      (compressorSliceDuration G w k i j) = some (z,y.length) ∧
    compressorSliceContent G w k i (j+1) =
      (((z.top :: z.tail).reverse).take (z.tail.length+1-trim.val)).drop off.val
  exact ⟨x,d,compressor_slice_input_meaning C w k i j hb hj hne,htrace,hcontent⟩

theorem compressor_slice_middle_paid (G : PushdownGambler) (w : Word)
    (k i j : ℕ) (hd : G.toPushdown.control.Defined G.timing w)
    (hb : (i+1)*k ≤ w.length) (hj : j < i)
    (hne : slicePositions G w k i (j+1) ≠ []) :
    Finset.Ico (compressorMiddleBegin G w k i j)
      (compressorMiddleEnd G w k i j) ⊆ slicePaidRanks G w k i j := by
  let u := cursorAt G w (compressorSliceBegin G w k i j)
  let v := cursorAt G w (compressorSliceEnd G w k i j)
  let a := compressorMiddleBegin G w k i j
  let b := compressorMiddleEnd G w k i j
  have hr := compressor_middle_rank_bounds G w k i j hd hb hj hne
  change u ≤ a ∧ a ≤ b ∧ b ≤ v ∧ a-u ≤ 1 ∧ v-b ≤ 1 at hr
  rw [compressor_slice_paid_ranks G w k i j hne]
  intro r hmem
  have hp := Finset.mem_Ico.mp hmem
  change a ≤ r ∧ r < b at hp
  have ha : a = u+1 := by
    change min (u+1) v = u+1
    exact min_eq_left (by omega)
  exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩

theorem compressor_slice_tag_count_pos (C : Compressor) :
    0 < compressorSliceTagCount C := by
  unfold compressorSliceTagCount
  apply Fintype.card_pos_iff.mpr
  exact ⟨Sum.inl (⟨0,by omega⟩,⟨0,by omega⟩)⟩

def compressorSliceWeight (C : Compressor) (k : ℕ)
    (d : CompressorSliceDescription C) : ℝ :=
  intervalPrior d.2.1 * compressorWordWeight (C.emissionBound*k) d.2.2 /
    (compressorSliceTagCount C : ℝ)

theorem compressor_slice_weight_nonneg (C : Compressor) (k : ℕ)
    (d : CompressorSliceDescription C) : 0 ≤ compressorSliceWeight C k d := by
  unfold compressorSliceWeight
  exact div_nonneg
    (mul_nonneg (compressor_interval_prior_nonneg d.2.1)
      (compressor_word_weight_nonneg (C.emissionBound*k) d.2.2))
    (Nat.cast_nonneg _)

theorem compressor_slice_weight_sum (C : Compressor) (k : ℕ)
    (S : Finset (CompressorSliceDescription C)) :
    ∑ d ∈ S, compressorSliceWeight C k d ≤ 1 := by
  classical
  let T := S.image (fun d => d.2.1)
  let V := S.image (fun d => d.2.2)
  let A : Finset (CompressorSliceTag C) := Finset.univ
  let D : ℝ := (compressorSliceTagCount C : ℝ)
  let P : ℝ := ∑ t ∈ T, intervalPrior t
  let Q : ℝ := ∑ v ∈ V, compressorWordWeight (C.emissionBound*k) v
  have hD : 0 < D := by
    change 0 < (compressorSliceTagCount C : ℝ)
    exact Nat.cast_pos.mpr (compressor_slice_tag_count_pos C)
  have hsub : S ⊆ A ×ˢ (T ×ˢ V) := by
    intro d hd
    apply Finset.mem_product.mpr
    refine ⟨Finset.mem_univ _, Finset.mem_product.mpr ?_⟩
    exact ⟨Finset.mem_image_of_mem _ hd, Finset.mem_image_of_mem _ hd⟩
  have hP1 : P ≤ 1 := compressor_interval_prior_finite_sum T
  have hQ0 : 0 ≤ Q := Finset.sum_nonneg
    (fun v _ => compressor_word_weight_nonneg (C.emissionBound*k) v)
  have hQ1 : Q ≤ 1 := compressor_word_weight_sum (C.emissionBound*k) V
  have hinner (t : ℕ) :
      (∑ v ∈ V, intervalPrior t * compressorWordWeight (C.emissionBound*k) v / D) =
        intervalPrior t * Q / D := by
    rw [← Finset.sum_div, ← Finset.mul_sum]
  have hmid :
      (∑ t ∈ T, ∑ v ∈ V, intervalPrior t * compressorWordWeight (C.emissionBound*k) v / D) =
        P*Q/D := by
    simp_rw [hinner]
    rw [← Finset.sum_div, ← Finset.sum_mul]
  calc
    _ ≤ ∑ d ∈ A ×ˢ (T ×ˢ V), compressorSliceWeight C k d :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun d _ _ =>
        compressor_slice_weight_nonneg C k d)
    _ = P*Q := by
      simp only [Finset.sum_product, compressorSliceWeight]
      change (∑ _tag ∈ A, ∑ t ∈ T, ∑ v ∈ V,
        intervalPrior t * compressorWordWeight (C.emissionBound*k) v / D) = P*Q
      simp_rw [hmid]
      rw [Finset.sum_const, nsmul_eq_mul]
      have hcard : (A.card : ℝ) = D := by
        simp [A, D, compressorSliceTagCount]
      rw [hcard]
      rw [mul_comm D, div_mul_cancel₀ _ hD.ne']
    _ ≤ 1 := calc
      P*Q ≤ 1*Q := mul_le_mul_of_nonneg_right hP1 hQ0
      _ = Q := one_mul _
      _ ≤ 1 := hQ1

private theorem slice_logBits_mul {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    logBits (a*b) = logBits a + logBits b := by
  unfold logBits
  rw [Real.log_mul ha.ne' hb.ne', add_div]

theorem compressor_slice_weight_score (C : Compressor) (k : ℕ)
    (d : CompressorSliceDescription C)
    (hl : d.2.2.length ≤ C.emissionBound*k) :
    0 < compressorSliceWeight C k d ∧
    logBits (1 / compressorSliceWeight C k d) ≤
      (d.2.2.length : ℝ) + logBits (compressorSliceTagCount C : ℝ) +
        logBits ((C.emissionBound*k : ℕ) + 1 : ℝ) +
        2 * logBits ((d.2.1 : ℝ)+1) + 1 := by
  have hD : 0 < (compressorSliceTagCount C : ℝ) := by
    exact_mod_cast compressor_slice_tag_count_pos C
  have hP := intervalPrior_cost d.2.1
  have hQ := compressor_word_weight_score (C.emissionBound*k) d.2.2 hl
  have hp : 0 < compressorSliceWeight C k d :=
    div_pos (mul_pos hP.1 hQ.1) hD
  refine ⟨hp,?_⟩
  have hrecip : 1 / compressorSliceWeight C k d =
      ((1 / intervalPrior d.2.1) *
        (1 / compressorWordWeight (C.emissionBound*k) d.2.2)) *
        (compressorSliceTagCount C : ℝ) := by
    unfold compressorSliceWeight
    field_simp [hP.1.ne', hQ.1.ne', hD.ne']
  have hP' : 0 < 1 / intervalPrior d.2.1 := one_div_pos.mpr hP.1
  have hQ' : 0 < 1 / compressorWordWeight (C.emissionBound*k) d.2.2 := one_div_pos.mpr hQ.1
  rw [hrecip, slice_logBits_mul (mul_pos hP' hQ') hD, slice_logBits_mul hP' hQ']
  linarith only [hP.2,hQ.2]

end
end Agafonov.Algthermo.Storage
