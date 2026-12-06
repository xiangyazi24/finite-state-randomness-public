module
public import Agafonov.Algthermo.CompressorEntropyGeometry
public import Agafonov.Algthermo.CompressorEntropySlicePositions
public import Agafonov.Algthermo.CompressorEntropyCoding
public import Mathlib.Algebra.BigOperators.Intervals
@[expose] public section

/-! Local block decoding and the conditional entropy of a block given
its consumed stack segment and the two boundary states. -/

namespace Agafonov.Algthermo.Storage

open scoped BigOperators Classical

noncomputable section

def compressorRangeOutput (C : Compressor) (w : Word) (a b : ℕ) : Word :=
  ((List.range' a (b-a)).map (C.readEmission w)).flatten

def compressorReachableLocal (C : Compressor)
    (c : C.toPushdown.Config) : Prop :=
  ∃ (u : Word) (base : List (Fin C.symbols)),
    C.atRead u u.length = C.toPushdown.addStackTail c base

def compressorBlockWord (w : Word) (k i : ℕ) : Word :=
  compressorReadWord w (i*k) ((i+1)*k)

def compressorBlockVector (w : Word) (k i : ℕ) : Fin k → Bit :=
  fun j => (w[i*k+j.val]?).getD 0

def compressorBlockStates (C : Compressor) (w : Word)
    (k i : ℕ) : Fin C.states × Fin C.states :=
  ((C.atRead w (i*k)).state, (C.atRead w ((i+1)*k)).state)

def compressorBlockStart (C : Compressor) (w : Word)
    (k i : ℕ) : C.toPushdown.Config :=
  segmentStart C.storageGambler (C.atRead w (i*k)).state
    (consumedSegment C.storageGambler w k i)

theorem compressor_readWord_length (w : Word) (a b : ℕ)
    (hab : a ≤ b) (hb : b ≤ w.length) :
    (compressorReadWord w a b).length = b-a := by
  have _hba : b - a + a = b := Nat.sub_add_cancel hab
  unfold compressorReadWord
  rw [List.length_take, List.length_drop]
  exact min_eq_left (Nat.sub_le_sub_right hb a)

theorem compressor_readWord_append (w : Word) (a b : ℕ)
    (hab : a ≤ b) (hb : b ≤ w.length) :
    w.take a ++ compressorReadWord w a b = w.take b := by
  have _hbound := hb
  unfold compressorReadWord
  rw [List.take_drop, Nat.add_sub_of_le hab]
  have ht : (w.take b).take a = w.take a := by
    rw [List.take_take, min_eq_left hab]
  rw [← ht]
  exact List.take_append_drop a (w.take b)

private theorem compressor_readWord_get (w : Word) (a b j : ℕ)
    (hj : j < b-a) :
    (compressorReadWord w a b)[j]? = w[a+j]? := by
  unfold compressorReadWord
  rw [List.getElem?_take_of_lt hj, List.getElem?_drop]

theorem compressor_block_spelling (w : Word) (k i : ℕ)
    (hb : (i+1)*k ≤ w.length) :
    List.ofFn (compressorBlockVector w k i) = compressorBlockWord w k i := by
  have hab : i*k ≤ (i+1)*k := Nat.mul_le_mul_right k (Nat.le_succ i)
  have hlen : (compressorBlockWord w k i).length = k := by
    unfold compressorBlockWord
    rw [compressor_readWord_length w _ _ hab hb, Nat.succ_mul]
    omega
  apply List.ext_getElem?
  intro j
  by_cases hj : j < k
  · have hjw : i*k+j < w.length := by
      rw [Nat.succ_mul] at hb
      omega
    rw [List.getElem?_ofFn, dite_eq_left hj]
    change some ((w[i*k+j]?).getD 0) =
      (compressorReadWord w (i*k) ((i+1)*k))[j]?
    rw [compressor_readWord_get w _ _ j (by rw [Nat.succ_mul]; omega),
      List.getElem?_eq_getElem hjw]
    rfl
  · rw [List.getElem?_ofFn, dite_eq_right hj]
    exact (List.getElem?_eq_none (by rw [hlen]; omega)).symm

private theorem compressor_range_map_ofFn {A : Type} (f : ℕ → A)
    (a n : ℕ) :
    (List.range' a n).map f = List.ofFn (fun j : Fin n => f (a+j.val)) := by
  apply List.ext_getElem
  · simp
  · intro j hj hk
    simp only [List.getElem_map, List.getElem_range', Nat.one_mul, List.getElem_ofFn]

theorem compressor_rangeOutput_length (C : Compressor) (w : Word)
    (a b : ℕ) :
    (compressorRangeOutput C w a b).length =
      ∑ r ∈ Finset.Ico a b, (C.readEmission w r).length := by
  unfold compressorRangeOutput
  rw [List.length_flatten, List.map_map]
  change ((List.range' a (b-a)).map
    (fun r => (C.readEmission w r).length)).sum =
      ∑ r ∈ Finset.Ico a b, (C.readEmission w r).length
  rw [compressor_range_map_ofFn, List.sum_ofFn]
  let f : ℕ → ℕ := fun r => (C.readEmission w (a+r)).length
  change (∑ x : Fin (b-a), f (x : ℕ)) =
    ∑ r ∈ Finset.Ico a b, (C.readEmission w r).length
  rw [Fin.sum_univ_eq_sum_range, Finset.sum_Ico_eq_sum_range]

theorem compressor_rangeOutput_bound (C : Compressor) (w : Word)
    (a b : ℕ) :
    (compressorRangeOutput C w a b).length ≤ (b-a)*C.emissionBound := by
  rw [compressor_rangeOutput_length, Finset.sum_Ico_eq_sum_range]
  calc
    _ ≤ ∑ _r ∈ Finset.range (b-a), C.emissionBound :=
      Finset.sum_le_sum (fun r _ => C.readEmission_length_le_bound w (a+r))
    _ = _ := by simp

theorem compressor_output_length_sum (C : Compressor) (w : Word) :
    (C.output w).length =
      ∑ r ∈ Finset.range w.length, (C.readEmission w r).length := by
  rw [C.output_eq_readEmissions, List.length_flatten, List.map_ofFn,
    List.sum_ofFn]
  simp only [Function.comp_apply]
  let f : ℕ → ℕ := fun r => (C.readEmission w r).length
  change (∑ x : Fin w.length, f (x : ℕ)) =
    ∑ r ∈ Finset.range w.length, f r
  rw [Fin.sum_univ_eq_sum_range]

private theorem compressor_partition_sum (f : ℕ → ℕ) (k N : ℕ) :
    (∑ i ∈ Finset.range N, ∑ r ∈ Finset.Ico (i*k) ((i+1)*k), f r) =
      ∑ r ∈ Finset.range (N*k), f r := by
  induction N with
  | zero => simp
  | succ N ih =>
      rw [Finset.sum_range_succ, ih]
      exact Finset.sum_range_add_sum_Ico f (Nat.mul_le_mul_right k (Nat.le_succ N))

theorem compressor_block_output_sum (C : Compressor) (w : Word)
    (k N : ℕ) (hw : w.length = N*k) :
    (∑ i ∈ Finset.range N,
      (compressorRangeOutput C w (i*k) ((i+1)*k)).length) =
        (C.output w).length := by
  rw [compressor_output_length_sum, hw]
  simp_rw [compressor_rangeOutput_length]
  exact compressor_partition_sum (fun r => (C.readEmission w r).length) k N

/-- Strip a bottom portion on a closed interval between two selected
snapshots. The lower bound includes both endpoint configurations. -/
theorem compressor_interval_local_defined (C : Compressor) (w : Word)
    (a b : ℕ) (hab : a ≤ b) (hb : b ≤ w.length)
    (c : C.toPushdown.Config) (base : List (Fin C.symbols))
    (hs : C.atRead w a = C.toPushdown.addStackTail c base)
    (hh : ∀ t, snapshotClock C.storageGambler w a ≤ t →
      t ≤ snapshotClock C.storageGambler w b →
      base.length < (stackAt C.storageGambler w t).length) :
    (C.toPushdown.rebasedControl c).Defined C.timing
      (compressorReadWord w a b) := by
  let G := C.storageGambler
  let M := C.toPushdown
  let s := snapshotClock G w a
  let e := snapshotClock G w b
  let v := compressorReadWord w a b
  have hd := C.storageGambler_defined w
  have ha := hab.trans hb
  have hse : s ≤ e := snapshotClock_mono_of_defined G w hd hab hb
  have hs' : M.control.trace w s = some (stackExtend M c base,a) := by
    have ht := (pushdownRead_data G w hd a ha).2.1
    change M.control.trace w s = some (C.atRead w a,a) at ht
    rw [hs] at ht
    change M.control.trace w s = some (stackExtend M c base,a) at ht
    exact ht
  obtain ⟨f,hf⟩ := snapshotClock_trace G w b hb hd
  have he : M.control.trace w (s+(e-s)) = some (f,a+(b-a)) := by
    rw [Nat.add_sub_of_le hse, Nat.add_sub_of_le hab]
    exact hf
  have hheight (j : ℕ) (hj : j ≤ e-s) (z : M.Config) (u : ℕ)
      (hz : M.control.trace w (s+j) = some (z,u)) :
      base.length ≤ z.tail.length := by
    have hsle : snapshotClock C.storageGambler w a ≤ s+j := by
      change s ≤ s+j
      exact Nat.le_add_right _ _
    have hsje : s+j ≤ snapshotClock C.storageGambler w b := by
      change s+j ≤ e
      omega
    have H := hh (s+j) hsle hsje
    have ht : C.storageGambler.toPushdown.control.trace w (s+j) =
        some (z,u) := hz
    rw [stackAt, ht] at H
    rw [List.length_reverse, List.length_cons] at H
    exact Nat.le_of_lt_succ H
  have hreads (u : ℕ) (hu : u < b-a) : v[u]? = w[a+u]? :=
    compressor_readWord_get w a b u hu
  intro r hr
  have hvlen : v.length = b-a := compressor_readWord_length w a b hab hb
  change r ≤ v.length at hr
  have hrb : a+r ≤ b := by omega
  let t := snapshotClock G w (a+r)
  have hst : s ≤ t := snapshotClock_mono_of_defined G w hd
    (Nat.le_add_right _ _) (hrb.trans hb)
  have hte : t ≤ e := snapshotClock_mono_of_defined G w hd hrb hb
  obtain ⟨ht,hmin⟩ := snapshotClock_first G w (a+r) (hrb.trans hb) hd
  have htd : t ≤ s+(e-s) := by
    rw [Nat.add_sub_of_le hse]
    exact hte
  obtain ⟨z,_,hloc⟩ := segment_snapshot_locality M C.timing w v
    s a (b-a) (e-s) c f base hs' he hheight hreads r t hst htd ht hmin
  change ((segmentControl M c).snapshot C.timing v r).isSome = true
  simp only [hloc, Option.isSome_some]

private theorem compressor_atRead_take (C : Compressor) (w : Word)
    (b r : ℕ) (hr : r ≤ b) (hb : b ≤ w.length) :
    C.atRead (w.take b) r = C.atRead w r := by
  have h := C.atRead_append_left (w.take b) (w.drop b) r
    (by rw [List.length_take_of_le hb]; exact hr)
  rw [List.take_append_drop] at h
  exact h.symm

private theorem compressor_readEmission_take (C : Compressor) (w : Word)
    (b r : ℕ) (hr : r < b) (hb : b ≤ w.length) :
    C.readEmission (w.take b) r = C.readEmission w r := by
  have h := C.readEmission_append_left (w.take b) (w.drop b) r
    (by rw [List.length_take_of_le hb]; exact hr)
  rw [List.take_append_drop] at h
  exact h.symm

theorem compressor_interval_local_output (C : Compressor) (w : Word)
    (a b : ℕ) (hab : a ≤ b) (hb : b ≤ w.length)
    (c : C.toPushdown.Config) (base : List (Fin C.symbols))
    (hs : C.atRead w a = C.toPushdown.addStackTail c base)
    (hv : (C.toPushdown.rebasedControl c).Defined C.timing
      (compressorReadWord w a b)) :
    C.localOutput c (compressorReadWord w a b) =
      compressorRangeOutput C w a b := by
  let u := w.take a
  let v := compressorReadWord w a b
  have hu : u.length = a := List.length_take_of_le (hab.trans hb)
  have hvlen : v.length = b-a := compressor_readWord_length w a b hab hb
  have huv : u ++ v = w.take b := compressor_readWord_append w a b hab hb
  have hstart : C.atRead u u.length = C.toPushdown.addStackTail c base := by
    rw [hu]
    exact (compressor_atRead_take C w a a le_rfl (hab.trans hb)).trans hs
  calc
    _ = C.suffixEmission u v :=
      (C.suffixEmission_eq_localOutput u v c base hstart hv).symm
    _ = (List.ofFn (fun j : Fin (b-a) => C.readEmission (w.take b) (a+j.val))).flatten := by
      unfold Compressor.suffixEmission
      rw [huv, hu, hvlen]
    _ = _ := by
      unfold compressorRangeOutput
      rw [compressor_range_map_ofFn]
      apply congrArg List.flatten
      apply congrArg List.ofFn
      funext j
      exact compressor_readEmission_take C w b (a+j.val) (by have := j.isLt; omega) hb

theorem compressor_interval_local_end (C : Compressor) (w : Word)
    (a b : ℕ) (hab : a ≤ b) (hb : b ≤ w.length)
    (c : C.toPushdown.Config) (base : List (Fin C.symbols))
    (hs : C.atRead w a = C.toPushdown.addStackTail c base)
    (hv : (C.toPushdown.rebasedControl c).Defined C.timing
      (compressorReadWord w a b)) :
    C.localEndState c (compressorReadWord w a b) = (C.atRead w b).state := by
  let u := w.take a
  let v := compressorReadWord w a b
  have hu : u.length = a := List.length_take_of_le (hab.trans hb)
  have huv : u ++ v = w.take b := compressor_readWord_append w a b hab hb
  have hstart : C.atRead u u.length = C.toPushdown.addStackTail c base := by
    rw [hu]
    exact (compressor_atRead_take C w a a le_rfl (hab.trans hb)).trans hs
  have h := C.endState_eq_localEndState u v c base hstart hv
  rw [huv, List.length_take_of_le hb, compressor_atRead_take C w b b le_rfl hb] at h
  exact h.symm

theorem compressor_block_start_reachable (C : Compressor) (w : Word)
    (k i : ℕ) (hb : (i+1)*k ≤ w.length) :
    ∃ base : List (Fin C.symbols),
      base.length = minHeight C.storageGambler w k i-1 ∧
      C.atRead w (i*k) =
        C.toPushdown.addStackTail (compressorBlockStart C w k i) base := by
  obtain ⟨base,hbase,hattach,_⟩ :=
    block_local_start C.storageGambler w k i (C.storageGambler_defined w) hb
  refine ⟨base,hbase,?_⟩
  change C.atRead w (i*k) =
    stackExtend C.toPushdown (compressorBlockStart C w k i) base
  exact hattach.symm

theorem compressor_block_local_defined (C : Compressor) (w : Word)
    (k i : ℕ) (hb : (i+1)*k ≤ w.length) :
    (C.toPushdown.rebasedControl (compressorBlockStart C w k i)).Defined
      C.timing (compressorBlockWord w k i) := by
  let G := C.storageGambler
  have hab : i*k ≤ (i+1)*k := Nat.mul_le_mul_right k (Nat.le_succ i)
  obtain ⟨base,hbase,hs⟩ := compressor_block_start_reachable C w k i hb
  apply compressor_interval_local_defined C w (i*k) ((i+1)*k) hab hb
    (compressorBlockStart C w k i) base hs
  intro t ht he
  have hmin := block_minHeight_le_at G w k i t ht he
  have hminPos : 1 ≤ minHeight G w k i :=
    compressor_minHeight_pos G w k i (C.storageGambler_defined w) hb
  change base.length < (stackAt G w t).length
  change base.length = minHeight G w k i - 1 at hbase
  rw [hbase]
  omega

theorem compressor_block_local_output (C : Compressor) (w : Word)
    (k i : ℕ) (hb : (i+1)*k ≤ w.length) :
    C.localOutput (compressorBlockStart C w k i) (compressorBlockWord w k i) =
      compressorRangeOutput C w (i*k) ((i+1)*k) := by
  have hab : i*k ≤ (i+1)*k := Nat.mul_le_mul_right k (Nat.le_succ i)
  obtain ⟨base,_,hs⟩ := compressor_block_start_reachable C w k i hb
  exact compressor_interval_local_output C w _ _ hab hb
    (compressorBlockStart C w k i) base hs
    (compressor_block_local_defined C w k i hb)

theorem compressor_block_local_end (C : Compressor) (w : Word)
    (k i : ℕ) (hb : (i+1)*k ≤ w.length) :
    C.localEndState (compressorBlockStart C w k i) (compressorBlockWord w k i) =
      (C.atRead w ((i+1)*k)).state := by
  have hab : i*k ≤ (i+1)*k := Nat.mul_le_mul_right k (Nat.le_succ i)
  obtain ⟨base,_,hs⟩ := compressor_block_start_reachable C w k i hb
  exact compressor_interval_local_end C w _ _ hab hb
    (compressorBlockStart C w k i) base hs
    (compressor_block_local_defined C w k i hb)

/-- Losslessness is used only for a local configuration that occurs
above a bottom portion in a reachable global snapshot. -/
theorem compressor_reachable_decoding (C : Compressor) (hC : C.Lossless)
    (c : C.toPushdown.Config) (hc : compressorReachableLocal C c)
    (v z : Word)
    (hv : (C.toPushdown.rebasedControl c).Defined C.timing v)
    (hz : (C.toPushdown.rebasedControl c).Defined C.timing z)
    (he : C.localOutput c v = C.localOutput c z)
    (hf : C.localEndState c v = C.localEndState c z) : v = z := by
  obtain ⟨u,base,hu⟩ := hc
  exact C.local_decoding_unique hC u v z c base hu hv hz he hf

def compressorBlockAdmissible (C : Compressor) (k : ℕ)
    (q : Fin C.states × Fin C.states) (ss : List (Fin C.symbols))
    (v : Fin k → Bit) : Prop :=
  let c := segmentStart C.storageGambler q.1 ss
  compressorReachableLocal C c ∧
    (C.toPushdown.rebasedControl c).Defined C.timing (List.ofFn v) ∧
    C.localEndState c (List.ofFn v) = q.2

def compressorBlockKernel (C : Compressor) (k : ℕ)
    (q : Fin C.states × Fin C.states) (ss : List (Fin C.symbols))
    (v : Fin k → Bit) : ℝ := by
  classical
  exact if compressorBlockAdmissible C k q ss v then
    compressorWordWeight (C.emissionBound*k)
      (C.localOutput (segmentStart C.storageGambler q.1 ss) (List.ofFn v))
    else 0

theorem compressor_block_admissible (C : Compressor) (w : Word)
    (k i : ℕ) (hb : (i+1)*k ≤ w.length) :
    compressorBlockAdmissible C k (compressorBlockStates C w k i)
      (consumedSegment C.storageGambler w k i) (compressorBlockVector w k i) := by
  have ha : i*k ≤ w.length :=
    (Nat.mul_le_mul_right k (Nat.le_succ i)).trans hb
  obtain ⟨base,_,hs⟩ := compressor_block_start_reachable C w k i hb
  have hreach : compressorReachableLocal C (compressorBlockStart C w k i) := by
    refine ⟨w.take (i*k),base,?_⟩
    rw [List.length_take_of_le ha]
    exact (compressor_atRead_take C w (i*k) (i*k) le_rfl ha).trans hs
  unfold compressorBlockAdmissible
  dsimp only
  rw [compressor_block_spelling w k i hb]
  change compressorReachableLocal C (compressorBlockStart C w k i) ∧
    (C.toPushdown.rebasedControl (compressorBlockStart C w k i)).Defined
      C.timing (compressorBlockWord w k i) ∧
    C.localEndState (compressorBlockStart C w k i) (compressorBlockWord w k i) =
      (C.atRead w ((i+1)*k)).state
  exact ⟨hreach,compressor_block_local_defined C w k i hb,
    compressor_block_local_end C w k i hb⟩

theorem compressor_block_kernel_nonneg (C : Compressor) (k : ℕ)
    (q : Fin C.states × Fin C.states) (ss : List (Fin C.symbols))
    (v : Fin k → Bit) : 0 ≤ compressorBlockKernel C k q ss v := by
  unfold compressorBlockKernel
  split
  · exact compressor_word_weight_nonneg _ _
  · exact le_rfl

theorem compressor_block_kernel_sum (C : Compressor) (hC : C.Lossless)
    (k : ℕ) (q : Fin C.states × Fin C.states) (ss : List (Fin C.symbols)) :
    ∑ v : Fin k → Bit, compressorBlockKernel C k q ss v ≤ 1 := by
  classical
  let c := segmentStart C.storageGambler q.1 ss
  let V : Finset (Fin k → Bit) :=
    Finset.univ.filter (compressorBlockAdmissible C k q ss)
  let F : (Fin k → Bit) → Word := fun v => C.localOutput c (List.ofFn v)
  let P := compressorWordWeight (C.emissionBound*k)
  have hinj : Set.InjOn F (↑V : Set (Fin k → Bit)) := by
    intro v hv z hz he
    have hv' : compressorBlockAdmissible C k q ss v :=
      (Finset.mem_filter.mp (show v ∈ V from hv)).2
    have hz' : compressorBlockAdmissible C k q ss z :=
      (Finset.mem_filter.mp (show z ∈ V from hz)).2
    change compressorReachableLocal C c ∧
      (C.toPushdown.rebasedControl c).Defined C.timing (List.ofFn v) ∧
      C.localEndState c (List.ofFn v) = q.2 at hv'
    change compressorReachableLocal C c ∧
      (C.toPushdown.rebasedControl c).Defined C.timing (List.ofFn z) ∧
      C.localEndState c (List.ofFn z) = q.2 at hz'
    apply List.ofFn_injective
    exact compressor_reachable_decoding C hC c hv'.1 (List.ofFn v) (List.ofFn z)
      hv'.2.1 hz'.2.1 he (hv'.2.2.trans hz'.2.2.symm)
  calc
    _ = ∑ v ∈ V, P (F v) := by
      unfold V
      rw [Finset.sum_filter]
      rfl
    _ = ∑ v ∈ V.image F, P v :=
      (Finset.sum_image hinj).symm
    _ ≤ 1 := compressor_word_weight_sum _ _

theorem compressor_block_kernel_score (C : Compressor) (w : Word)
    (k i : ℕ) (hb : (i+1)*k ≤ w.length) :
    let K := compressorBlockKernel C k (compressorBlockStates C w k i)
      (consumedSegment C.storageGambler w k i) (compressorBlockVector w k i)
    0 < K ∧ logBits (1/K) =
      ((compressorRangeOutput C w (i*k) ((i+1)*k)).length : ℝ) +
        logBits ((C.emissionBound*k : ℕ) + 1 : ℝ) := by
  dsimp only
  have ha := compressor_block_admissible C w k i hb
  unfold compressorBlockKernel
  rw [ite_eq_left ha, compressor_block_spelling w k i hb]
  change 0 < compressorWordWeight (C.emissionBound*k)
    (C.localOutput (compressorBlockStart C w k i) (compressorBlockWord w k i)) ∧
      logBits (1 / compressorWordWeight (C.emissionBound*k)
        (C.localOutput (compressorBlockStart C w k i) (compressorBlockWord w k i))) =
          ((compressorRangeOutput C w (i*k) ((i+1)*k)).length : ℝ) +
            logBits ((C.emissionBound*k : ℕ) + 1 : ℝ)
  rw [compressor_block_local_output C w k i hb]
  have hlen := compressor_rangeOutput_bound C w (i*k) ((i+1)*k)
  have he : (i+1)*k-i*k = k := by rw [Nat.succ_mul]; omega
  rw [he, Nat.mul_comm k C.emissionBound] at hlen
  exact compressor_word_weight_score _ _ hlen

private theorem compressor_logBits_mul_pos {x y : ℝ}
    (hx : 0 < x) (hy : 0 < y) :
    logBits (x*y) = logBits x + logBits y := by
  simp only [logBits, Real.log_mul hx.ne' hy.ne', add_div]

theorem compressor_block_entropy_bound (C : Compressor) (hC : C.Lossless)
    (w : Word) (k N : ℕ) (hN : 1 ≤ N) (hw : w.length = N*k) :
    alignedEntropy w k N ≤
      segmentEntropy C.storageGambler w k N +
      ((C.output w).length : ℝ) / N +
      2 * logBits (C.states : ℝ) +
      logBits ((C.emissionBound*k : ℕ) + 1 : ℝ) := by
  classical
  let B := compressorBlockVector w k
  let Q := compressorBlockStates C w k
  let S := consumedSegment C.storageGambler w k
  let K := compressorBlockKernel C k
  let D := logBits ((C.emissionBound*k : ℕ) + 1 : ℝ)
  have hb (i : ℕ) (hi : i ∈ Finset.range N) : (i+1)*k ≤ w.length := by
    rw [hw]
    exact Nat.mul_le_mul_right k (Nat.succ_le_of_lt (Finset.mem_range.mp hi))
  have hscore (i : ℕ) (hi : i ∈ Finset.range N) :
      0 < K (Q i) (S i) (B i) ∧
      logBits (1 / K (Q i) (S i) (B i)) =
        ((compressorRangeOutput C w (i*k) ((i+1)*k)).length : ℝ) + D :=
    compressor_block_kernel_score C w k i (hb i hi)
  have H := sampleKernel_entropy_label_bound (Finset.range N)
    ⟨0,Finset.mem_range.mpr (by omega)⟩ B Q S K
    (fun q ss v => compressor_block_kernel_nonneg C k q ss v)
    (fun q ss => compressor_block_kernel_sum C hC k q ss)
    (fun i hi => (hscore i hi).1)
  have hsum :
      (∑ i ∈ Finset.range N, logBits (1 / K (Q i) (S i) (B i))) =
        ((C.output w).length : ℝ) + (N : ℝ)*D := by
    calc
      _ = ∑ i ∈ Finset.range N,
          ((((compressorRangeOutput C w (i*k) ((i+1)*k)).length : ℝ) + D)) := by
        apply Finset.sum_congr rfl
        intro i hi
        exact (hscore i hi).2
      _ = (∑ i ∈ Finset.range N,
            ((compressorRangeOutput C w (i*k) ((i+1)*k)).length : ℝ)) +
          (∑ i ∈ Finset.range N, D) := by
        rw [Finset.sum_add_distrib]
      _ = _ := by
        have hcast : (∑ i ∈ Finset.range N,
            ((compressorRangeOutput C w (i*k) ((i+1)*k)).length : ℝ)) =
            ((C.output w).length : ℝ) := by
          exact_mod_cast compressor_block_output_sum C w k N hw
        rw [hcast, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hn : (N : ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  have hcost :
      (∑ i ∈ Finset.range N, logBits (1 / K (Q i) (S i) (B i))) / (N : ℝ) =
        ((C.output w).length : ℝ) / (N : ℝ) + D := by
    rw [hsum, add_div, mul_comm (N : ℝ) D, mul_div_assoc, div_self hn, mul_one]
  have hstate : logBits (Fintype.card (Fin C.states × Fin C.states) : ℝ) =
      2 * logBits (C.states : ℝ) := by
    have hp : (0 : ℝ) < C.states :=
      Nat.cast_pos.mpr (Nat.zero_lt_of_lt C.start.state.isLt)
    simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
    rw [compressor_logBits_mul_pos hp hp]
    ring
  rw [Finset.card_range, hcost, hstate] at H
  rw [alignedEntropy_eq_empiricalSurprisal w k N hN, segmentEntropy_eq_empiricalSurprisal]
  change empiricalSurprisal (Finset.range N) B ≤
    empiricalSurprisal (Finset.range N) S + ((C.output w).length : ℝ) / N +
      2 * logBits (C.states : ℝ) + D
  linarith only [H]

end
end Agafonov.Algthermo.Storage
