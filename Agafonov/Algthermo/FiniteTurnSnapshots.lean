import Agafonov.Algthermo.FiniteTurnTrace
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic.NormNum

/-!
# Defined snapshots and the height of finite-turn computations

Defined executions depend only on the letters they have consumed,
rather than on the number of silent steps. Successful computations
therefore have well-defined tape heights at all machine times. The
consumed segments of a finite-turn computation have a uniform finite
length bound, independent of the block size and input horizon.
-/

namespace Agafonov.Algthermo.Storage

open Filter
open scoped BigOperators Classical
noncomputable section

namespace Control

variable {C : Type}

/-- A defined trace can be transferred using agreement only on its
actually consumed input positions. -/
theorem trace_transfer_of_rank (M : Control C) (w v : Word) :
    ∀ t c r, M.trace w t = some (c,r) →
      (∀ j < r, w[j]? = v[j]?) →
      M.trace v t = some (c,r) := by
  intro t
  induction t with
  | zero =>
      intro c r h _
      exact h
  | succ t ih =>
      intro c r h hagree
      cases hp : M.trace w t with
      | none => simp [Control.trace,hp] at h
      | some cr =>
          rcases cr with ⟨d,s⟩
          cases hs : M.silent d with
          | true =>
              cases ha : M.advance d none with
              | none => simp [Control.trace,hp,hs,ha] at h
              | some e =>
                  have E : (e,s) = (c,r) := by
                    simpa [Control.trace,hp,hs,ha] using h
                  have hr : s = r := congrArg Prod.snd E
                  have hv := ih d s hp
                    (fun j hj => hagree j (by omega))
                  calc
                    M.trace v (t+1) = some (e,s) := by
                      simp [Control.trace,hv,hs,ha]
                    _ = some (c,r) := congrArg some E
          | false =>
              cases hb : w[s]? with
              | none => simp [Control.trace,hp,hs,hb] at h
              | some a =>
                  cases ha : M.advance d (some a) with
                  | none => simp [Control.trace,hp,hs,hb,ha] at h
                  | some e =>
                      have E : (e,s+1) = (c,r) := by
                        simpa [Control.trace,hp,hs,hb,ha] using h
                      have hr : s+1 = r := congrArg Prod.snd E
                      have hv := ih d s hp
                        (fun j hj => hagree j (by omega))
                      have hvb : v[s]? = some a :=
                        (hagree s (by omega)).symm.trans hb
                      calc
                        M.trace v (t+1) = some (e,s+1) := by
                          simp [Control.trace,hv,hs,hvb,ha]
                        _ = some (c,r) := congrArg some E

/-- At a read rank covered by both input windows, snapshot candidates
are exactly the same, for either timing convention. -/
theorem atSnapshot_window_iff (M : Control C) (τ : Timing)
    (x : Tape) (n m r t : ℕ) (hn : r ≤ n) (hm : r ≤ m) :
    M.atSnapshot τ (prefixList x n) r t ↔
      M.atSnapshot τ (prefixList x m) r t := by
  have hagree : ∀ j < r, (prefixList x n)[j]? =
      (prefixList x m)[j]? := by
    intro j hj
    have hfirst : j < n := hj.trans_le hn
    have hsecond : j < m := hj.trans_le hm
    simp [prefixList,hfirst,hsecond]
  constructor
  · rintro ⟨c,hc,hs⟩
    exact ⟨c,trace_transfer_of_rank M _ _ t c r hc hagree,hs⟩
  · rintro ⟨c,hc,hs⟩
    exact ⟨c,trace_transfer_of_rank M _ _ t c r hc
      (fun j hj => (hagree j hj).symm),hs⟩

/-- Earliest snapshot times agree, including when the candidates
are empty. -/
theorem time_window_eq (M : Control C) (τ : Timing)
    (x : Tape) (n m r : ℕ) (hn : r ≤ n) (hm : r ≤ m) :
    M.time τ (prefixList x n) r = M.time τ (prefixList x m) r := by
  have E : M.atSnapshot τ (prefixList x n) r =
      M.atSnapshot τ (prefixList x m) r := by
    funext t
    exact propext (atSnapshot_window_iff M τ x n m r t hn hm)
  unfold Control.time
  rw [E]

/-- A defined snapshot on a word has a trace at its selected time. -/
theorem time_spec_of_snapshot_some (M : Control C) (τ : Timing)
    (w : Word) (r : ℕ) (h : (M.snapshot τ w r).isSome = true) :
    ∃ t, M.time τ w r = some t ∧ M.atSnapshot τ w r t := by
  by_cases he : ∃ t, M.atSnapshot τ w r t
  · exact ⟨Nat.find he,by simp [Control.time,he],Nat.find_spec he⟩
  · simp [Control.snapshot,Control.time,he] at h

/-- The snapshot configurations themselves agree on windows covering
the same rank. -/
theorem snapshot_window_eq (M : Control C) (τ : Timing)
    (x : Tape) (n m r : ℕ) (hn : r ≤ n) (hm : r ≤ m) :
    M.snapshot τ (prefixList x n) r =
      M.snapshot τ (prefixList x m) r := by
  have H := time_window_eq M τ x n m r hn hm
  cases ht : M.time τ (prefixList x n) r with
  | none =>
      rw [ht] at H
      simp [Control.snapshot,ht,← H]
  | some t =>
      rw [ht] at H
      have he : ∃ u, M.atSnapshot τ (prefixList x n) r u := by
        by_cases h : ∃ u, M.atSnapshot τ (prefixList x n) r u
        · exact h
        · simp [Control.time,h] at ht
      have et : Nat.find he = t := by
        simpa [Control.time,he] using ht
      obtain ⟨c,hc,_⟩ := Nat.find_spec he
      rw [et] at hc
      have hcm : M.trace (prefixList x m) t = some (c,r) :=
        trace_transfer_of_rank M _ _ t c r hc (by
          intro j hj
          have hfirst : j < n := hj.trans_le hn
          have hsecond : j < m := hj.trans_le hm
          simp [prefixList,hfirst,hsecond])
      simp [Control.snapshot,ht,← H,hc,hcm]

/-- No earlier trace can be undefined when a later trace is defined. -/
theorem trace_exists_before (M : Control C) (w : Word)
    {s t : ℕ} (hst : s ≤ t) {c : C} {r : ℕ}
    (ht : M.trace w t = some (c,r)) :
    ∃ d u, M.trace w s = some (d,u) := by
  cases hs : M.trace w s with
  | none =>
      obtain ⟨a,ha⟩ := Nat.exists_eq_add_of_le hst
      have hf : M.trace w t = none := by
        rw [ha]
        exact trace_none_add M w (n := a) hs
      rw [hf] at ht
      cases ht
  | some cr =>
      exact ⟨cr.1,cr.2,rfl⟩

/-- A finite-word defined trace agrees with the tape trace at that
machine time, even when the machine has taken more steps than the
word has letters. -/
theorem trace_tape_of_defined (M : Control C) (x : Tape)
    (n t : ℕ) (c : C) (r : ℕ)
    (h : M.trace (prefixList x n) t = some (c,r)) :
    M.trace (prefixList x t) t = some (c,r) := by
  by_cases ht : t ≤ n
  · rw [← trace_initial_window M x t n ht]
    exact h
  · have hn : n+(t-n) = t := by omega
    have H := trace_window_extension_of_defined M x n (t-n) t c r h
    rwa [hn] at H

end Control

/-- Every individual wager weight belongs to the unit interval. -/
theorem wager_weight_le_one (W : Wager) (a : Bit) :
    W.weight a ≤ 1 := by
  calc
    W.weight a ≤ ∑ b, W.weight b :=
      Finset.single_le_sum (fun b _ => W.nonneg b) (Finset.mem_univ a)
    _ = 1 := W.total

/-- Defined and undefined word masses both belong to the unit interval. -/
theorem storage_mass_bounds {C : Type} (M : Control C) (τ : Timing)
    (bet : C → Wager) (w : Word) : 0 ≤ mass M τ bet w ∧ mass M τ bet w ≤ 1 := by
  unfold mass
  split
  · have h (r : Fin w.length) :
        0 ≤ ((M.snapshot τ w r).map
          (fun c => ((bet c).weight (w.get r) : ℝ))).getD 0 ∧
        ((M.snapshot τ w r).map
          (fun c => ((bet c).weight (w.get r) : ℝ))).getD 0 ≤ 1 := by
      cases E : M.snapshot τ w r with
      | none => simp
      | some c =>
          simp only [Option.map_some,Option.getD_some]
          constructor
          · exact_mod_cast (bet c).nonneg (w.get r)
          · exact_mod_cast wager_weight_le_one (bet c) (w.get r)
    exact ⟨Finset.prod_nonneg (fun r _ => (h r).1),
      Finset.prod_le_one (fun r _ => (h r).1) (fun r _ => (h r).2)⟩
  · exact ⟨le_rfl,zero_le_one⟩

/-- A positive word mass entails the full defined-snapshot condition. -/
theorem defined_of_wordMass_pos (G : PushdownGambler) (w : Word)
    (h : 0 < G.wordMass w) : G.toPushdown.control.Defined G.timing w := by
  by_cases hd : G.toPushdown.control.Defined G.timing w
  · exact hd
  · simp [PushdownGambler.wordMass,mass,hd] at h

/-- Both success notions give arbitrarily late lengths above every
fixed gale threshold. -/
theorem storage_success_cofinal (strong : Bool) (μ : Mass)
    (s : ℝ) (x : Tape) (h : succeeds strong μ s x)
    (B : ℝ) (N : ℕ) :
    ∃ n ≥ N, B ≤ gale μ s (prefixList x n) := by
  cases strong with
  | false =>
      change Multihead.Success (gale μ s) x at h
      exact (Multihead.success_iff_limsupInfinite (gale μ s) x).mp h B N
  | true =>
      change Multihead.StrongSuccess (gale μ s) x at h
      obtain ⟨U,hU⟩ := Filter.tendsto_atTop_atTop.mp h B
      exact ⟨max U N,le_max_right _ _,hU _ (le_max_left _ _)⟩

/-- A successful pushdown exponent is nonnegative, without an
a priori restriction on the real success parameter. -/
theorem pushdown_success_nonneg (G : PushdownGambler) (x : Tape)
    (s : ℝ) (strong : Bool) (h : succeeds strong G.wordMass s x) :
    0 ≤ s := by
  apply le_of_not_gt
  intro hs
  obtain ⟨n,_,hn⟩ := storage_success_cofinal strong G.wordMass s x h 2 0
  have hm := storage_mass_bounds G.toPushdown.control G.timing
    (fun c => G.bet c.state c.top) (prefixList x n)
  change 0 ≤ G.wordMass (prefixList x n) ∧
    G.wordMass (prefixList x n) ≤ 1 at hm
  have H : (2 : ℝ)^(s*((prefixList x n).length : ℝ)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
      (mul_nonpos_of_nonpos_of_nonneg hs.le (Nat.cast_nonneg _))
  have hg : gale G.wordMass s (prefixList x n) ≤ 1 := by
    unfold gale
    exact (mul_le_of_le_one_left hm.1 H).trans hm.2
  exact (by norm_num : ¬ (2 : ℝ) ≤ 1) (hn.trans hg)

/-- A successful computation has positive mass at cofinally many
input lengths. -/
theorem pushdown_success_positive_windows (G : PushdownGambler) (x : Tape)
    (s : ℝ) (strong : Bool) (h : succeeds strong G.wordMass s x) :
    ∀ N, ∃ n ≥ N, 0 < G.wordMass (prefixList x n) := by
  intro N
  obtain ⟨n,hn,hg⟩ := storage_success_cofinal strong G.wordMass s x h 1 N
  refine ⟨n,hn,?_⟩
  apply lt_of_not_ge
  intro hmass
  have H : gale G.wordMass s (prefixList x n) ≤ 0 := by
    unfold gale
    exact mul_nonpos_of_nonneg_of_nonpos (Real.rpow_nonneg (by norm_num) _) hmass
  exact (by norm_num : ¬ (1 : ℝ) ≤ 0) (hg.trans H)

/-- For a defined word the selected clock gives a defined trace at
the specified input rank. -/
theorem snapshotClock_trace (G : PushdownGambler) (w : Word)
    (r : ℕ) (hr : r ≤ w.length)
    (hd : G.toPushdown.control.Defined G.timing w) :
    ∃ c, G.toPushdown.control.trace w (snapshotClock G w r) = some (c,r) := by
  obtain ⟨t,ht,c,hc,_⟩ := Control.time_spec_of_snapshot_some
    G.toPushdown.control G.timing w r (hd r hr)
  exact ⟨c,by simpa [snapshotClock,ht] using hc⟩

/-- Snapshot clocks never precede their input ranks. -/
theorem read_le_snapshotClock (G : PushdownGambler) (w : Word)
    (r : ℕ) (hr : r ≤ w.length)
    (hd : G.toPushdown.control.Defined G.timing w) :
    r ≤ snapshotClock G w r := by
  obtain ⟨c,hc⟩ := snapshotClock_trace G w r hr hd
  exact Control.trace_read_le_time G.toPushdown.control w _ c r hc

/-- Every input window of a successful tape is defined at all of
its ranks. The larger positive-mass window can be shortened even
when its snapshot times include arbitrarily many silent steps. -/
theorem successful_windows_defined (G : PushdownGambler) (x : Tape)
    (s : ℝ) (strong : Bool) (h : succeeds strong G.wordMass s x) :
    ∀ n, G.toPushdown.control.Defined G.timing (prefixList x n) := by
  intro n r hr
  have hrn : r ≤ n := by simpa using hr
  obtain ⟨m,hm,hpos⟩ := pushdown_success_positive_windows G x s strong h n
  have hd := defined_of_wordMass_pos G _ hpos
  rw [Control.snapshot_window_eq G.toPushdown.control G.timing x n m r
    hrn (hrn.trans hm)]
  exact hd r (by simpa using hrn.trans hm)

/-- All machine-time heights of a successful run are defined. -/
theorem successful_tape_heights_defined (G : PushdownGambler)
    (x : Tape) (s : ℝ) (strong : Bool) (h : succeeds strong G.wordMass s x) :
    ∀ t, ∃ a, G.toPushdown.height x t = some a := by
  intro t
  obtain ⟨n,hn,hpos⟩ := pushdown_success_positive_windows G x s strong h t
  let w := prefixList x n
  have hd := defined_of_wordMass_pos G w hpos
  obtain ⟨c,hc⟩ := snapshotClock_trace G w n (by simp [w]) hd
  have htime := read_le_snapshotClock G w n (by simp [w]) hd
  obtain ⟨d,r,hr⟩ := Control.trace_exists_before G.toPushdown.control w
    (hn.trans htime) hc
  have ht := Control.trace_tape_of_defined G.toPushdown.control x n t d r hr
  exact ⟨d.tail.length+1,by simp [Pushdown.height,ht]⟩

/-- The height of any defined finite-window stack is its tape
height, with no restriction relating machine time to input length. -/
theorem stackAt_length_of_defined_trace (G : PushdownGambler) (x : Tape)
    (n t : ℕ) (c : G.toPushdown.Config) (r : ℕ)
    (h : G.toPushdown.control.trace (prefixList x n) t = some (c,r)) :
    (stackAt G (prefixList x n) t).length =
      (G.toPushdown.height x t).getD 0 := by
  have ht := Control.trace_tape_of_defined G.toPushdown.control x n t c r h
  simp [stackAt,Pushdown.height,h,ht]

/-- All block segments on a successful finite-turn tape have a
single finite length bound. Early segments are bounded by the
finite initial collection of tape heights; late segments have
length at most one. -/
theorem finiteTurns_consumedSegment_uniform_length
    (G : PushdownGambler) (x : Tape) (s : ℝ) (strong : Bool)
    (hfinite : finiteTurns G.toPushdown x)
    (hsuccess : succeeds strong G.wordMass s x) :
    ∃ B : ℕ, 1 ≤ B ∧ ∀ k N i : ℕ, i < N →
      (consumedSegment G (prefixList x (N*k)) k i).length ≤ B := by
  obtain ⟨U,hU⟩ := finiteTurns_height_tail_order G.toPushdown x
    (successful_tape_heights_defined G x s strong hsuccess) hfinite
  let B := 1+∑ t ∈ Finset.range U, (G.toPushdown.height x t).getD 0
  refine ⟨B,by dsimp [B]; omega,?_⟩
  intro k N i hi
  let w := prefixList x (N*k)
  let a := snapshotClock G w (i*k)
  let e := snapshotClock G w ((i+1)*k)
  have hd := successful_windows_defined G x s strong hsuccess (N*k)
  have hstart : i*k ≤ w.length := by
    simpa [w] using Nat.mul_le_mul_right k hi.le
  have hend : (i+1)*k ≤ w.length := by
    simpa [w] using Nat.mul_le_mul_right k (Nat.succ_le_of_lt hi)
  obtain ⟨c,hc⟩ := snapshotClock_trace G w (i*k) hstart hd
  obtain ⟨d,hdend⟩ := snapshotClock_trace G w ((i+1)*k) hend hd
  have hheight : (stackAt G w a).length =
      (G.toPushdown.height x a).getD 0 :=
    stackAt_length_of_defined_trace G x (N*k) a c (i*k) hc
  by_cases ha : a < U
  · have hsum : (G.toPushdown.height x a).getD 0 ≤
        ∑ t ∈ Finset.range U, (G.toPushdown.height x t).getD 0 :=
      Finset.single_le_sum
        (f := fun t : ℕ => (G.toPushdown.height x t).getD 0)
        (fun t _ => Nat.zero_le ((G.toPushdown.height x t).getD 0))
        (Finset.mem_range.mpr ha)
    change (consumedSegment G w k i).length ≤ B
    unfold consumedSegment
    simp only [List.length_drop]
    change (stackAt G w a).length-(minHeight G w k i-1) ≤ B
    have hb : (stackAt G w a).length ≤ B := by
      rw [hheight]
      dsimp [B]
      omega
    exact (Nat.sub_le _ _).trans hb
  · have H : (consumedSegment G w k i).length ≤ 1 := by
      apply consumedSegment_length_le_one_of_block_lower_bound
      intro t ht
      change t ∈ List.range' a (e+1-a) at ht
      obtain ⟨j,hj,heq⟩ := List.mem_range'.mp ht
      simp only [Nat.one_mul] at heq
      have hat : a ≤ t := by omega
      have hte : t ≤ e := by omega
      obtain ⟨z,r,hz⟩ := Control.trace_exists_before
        G.toPushdown.control w hte hdend
      obtain ⟨l,l',hl,hl',hle⟩ := hU a t (Nat.le_of_not_lt ha) hat
      have hheight' : (stackAt G w t).length =
          (G.toPushdown.height x t).getD 0 :=
        stackAt_length_of_defined_trace G x (N*k) t z r hz
      change (stackAt G w a).length ≤ (stackAt G w t).length
      rw [hheight,hheight',hl,hl']
      exact hle
    change (consumedSegment G w k i).length ≤ B
    exact H.trans (by dsimp [B]; omega)

end
end Agafonov.Algthermo.Storage

#print axioms Agafonov.Algthermo.Storage.Control.trace_transfer_of_rank
#print axioms Agafonov.Algthermo.Storage.Control.atSnapshot_window_iff
#print axioms Agafonov.Algthermo.Storage.Control.time_window_eq
#print axioms Agafonov.Algthermo.Storage.Control.time_spec_of_snapshot_some
#print axioms Agafonov.Algthermo.Storage.Control.snapshot_window_eq
#print axioms Agafonov.Algthermo.Storage.Control.trace_exists_before
#print axioms Agafonov.Algthermo.Storage.Control.trace_tape_of_defined
#print axioms Agafonov.Algthermo.Storage.wager_weight_le_one
#print axioms Agafonov.Algthermo.Storage.storage_mass_bounds
#print axioms Agafonov.Algthermo.Storage.defined_of_wordMass_pos
#print axioms Agafonov.Algthermo.Storage.storage_success_cofinal
#print axioms Agafonov.Algthermo.Storage.pushdown_success_nonneg
#print axioms Agafonov.Algthermo.Storage.pushdown_success_positive_windows
#print axioms Agafonov.Algthermo.Storage.snapshotClock_trace
#print axioms Agafonov.Algthermo.Storage.read_le_snapshotClock
#print axioms Agafonov.Algthermo.Storage.successful_windows_defined
#print axioms Agafonov.Algthermo.Storage.successful_tape_heights_defined
#print axioms Agafonov.Algthermo.Storage.stackAt_length_of_defined_trace
#print axioms Agafonov.Algthermo.Storage.finiteTurns_consumedSegment_uniform_length
