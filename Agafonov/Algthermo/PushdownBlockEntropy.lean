import Agafonov.Algthermo.CounterBlockKernel
import Agafonov.Algthermo.FiniteKernelEntropy
import Mathlib.Algebra.BigOperators.Fin

/-!
# Local pushdown block probability

A fixed lower stack is invisible while the run retains at least one
cell above it. The restarted computation preserves the earliest
eligible snapshots, not just the read ranks. This gives a finite
probability kernel on the words of a block, and an exact accounting
of the wagers on the original word.
-/

namespace Agafonov.Algthermo.Storage

open scoped BigOperators Classical

noncomputable section

/-- Attach a frozen lower stack to a nonempty local configuration.
Both tails are stored top first. -/
def stackExtend (M : Pushdown) (c : M.Config)
    (base : List (Fin M.symbols)) : M.Config :=
  ⟨c.state, c.top, c.tail ++ base⟩

/-- Restart the same transition system from a specified configuration. -/
def segmentControl (M : Pushdown) (c : M.Config) : Control M.Config :=
  { M.control with initial := c }

/-- If the resulting stack has a cell above the frozen lower stack,
the transition is reproduced without that lower stack. -/
theorem stackExtend_advance (M : Pushdown) (c d : M.Config)
    (base : List (Fin M.symbols)) (e : Option Bit)
    (h : M.control.advance (stackExtend M c base) e = some d)
    (hheight : base.length ≤ d.tail.length) :
    ∃ z : M.Config, M.control.advance c e = some z ∧
      d = stackExtend M z base := by
  rcases c with ⟨q,a,l⟩
  cases ht : M.table q a e with
  | none => simp [Pushdown.control,stackExtend,ht] at h
  | some out =>
      rcases out with ⟨q',v⟩
      have hfull :
          M.control.advance (stackExtend M ⟨q,a,l⟩ base) e =
            (match (v ++ l) ++ base with
            | [] => none
            | b::bs => some (⟨q',b,bs⟩ : M.Config)) := by
        simp [Pushdown.control,stackExtend,ht,← List.append_assoc]
        rfl
      cases hv : v ++ l with
      | nil =>
          rw [hfull,hv] at h
          cases base with
          | nil => cases h
          | cons b bs =>
              have he : (⟨q',b,bs⟩ : M.Config) = d :=
                Option.some.inj h
              subst d
              change bs.length+1 ≤ bs.length at hheight
              omega
      | cons b bs =>
          rw [hfull,hv] at h
          refine ⟨⟨q',b,bs⟩,?_,?_⟩
          · simp [Pushdown.control,ht,hv]
          · exact (Option.some.inj h).symm

/-- Locality on a finite physical interval. The local word supplies
the letters between the two specified read ranks; a trace is required
only up to the specified endpoint. -/
theorem segment_trace_locality (M : Pushdown) (w v : Word)
    (s a k d : ℕ) (c f : M.Config) (base : List (Fin M.symbols))
    (hs : M.control.trace w s = some (stackExtend M c base,a))
    (he : M.control.trace w (s+d) = some (f,a+k))
    (hheight : ∀ j ≤ d, ∀ z u, M.control.trace w (s+j) = some (z,u) →
      base.length ≤ z.tail.length)
    (hreads : ∀ u < k, v[u]? = w[a+u]?) :
    ∀ j ≤ d, ∃ z : M.Config, ∃ u : ℕ,
      M.control.trace w (s+j) = some (stackExtend M z base,a+u) ∧
      (segmentControl M c).trace v j = some (z,u) := by
  intro j
  induction j with
  | zero =>
      intro _
      refine ⟨c,0,?_,rfl⟩
      simpa only [Nat.add_zero] using hs
  | succ j ih =>
      intro hj
      obtain ⟨y,u,hy,hl⟩ := ih (by omega)
      obtain ⟨z,r,hz⟩ := Control.trace_exists_before M.control w
        (show s+(j+1) ≤ s+d by omega) he
      have hnext : M.control.trace w (s+j+1) = some (z,r) := by
        simpa only [Nat.add_assoc] using hz
      have hlen := hheight (j+1) hj z r hz
      rcases Control.trace_adjacent_cases M.control w (s+j)
        (stackExtend M y base) z (a+u) r hy hnext with H | H
      · obtain ⟨hsil,hadv,hr⟩ := H
        obtain ⟨y',ha,hz'⟩ := stackExtend_advance M y z base none hadv hlen
        have hsil' : (segmentControl M c).silent y = true := hsil
        have ha' : (segmentControl M c).advance y none = some y' := ha
        refine ⟨y',u,?_,?_⟩
        · rw [hz',hr] at hz
          exact hz
        · simp [Control.trace,hl,hsil',ha']
      · obtain ⟨hsil,b,hb,hadv,hr⟩ := H
        have hhi := Control.trace_rank_order M.control w
          (show s+(j+1) ≤ s+d by omega) hz he
        have hu : u < k := by omega
        have hb' : v[u]? = some b := (hreads u hu).trans hb
        obtain ⟨y',ha,hz'⟩ :=
          stackExtend_advance M y z base (some b) hadv hlen
        have hsil' : (segmentControl M c).silent y = false := hsil
        have ha' : (segmentControl M c).advance y (some b) = some y' := ha
        refine ⟨y',u+1,?_,?_⟩
        · rw [hz',hr] at hz
          exact hz
        · simp [Control.trace,hl,hsil',hb',ha']

/-- The least eligible global snapshot within a local interval is
the least eligible snapshot of the restarted computation, under
either timing convention. -/
theorem segment_snapshot_locality (M : Pushdown) (τ : Timing)
    (w v : Word) (s a k d : ℕ) (c f : M.Config)
    (base : List (Fin M.symbols))
    (hs : M.control.trace w s = some (stackExtend M c base,a))
    (he : M.control.trace w (s+d) = some (f,a+k))
    (hheight : ∀ j ≤ d, ∀ z u, M.control.trace w (s+j) = some (z,u) →
      base.length ≤ z.tail.length)
    (hreads : ∀ u < k, v[u]? = w[a+u]?)
    (r t : ℕ) (hst : s ≤ t) (htd : t ≤ s+d)
    (ht : M.control.atSnapshot τ w (a+r) t)
    (hmin : ∀ l, M.control.atSnapshot τ w (a+r) l → t ≤ l) :
    ∃ z : M.Config,
      M.control.snapshot τ w (a+r) = some (stackExtend M z base) ∧
      (segmentControl M c).snapshot τ v r = some z := by
  have hsim := segment_trace_locality M w v s a k d c f base
    hs he hheight hreads
  obtain ⟨z,u,hg,hl⟩ := hsim (t-s) (by omega)
  rw [Nat.add_sub_of_le hst] at hg
  obtain ⟨y,hy,hyS⟩ := ht
  have E : (stackExtend M z base,a+u) = (y,a+r) :=
    Option.some.inj (hg.symm.trans hy)
  have hz : stackExtend M z base = y := congrArg Prod.fst E
  have hu : u = r := by
    have H := congrArg Prod.snd E
    omega
  rw [hu] at hl
  have hstable : τ = .late → (segmentControl M c).silent z = false := by
    intro hτ
    change M.control.silent (stackExtend M z base) = false
    rw [hz]
    exact hyS hτ
  have hleast (l : ℕ) (hc : (segmentControl M c).atSnapshot τ v r l) :
      t-s ≤ l := by
    by_cases hd : l ≤ d
    · obtain ⟨z',u',hg',hl'⟩ := hsim l hd
      obtain ⟨y',hy',hy'S⟩ := hc
      have E' : (z',u') = (y',r) := Option.some.inj (hl'.symm.trans hy')
      have hcfg : z' = y' := congrArg Prod.fst E'
      have hrank : u' = r := congrArg Prod.snd E'
      have hactual : M.control.atSnapshot τ w (a+r) (s+l) := by
        refine ⟨stackExtend M z' base,?_,?_⟩
        · simpa only [hrank] using hg'
        · intro hτ
          change (segmentControl M c).silent z' = false
          rw [hcfg]
          exact hy'S hτ
      have H := hmin (s+l) hactual
      omega
    · omega
  refine ⟨z,?_,Control.snapshot_eq_first_candidate
    (segmentControl M c) τ v r (t-s) z hl hstable hleast⟩
  rw [hz]
  exact Control.snapshot_eq_first_candidate M.control τ w (a+r) t
    y hy hyS hmin

/-- A total notation for the betting configuration. Its fallback is
irrelevant when the specified snapshot is defined. -/
def pushdownReadConfig (G : PushdownGambler) (w : Word) (r : ℕ) :
    G.toPushdown.Config :=
  (G.toPushdown.control.snapshot G.timing w r).getD G.start

/-- The betting configuration is exactly the configuration at the
least eligible clock on a defined run. -/
theorem pushdownRead_data (G : PushdownGambler) (w : Word)
    (hd : G.toPushdown.control.Defined G.timing w)
    (r : ℕ) (hr : r ≤ w.length) :
    let M := G.toPushdown.control
    M.snapshot G.timing w r = some (pushdownReadConfig G w r) ∧
      M.trace w (snapshotClock G w r) = some (pushdownReadConfig G w r,r) ∧
      (G.timing = .late → M.silent (pushdownReadConfig G w r) = false) ∧
      ∀ t, M.atSnapshot G.timing w r t → snapshotClock G w r ≤ t := by
  let M := G.toPushdown.control
  obtain ⟨⟨c,hc,hs⟩,hmin⟩ := snapshotClock_first G w r hr hd
  have hSnap : M.snapshot G.timing w r = some c :=
    Control.snapshot_eq_first_candidate M G.timing w r
      (snapshotClock G w r) c hc hs hmin
  have hcfg : pushdownReadConfig G w r = c := by
    change (M.snapshot G.timing w r).getD G.start = c
    rw [hSnap]
    rfl
  change M.snapshot G.timing w r = some (pushdownReadConfig G w r) ∧
    M.trace w (snapshotClock G w r) = some (pushdownReadConfig G w r,r) ∧
    (G.timing = .late → M.silent (pushdownReadConfig G w r) = false) ∧
    ∀ t, M.atSnapshot G.timing w r t → snapshotClock G w r ≤ t
  rw [hcfg]
  exact ⟨hSnap,hc,hs,hmin⟩

/-- Snapshot clocks are nondecreasing in the read rank. -/
theorem snapshotClock_mono_of_defined (G : PushdownGambler) (w : Word)
    (hd : G.toPushdown.control.Defined G.timing w)
    {r u : ℕ} (hru : r ≤ u) (hu : u ≤ w.length) :
    snapshotClock G w r ≤ snapshotClock G w u := by
  by_cases h : r = u
  · rw [h]
  · obtain ⟨c,hc⟩ := snapshotClock_trace G w r (hru.trans hu) hd
    obtain ⟨z,hz⟩ := snapshotClock_trace G w u hu hd
    apply le_of_not_gt
    intro ht
    have H := Control.trace_rank_order G.toPushdown.control w ht.le hz hc
    omega

private theorem foldMin_le_seed (xs : List ℕ) (a : ℕ) :
    xs.foldl min a ≤ a := by
  induction xs generalizing a with
  | nil => exact le_rfl
  | cons x xs ih =>
      exact (ih (min a x)).trans (min_le_left a x)

private theorem foldMin_le_member (xs : List ℕ) (a b : ℕ) (hb : b ∈ xs) :
    xs.foldl min a ≤ b := by
  induction xs generalizing a with
  | nil => simp at hb
  | cons x xs ih =>
      rcases List.mem_cons.mp hb with H | H
      · subst x
        exact (foldMin_le_seed xs (min a b)).trans (min_le_right a b)
      · exact ih (min a x) H

/-- The block minimum bounds the height at every time in the closed
block interval, including both betting snapshots. -/
theorem block_minHeight_le_at (G : PushdownGambler) (w : Word)
    (k i t : ℕ) (hs : snapshotClock G w (i*k) ≤ t)
    (he : t ≤ snapshotClock G w ((i+1)*k)) :
    minHeight G w k i ≤ (stackAt G w t).length := by
  unfold minHeight
  apply foldMin_le_member
  apply List.mem_map.mpr
  refine ⟨t,?_,rfl⟩
  unfold blockTimes
  apply List.mem_range'.mpr
  exact ⟨t-snapshotClock G w (i*k),by omega,by omega⟩

/-- Reconstruct a nonempty local configuration from a bottom-first
segment. The empty case supplies only a total default. -/
def segmentStart (G : PushdownGambler) (q : Fin G.states)
    (σ : List (Fin G.symbols)) : G.toPushdown.Config :=
  match σ.reverse with
  | [] => ⟨q,G.start.top,[]⟩
  | b::bs => ⟨q,b,bs⟩

/-- The block's consumed segment is nonempty and reconstructs the
actual starting configuration after attaching exactly the cells
strictly below the block minimum. -/
theorem block_local_start (G : PushdownGambler) (w : Word) (k i : ℕ)
    (hd : G.toPushdown.control.Defined G.timing w)
    (hbound : (i+1)*k ≤ w.length) :
    ∃ base : List (Fin G.symbols),
      base.length = minHeight G w k i-1 ∧
      stackExtend G.toPushdown
        (segmentStart G (pushdownReadConfig G w (i*k)).state
          (consumedSegment G w k i)) base =
        pushdownReadConfig G w (i*k) ∧
      consumedSegment G w k i ≠ [] := by
  let M := G.toPushdown
  let z := pushdownReadConfig G w (i*k)
  let m := minHeight G w k i-1
  have hr : i*k ≤ (i+1)*k :=
    Nat.mul_le_mul_right k (Nat.le_succ i)
  have hs := snapshotClock_mono_of_defined G w hd hr hbound
  have hmin := block_minHeight_le_at G w k i
    (snapshotClock G w (i*k)) le_rfl hs
  have htrace := (pushdownRead_data G w hd (i*k) (hr.trans hbound)).2.1
  change M.control.trace w (snapshotClock G w (i*k)) = some (z,i*k) at htrace
  rw [stackAt,htrace] at hmin
  simp only [List.length_reverse,List.length_cons] at hmin
  have hcut : m ≤ z.tail.length := by
    dsimp only [m]
    omega
  let c : M.Config := ⟨z.state,z.top,z.tail.take (z.tail.length-m)⟩
  let base := z.tail.drop (z.tail.length-m)
  have hbase : base.length = m := by
    dsimp only [base]
    rw [List.length_drop]
    omega
  have hattach : stackExtend M c base = z := by
    exact congrArg (fun l : List (Fin M.symbols) =>
      (⟨z.state,z.top,l⟩ : M.Config))
      (List.take_append_drop (z.tail.length-m) z.tail)
  have hseg : consumedSegment G w k i = (c.top::c.tail).reverse := by
    calc
      _ = (z.top::z.tail).reverse.drop m := by
        unfold consumedSegment stackAt
        rw [htrace]
      _ = _ := by
        rw [← hattach]
        change (((c.top::c.tail) ++ base).reverse).drop m = _
        rw [List.reverse_append]
        exact List.drop_left' (by simpa only [List.length_reverse] using hbase)
  have hcfg : segmentStart G z.state (consumedSegment G w k i) = c := by
    simp only [segmentStart,hseg,List.reverse_reverse]
    rfl
  refine ⟨base,hbase,?_,?_⟩
  · change stackExtend M (segmentStart G z.state (consumedSegment G w k i)) base = z
    rw [hcfg,hattach]
  · rw [hseg]
    intro h
    have H := congrArg List.length h
    simp only [List.length_reverse,List.length_cons,List.length_nil] at H
    omega

/-- The wager determined by the restarted configuration and its
observed word. Undefined histories are completed by a legal wager. -/
def pushdownBlockWager (G : PushdownGambler) (q : Fin G.states)
    (σ : List (Fin G.symbols)) (v : Word) : Wager :=
  match (segmentControl G.toPushdown (segmentStart G q σ)).snapshot
    G.timing v v.length with
  | some c => G.bet c.state c.top
  | none => G.bet G.start.state G.start.top

/-- Every betting snapshot inside an actual aligned block agrees
with its local causal wager. In particular, the early convention
does not force any silent moves past the last required read. -/
theorem pushdownBlockWager_agrees (G : PushdownGambler)
    (x : Tape) (n k i j : ℕ) (hblock : (i+1)*k ≤ n) (hj : j ≤ k)
    (hd : G.toPushdown.control.Defined G.timing (prefixList x n)) :
    let W := prefixList x n
    let z := pushdownReadConfig G W (i*k)
    pushdownBlockWager G z.state (consumedSegment G W k i)
        (prefixList (fun u => x (i*k+u)) j) =
      G.bet (pushdownReadConfig G W (i*k+j)).state
        (pushdownReadConfig G W (i*k+j)).top := by
  let M := G.toPushdown
  let W := prefixList x n
  let a := i*k
  let s := snapshotClock G W a
  let e := snapshotClock G W ((i+1)*k)
  let z := pushdownReadConfig G W a
  let c := segmentStart G z.state (consumedSegment G W k i)
  let V := prefixList (fun u => x (a+u)) k
  have hbound : (i+1)*k ≤ W.length := by
    rw [show W.length = n from prefix_length x n]
    exact hblock
  have hra : a ≤ (i+1)*k := Nat.mul_le_mul_right k (Nat.le_succ i)
  have hse : s ≤ e := snapshotClock_mono_of_defined G W hd hra hbound
  obtain ⟨base,hbase,hattach,_⟩ := block_local_start G W k i hd hbound
  change stackExtend M c base = z at hattach
  have hs : M.control.trace W s = some (stackExtend M c base,a) := by
    rw [hattach]
    exact (pushdownRead_data G W hd a (hra.trans hbound)).2.1
  obtain ⟨f,hf⟩ := snapshotClock_trace G W ((i+1)*k) hbound hd
  have he : M.control.trace W (s+(e-s)) = some (f,a+k) := by
    rw [Nat.add_sub_of_le hse]
    have hf' : M.control.trace W e = some (f,(i+1)*k) := hf
    exact hf'.trans (congrArg (fun r : ℕ => some (f,r)) (Nat.succ_mul i k))
  have hheight (l : ℕ) (hl : l ≤ e-s) (y : M.Config) (u : ℕ)
      (ht : M.control.trace W (s+l) = some (y,u)) :
      base.length ≤ y.tail.length := by
    have H := block_minHeight_le_at G W k i (s+l)
      (show s ≤ s+l by omega) (show s+l ≤ e by omega)
    rw [stackAt,ht] at H
    simp only [List.length_reverse,List.length_cons] at H
    rw [hbase]
    omega
  have han : a+k ≤ n := by simpa only [a,Nat.succ_mul] using hblock
  have hreads (u : ℕ) (hu : u < k) : V[u]? = W[a+u]? := by
    have hidx : a+u < n := by omega
    simp [V,W,prefixList,hu,hidx]
  have hbr : a+j ≤ (i+1)*k := by
    rw [Nat.succ_mul]
    exact Nat.add_le_add_left hj _
  let t := snapshotClock G W (a+j)
  have hst : s ≤ t := snapshotClock_mono_of_defined G W hd
    (Nat.le_add_right a j) (hbr.trans hbound)
  have hte : t ≤ e := snapshotClock_mono_of_defined G W hd hbr hbound
  obtain ⟨ht,hmin⟩ := snapshotClock_first G W (a+j) (hbr.trans hbound) hd
  obtain ⟨y,hglobal,hsmall⟩ := segment_snapshot_locality M G.timing W V
    s a k (e-s) c f base hs he hheight hreads j t hst
    (by omega) ht hmin
  have hy : stackExtend M y base = pushdownReadConfig G W (a+j) :=
    Option.some.inj (hglobal.symm.trans
      (pushdownRead_data G W hd (a+j) (hbr.trans hbound)).1)
  change pushdownBlockWager G z.state (consumedSegment G W k i)
      (prefixList (fun u => x (a+u)) j) =
    G.bet (pushdownReadConfig G W (a+j)).state
      (pushdownReadConfig G W (a+j)).top
  have hlocal :
      (segmentControl G.toPushdown
        (segmentStart G z.state (consumedSegment G W k i))).snapshot G.timing
        (prefixList (fun u => x (a+u)) j)
        (prefixList (fun u => x (a+u)) j).length = some y := by
    change (segmentControl M c).snapshot G.timing
      (prefixList (fun u => x (a+u)) j)
      (prefixList (fun u => x (a+u)) j).length = some y
    rw [prefix_length,Control.snapshot_window_eq (segmentControl M c)
      G.timing (fun u => x (a+u)) j k j le_rfl hj,hsmall]
  unfold pushdownBlockWager
  rw [hlocal]
  have hwager := congrArg (fun d : M.Config => G.bet d.state d.top) hy
  exact hwager

/-- A local probability tree, restricted to nonempty segments and
stable initial configurations in late timing. Its arbitrary legal
completion on undefined histories does not alter actual block wagers. -/
def pushdownBlockKernel (G : PushdownGambler) (q : Fin G.states)
    (σ : List (Fin G.symbols)) {k : ℕ} (b : Fin k → Bit) : ℝ :=
  if σ ≠ [] ∧ (G.timing = .late →
      G.toPushdown.control.silent (segmentStart G q σ) = false) then
    causalWagerMass (pushdownBlockWager G q σ) [] (List.ofFn b)
  else 0

/-- Every entry of the local kernel is nonnegative. -/
theorem pushdownBlockKernel_nonneg (G : PushdownGambler)
    (q : Fin G.states) (σ : List (Fin G.symbols)) {k : ℕ}
    (b : Fin k → Bit) : 0 ≤ pushdownBlockKernel G q σ b := by
  unfold pushdownBlockKernel
  split
  · exact causalWagerMass_nonneg _ _ _
  · exact le_rfl

/-- The kernel is a subprobability on the finite set of block words. -/
theorem pushdownBlockKernel_sum (G : PushdownGambler)
    (q : Fin G.states) (σ : List (Fin G.symbols)) (k : ℕ) :
    (∑ b : Fin k → Bit, pushdownBlockKernel G q σ b) ≤ 1 := by
  by_cases h : σ ≠ [] ∧ (G.timing = .late →
      G.toPushdown.control.silent (segmentStart G q σ) = false)
  · simp only [pushdownBlockKernel,if_pos h]
    exact le_of_eq (causalWagerMass_sum (pushdownBlockWager G q σ) [] k)
  · simp [pushdownBlockKernel,h]

/-- Actual wager weight at a read rank. -/
def pushdownReadWeight (G : PushdownGambler) (w : Word) (r : ℕ) : ℝ :=
  ((G.bet (pushdownReadConfig G w r).state
    (pushdownReadConfig G w r).top).weight (w[r]?.getD 0) : ℝ)

/-- Defined mass is exactly the product of actual wager weights. -/
theorem pushdownMass_product (G : PushdownGambler) (w : Word)
    (hd : G.toPushdown.control.Defined G.timing w) :
    G.wordMass w = ∏ r : Fin w.length, pushdownReadWeight G w r.val := by
  unfold PushdownGambler.wordMass mass
  rw [if_pos hd]
  apply Finset.prod_congr rfl
  intro r _
  rw [(pushdownRead_data G w hd r.val r.isLt.le).1]
  simp only [pushdownReadWeight,Option.map_some,Option.getD_some,
    List.getElem?_eq_getElem r.isLt]
  rw [List.get_eq_getElem]

/-- Wager weights, including the total notation at unused ranks,
belong to the unit interval. -/
theorem pushdownReadWeight_bounds (G : PushdownGambler) (w : Word) (r : ℕ) :
    0 ≤ pushdownReadWeight G w r ∧ pushdownReadWeight G w r ≤ 1 := by
  unfold pushdownReadWeight
  constructor
  · exact_mod_cast (G.bet _ _).nonneg (w[r]?.getD 0)
  · exact_mod_cast wager_weight_le_one (G.bet _ _) (w[r]?.getD 0)

/-- Positivity of the whole word implies positivity of every wager
that actually occurs in the product. -/
theorem pushdownReadWeight_pos (G : PushdownGambler) (w : Word)
    (h : 0 < G.wordMass w) (r : ℕ) (hr : r < w.length) :
    0 < pushdownReadWeight G w r := by
  apply lt_of_le_of_ne (pushdownReadWeight_bounds G w r).1
  intro hz
  have hp := pushdownMass_product G w (defined_of_wordMass_pos G w h)
  have H : (∏ j : Fin w.length, pushdownReadWeight G w j.val) = 0 :=
    Finset.prod_eq_zero (f := fun j : Fin w.length =>
      pushdownReadWeight G w j.val) (Finset.mem_univ ⟨r,hr⟩) hz.symm
  exact h.ne' (hp.trans H)

/-- The pinned read-cost function is the logarithmic cost of the
corresponding wager whenever the read is defined. -/
theorem readCost_eq_weight (G : PushdownGambler) (w : Word)
    (hd : G.toPushdown.control.Defined G.timing w) (r : ℕ)
    (hr : r < w.length) :
    readCost G w r = logBits (1/pushdownReadWeight G w r) := by
  simp only [readCost,(pushdownRead_data G w hd r hr.le).1,
    List.getElem?_eq_getElem hr,pushdownReadWeight,Option.getD_some]

/-- All read costs of a positive-mass word are nonnegative. -/
theorem readCost_nonneg_of_pos (G : PushdownGambler) (w : Word)
    (h : 0 < G.wordMass w) (r : ℕ) (hr : r < w.length) :
    0 ≤ readCost G w r := by
  rw [readCost_eq_weight G w (defined_of_wordMass_pos G w h) r hr]
  unfold logBits
  have hp := pushdownReadWeight_pos G w h r hr
  have hle : (1 : ℝ) ≤ 1/pushdownReadWeight G w r :=
    (le_div_iff₀ hp).mpr (by simpa only [one_mul] using
      (pushdownReadWeight_bounds G w r).2)
  exact div_nonneg (Real.log_nonneg hle) (Real.log_nonneg (by norm_num))

/-- The sum of the actual read costs is the full word cost in bits. -/
theorem readCost_sum_eq_logMass (G : PushdownGambler) (w : Word)
    (h : 0 < G.wordMass w) :
    (∑ r ∈ Finset.range w.length, readCost G w r) =
      logBits (1/G.wordMass w) := by
  let f := pushdownReadWeight G w
  have hd := defined_of_wordMass_pos G w h
  have hp : G.wordMass w = ∏ r ∈ Finset.range w.length, f r := by
    rw [pushdownMass_product G w hd]
    exact Fin.prod_univ_eq_prod_range f w.length
  have hf (r : ℕ) (hr : r ∈ Finset.range w.length) : f r ≠ 0 :=
    (pushdownReadWeight_pos G w h r (Finset.mem_range.mp hr)).ne'
  calc
    _ = ∑ r ∈ Finset.range w.length, logBits (1/f r) :=
      Finset.sum_congr rfl (fun r hr =>
        readCost_eq_weight G w hd r (Finset.mem_range.mp hr))
    _ = (∑ r ∈ Finset.range w.length, -Real.log (f r))/Real.log 2 := by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro r hr
      unfold logBits
      rw [Real.log_div one_ne_zero (hf r hr),Real.log_one,zero_sub]
    _ = logBits (1/G.wordMass w) := by
      rw [Finset.sum_neg_distrib,← Real.log_prod hf,← hp]
      unfold logBits
      rw [Real.log_div one_ne_zero h.ne',Real.log_one,zero_sub]

/-- The actual block has its original product of wager weights
under the guarded local probability kernel. -/
theorem pushdownBlockKernel_agrees (G : PushdownGambler)
    (x : Tape) (n k i : ℕ) (hblock : (i+1)*k ≤ n)
    (hd : G.toPushdown.control.Defined G.timing (prefixList x n)) :
    let W := prefixList x n
    let z := pushdownReadConfig G W (i*k)
    pushdownBlockKernel G z.state (consumedSegment G W k i)
        (fun j : Fin k => x (i*k+j.val)) =
      ∏ j : Fin k, pushdownReadWeight G W (i*k+j.val) := by
  let M := G.toPushdown
  let W := prefixList x n
  let z := pushdownReadConfig G W (i*k)
  let σ := consumedSegment G W k i
  let c := segmentStart G z.state σ
  have hb : (i+1)*k ≤ W.length := by
    rw [show W.length = n from prefix_length x n]
    exact hblock
  have ha : i*k ≤ W.length :=
    (Nat.mul_le_mul_right k (Nat.le_succ i)).trans hb
  obtain ⟨base,_,hattach,hσ⟩ := block_local_start G W k i hd hb
  change stackExtend M c base = z at hattach
  have hgood : σ ≠ [] ∧ (G.timing = .late →
      M.control.silent c = false) := by
    refine ⟨hσ,?_⟩
    intro hτ
    change M.control.silent (stackExtend M c base) = false
    rw [hattach]
    exact (pushdownRead_data G W hd (i*k) ha).2.2.1 hτ
  change pushdownBlockKernel G z.state σ
    (fun j : Fin k => x (i*k+j.val)) = _
  unfold pushdownBlockKernel
  rw [if_pos hgood]
  change causalWagerMass (pushdownBlockWager G z.state σ) []
    (prefixList (fun u => x (i*k+u)) k) = _
  rw [causalWagerMass_prefix]
  apply Finset.prod_congr rfl
  intro j _
  have H := pushdownBlockWager_agrees G x n k i j.val hblock j.isLt.le hd
  change pushdownBlockWager G z.state σ
    (prefixList (fun u => x (i*k+u)) j.val) =
      G.bet (pushdownReadConfig G W (i*k+j.val)).state
        (pushdownReadConfig G W (i*k+j.val)).top at H
  rw [H]
  have hn : i*k+k ≤ n := by simpa only [Nat.succ_mul] using hblock
  have hidx : i*k+j.val < n := by omega
  have hbit : (prefixList x n)[i*k+j.val]? = some (x (i*k+j.val)) := by
    simp [prefixList,hidx]
  unfold pushdownReadWeight
  rw [hbit]
  rfl

/-- The product over all aligned local kernels is the original
word mass, with no change to its normalization. -/
theorem pushdownBlockKernel_product_mass (G : PushdownGambler)
    (x : Tape) (k N : ℕ)
    (hd : G.toPushdown.control.Defined G.timing (prefixList x (N*k))) :
    let W := prefixList x (N*k)
    G.wordMass W = ∏ i ∈ Finset.range N,
      pushdownBlockKernel G (pushdownReadConfig G W (i*k)).state
        (consumedSegment G W k i) (fun j : Fin k => x (i*k+j.val)) := by
  let W := prefixList x (N*k)
  let f := pushdownReadWeight G W
  let K : ℕ → ℝ := fun i =>
    pushdownBlockKernel G (pushdownReadConfig G W (i*k)).state
      (consumedSegment G W k i) (fun j : Fin k => x (i*k+j.val))
  have hrow (i : ℕ) (hi : i < N) :
      K i = ∏ j : Fin k, f (i*k+j.val) :=
    pushdownBlockKernel_agrees G x (N*k) k i
      (Nat.mul_le_mul_right k (Nat.succ_le_of_lt hi)) hd
  change G.wordMass W = ∏ i ∈ Finset.range N, K i
  calc
    _ = ∏ r : Fin W.length, f r.val := pushdownMass_product G W hd
    _ = ∏ r : Fin (N*k), f r.val :=
      congrArg (fun d : ℕ => ∏ r : Fin d, f r.val) (prefix_length x (N*k))
    _ = ∏ p : Fin N × Fin k, f (finProdFinEquiv p).val :=
      (finProdFinEquiv.prod_comp (fun r : Fin (N*k) => f r.val)).symm
    _ = ∏ i : Fin N, K i.val := by
      rw [Fintype.prod_prod_type]
      apply Finset.prod_congr rfl
      intro i _
      rw [hrow i.val i.isLt]
      apply Finset.prod_congr rfl
      intro j _
      apply congrArg f
      change j.val+k*i.val = i.val*k+j.val
      ring
    _ = _ := Fin.prod_univ_eq_prod_range K N

end
end Agafonov.Algthermo.Storage

#print axioms Agafonov.Algthermo.Storage.stackExtend_advance
#print axioms Agafonov.Algthermo.Storage.segment_trace_locality
#print axioms Agafonov.Algthermo.Storage.segment_snapshot_locality
#print axioms Agafonov.Algthermo.Storage.pushdownRead_data
#print axioms Agafonov.Algthermo.Storage.snapshotClock_mono_of_defined
#print axioms Agafonov.Algthermo.Storage.block_minHeight_le_at
#print axioms Agafonov.Algthermo.Storage.block_local_start
#print axioms Agafonov.Algthermo.Storage.pushdownBlockWager_agrees
#print axioms Agafonov.Algthermo.Storage.pushdownBlockKernel_nonneg
#print axioms Agafonov.Algthermo.Storage.pushdownBlockKernel_sum
#print axioms Agafonov.Algthermo.Storage.pushdownMass_product
#print axioms Agafonov.Algthermo.Storage.pushdownReadWeight_bounds
#print axioms Agafonov.Algthermo.Storage.pushdownReadWeight_pos
#print axioms Agafonov.Algthermo.Storage.readCost_eq_weight
#print axioms Agafonov.Algthermo.Storage.readCost_nonneg_of_pos
#print axioms Agafonov.Algthermo.Storage.readCost_sum_eq_logMass
#print axioms Agafonov.Algthermo.Storage.pushdownBlockKernel_agrees
#print axioms Agafonov.Algthermo.Storage.pushdownBlockKernel_product_mass
