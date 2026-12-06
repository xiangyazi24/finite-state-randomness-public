module
public import Agafonov.Holzer.UniformMaskedFragment
@[expose] public section

/-!
# Finite scheduler traces over masked fragments

A scheduler trace records calls on the all-false word. The compiled
fragment paths are transported to the linked marker plan with their
exact number of real steps. Scheduler events use the actual observation
at the exit positions (Holzer, Theorem 8).
-/

namespace Agafonov.Holzer

/-- Transport physical head positions to the length index of a replicated false word (Holzer, Theorem 8). -/
def uniformReplicateHeadPos {k n : ℕ} (p : HeadPos k n) :
    HeadPos k (List.replicate n false).length :=
  fun i => ⟨(p i).val, by simp⟩

/-- The right-distance tuple represented by a tuple of physical heads (Holzer, Theorem 8). -/
def uniformHeadDistances {k n : ℕ} (p : HeadPos k n) : Fin k → ℕ :=
  fun i => markerDistance (p i)

/-- The right-distance tuple is unchanged by the replicated-word length transport (Holzer, Theorem 8). -/
theorem uniformHeadDistances_replicate {k n : ℕ} (p : HeadPos k n) :
    uniformHeadDistances (uniformReplicateHeadPos p) = uniformHeadDistances p := by
  funext i
  simp [uniformHeadDistances, uniformReplicateHeadPos, markerDistance]

/-- A linked run phase together with its physical head positions (Holzer, Theorem 8). -/
def uniformLinkedState {k : ℕ} {I ρ S : Type}
    (F : UniformMaskedFragments k I ρ) (s : S) (i : I)
    (q : Fin (F.compiled i).states) {n : ℕ} (p : HeadPos k n) :
    MarkerState (UniformLinkedPhase F S) k :=
  (uniformLinkedRunPhase F s i q, uniformHeadDistances p)

/-- The scheduler's next state at the same physical positions (Holzer, Theorem 8). -/
def uniformLinkedNextState {k : ℕ} {I ρ S : Type}
    (F : UniformMaskedFragments k I ρ)
    (next : S → I → ρ → UniformScheduleNext S I)
    (s : S) (i : I) (r : ρ) {n : ℕ} (p : HeadPos k n) :
    MarkerState (UniformLinkedPhase F S) k :=
  (uniformLinkedNextPhase F next s i r, uniformHeadDistances p)

/-- A terminal linked state at the supplied physical positions (Holzer, Theorem 8). -/
def uniformLinkedHaltState {k : ℕ} {I ρ S : Type}
    (F : UniformMaskedFragments k I ρ) {n : ℕ} (p : HeadPos k n) :
    MarkerState (UniformLinkedPhase F S) k :=
  (uniformLinkedHaltPhase F S, uniformHeadDistances p)

/-- The marker statuses at a tuple of physical head positions (Holzer, Theorem 8). -/
def uniformMarkerViewAt {k n : ℕ} (p : HeadPos k n) : MarkerView k :=
  fun i => markerStatusAt n (markerDistance (p i))

/-- The numerical marker view agrees with the marker view of a real observation (Holzer, Theorem 8). -/
theorem uniformMarkerViewAt_eq {k q : ℕ} (w : List Bool)
    (c : HolzerConfig k q w.length) :
    uniformMarkerViewAt c.pos = markerMask (HolzerObserve w c) := by
  funext i
  exact (marker_read_status w (c.pos i)).symm

/-- The marker view at physical positions gives the transported all-false observation (Holzer, Theorem 8). -/
theorem uniformMarkerViewAt_zero_observe {k q : ℕ} (w : List Bool)
    (c : HolzerConfig k q w.length) :
    uniformMarkerView (uniformMarkerViewAt c.pos) =
      HolzerObserve (List.replicate w.length false) (uniformReplicateConfig c) := by
  calc
    uniformMarkerView (uniformMarkerViewAt c.pos) =
        uniformMarkerView (markerMask (HolzerObserve w c)) := by
          rw [uniformMarkerViewAt_eq w c]
    _ = uniformMaskView (HolzerObserve w c) :=
      uniformMarkerView_markerMask _
    _ = HolzerObserve (List.replicate w.length false) (uniformReplicateConfig c) :=
      uniformMaskView_observe w c

/-- One internal edge of a compiled fragment is exactly one edge of the linked marker plan at the same positions (Holzer, Theorem 8). -/
theorem uniformFragment_edge {k : ℕ} {I ρ S : Type}
    (F : UniformMaskedFragments k I ρ)
    (next : S → I → ρ → UniformScheduleNext S I)
    (s : S) (i : I) {n : ℕ}
    {c d : HolzerConfig k (F.compiled i).states (List.replicate n false).length}
    (h : HeadLocal (F.compiled i).instr (List.replicate n false) c d) :
    MarkerStep n (uniformLinkedPlan F next)
      (uniformLinkedState F s i c.state c.pos)
      (uniformLinkedState F s i d.state d.pos) := by
  have hExit := uniformExitResult?_none_of_local F i c.state d.state c.pos d.pos h
  obtain ⟨a, ha⟩ := h
  have hview : uniformMarkerView (uniformMarkerViewAt c.pos) =
      HolzerObserve (List.replicate n false) c := by
    calc
      uniformMarkerView (uniformMarkerViewAt c.pos) =
          uniformMarkerView (markerMask (HolzerObserve (List.replicate n false) c)) := by
            rw [uniformMarkerViewAt_eq (List.replicate n false) c]
      _ = uniformMaskView (HolzerObserve (List.replicate n false) c) :=
        uniformMarkerView_markerMask _
      _ = HolzerObserve (List.replicate n false) c := by
        funext j
        by_cases h0 : (c.pos j).val = 0
        · simp [uniformMaskView, HolzerObserve, HolzerRead, h0]
        · by_cases h1 : (c.pos j).val = n + 1
          · simp [uniformMaskView, HolzerObserve, HolzerRead, h1]
          · simp [uniformMaskView, HolzerObserve, HolzerRead, h0, h1]
  have hEnabled :
      HolzerEnabled (F.compiled i).instr c.state
        (uniformMarkerView (uniformMarkerViewAt c.pos)) a := by
    rw [hview]
    exact ha.1
  have hSelected := (uniformMaskedAction?_spec
    (F.compiled i).instr (uniformMaskedFragment_deterministic F i)
    c.state (uniformMarkerViewAt c.pos) a).2 hEnabled
  have hrow :
      uniformLinkedPlan F next (uniformLinkedRunPhase F s i c.state)
        (uniformMarkerViewAt c.pos) =
        some (uniformLinkedRunPhase F s i d.state, a.2) := by
    rw [uniformLinkedPlan_internal_spec F next s i c.state
      (uniformMarkerViewAt c.pos) hExit, hSelected]
    simp [ha.2.1]
  have hv : (fun j => markerStatusAt n ((uniformLinkedState F s i c.state c.pos).2 j)) =
      uniformMarkerViewAt c.pos := by
    funext j
    simp [uniformLinkedState, uniformHeadDistances, uniformMarkerViewAt]
  refine ⟨a.2, ?_, ?_⟩
  · show uniformLinkedPlan F next (uniformLinkedRunPhase F s i c.state)
      (fun j => markerStatusAt n ((uniformLinkedState F s i c.state c.pos).2 j)) =
        some (uniformLinkedRunPhase F s i d.state, a.2)
    rw [hv]
    exact hrow
  intro j
  have hc := marker_distance_balance (c.pos j)
  have hd := marker_distance_balance (d.pos j)
  have hp : ((d.pos j).val : ℤ) = ((c.pos j).val : ℤ) + HolzerOffset (a.2 j) := ha.2.2 j
  have hbound := (d.pos j).isLt
  have hlen : (List.replicate n false).length = n := by simp
  constructor
  · change markerDistance (d.pos j) ≤ n + 1
    omega
  · change (markerDistance (d.pos j) : ℤ) + HolzerOffset (a.2 j) =
      (markerDistance (c.pos j) : ℤ)
    omega

/-- A finite compiled path on the all-false word gives a timed path of the linked marker plan, without changing its head positions (Holzer, Theorem 8). -/
theorem uniformHeadPath_timed {k : ℕ} {I ρ S : Type}
    (F : UniformMaskedFragments k I ρ)
    (next : S → I → ρ → UniformScheduleNext S I)
    (s : S) (i : I) {n : ℕ}
    {c d : HolzerConfig k (F.compiled i).states (List.replicate n false).length}
    (h : Relation.ReflTransGen
      (HeadLocal (F.compiled i).instr (List.replicate n false)) c d) :
    ∃ t, MarkerTimed (MarkerStep n (uniformLinkedPlan F next))
      (uniformLinkedState F s i c.state c.pos) t
      (uniformLinkedState F s i d.state d.pos) := by
  induction h with
  | refl => exact ⟨0, rfl⟩
  | tail _ hstep ih =>
      obtain ⟨t, ht⟩ := ih
      exact ⟨t + 1, _, ht, uniformFragment_edge F next s i hstep⟩

/-- A normally returning fragment is followed by exactly one stationary scheduler transition (Holzer, Theorem 8). -/
theorem uniformFragment_timed {k : ℕ} {I ρ S : Type}
    (F : UniformMaskedFragments k I ρ)
    (next : S → I → ρ → UniformScheduleNext S I)
    (s : S) (i : I) {n : ℕ}
    (p p' : HeadPos k n) (r : ρ)
    (hExec : HeadExec (List.replicate n false) (F.program i)
      (uniformReplicateHeadPos p) r (uniformReplicateHeadPos p')) :
    ∃ t, MarkerTimed (MarkerStep n (uniformLinkedPlan F next))
      (uniformLinkedState F s i (F.compiled i).entry p) (t + 1)
      (uniformLinkedNextState F next s i r p') := by
  have hpath :
      Relation.ReflTransGen
        (HeadLocal (F.compiled i).instr (List.replicate n false))
        (⟨(F.compiled i).entry, uniformReplicateHeadPos p⟩ :
          HolzerConfig k (F.compiled i).states (List.replicate n false).length)
        ⟨(F.compiled i).exit r, uniformReplicateHeadPos p'⟩ :=
    ((F.correct i).2.2.2 (List.replicate n false)
      (uniformReplicateHeadPos p) (uniformReplicateHeadPos p') r).mpr hExec
  obtain ⟨t, ht⟩ := uniformHeadPath_timed F next s i hpath
  have hstart :
      uniformLinkedState F s i (F.compiled i).entry (uniformReplicateHeadPos p) =
        uniformLinkedState F s i (F.compiled i).entry p := by
    apply Prod.ext
    · rfl
    · exact uniformHeadDistances_replicate p
  have hend :
      uniformLinkedState F s i ((F.compiled i).exit r) (uniformReplicateHeadPos p') =
        uniformLinkedState F s i ((F.compiled i).exit r) p' := by
    apply Prod.ext
    · rfl
    · exact uniformHeadDistances_replicate p'
  rw [hstart, hend] at ht
  have hgate :
      MarkerStep n (uniformLinkedPlan F next)
        (uniformLinkedState F s i ((F.compiled i).exit r) p')
        (uniformLinkedNextState F next s i r p') := by
    refine ⟨fun _ => .stay, ?_, ?_⟩
    · exact uniformLinkedPlan_at_exit F next s i r (uniformMarkerViewAt p')
    · intro j
      have hp := (p' j).isLt
      constructor
      · change markerDistance (p' j) ≤ n + 1
        unfold markerDistance
        omega
      · change (markerDistance (p' j) : ℤ) + HolzerOffset .stay =
          (markerDistance (p' j) : ℤ)
        simp [HolzerOffset]
  exact ⟨t, marker_timed_append ht (marker_timed_single hgate)⟩

/-- One scheduler call, including its compiled execution and its data-independent continuation decision (Holzer, Theorem 8). -/
inductive UniformSchedulerTrace {k : ℕ} {I ρ S : Type}
    (F : UniformMaskedFragments k I ρ)
    (next : S → I → ρ → UniformScheduleNext S I) (n : ℕ) :
    S → I → HeadPos k n → HeadPos k n → Type where
  | halt (s : S) (i : I) (p : HeadPos k n) (r : ρ) (p' : HeadPos k n)
      (execution : HeadExec (List.replicate n false) (F.program i)
        (uniformReplicateHeadPos p) r (uniformReplicateHeadPos p'))
      (stops : next s i r = .halt) :
      UniformSchedulerTrace F next n s i p p'
  | call (s : S) (i : I) (p : HeadPos k n) (r : ρ) (p' : HeadPos k n)
      (s' : S) (i' : I) (q : HeadPos k n)
      (execution : HeadExec (List.replicate n false) (F.program i)
        (uniformReplicateHeadPos p) r (uniformReplicateHeadPos p'))
      (continues : next s i r = .call s' i')
      (tail : UniformSchedulerTrace F next n s' i' p' q) :
      UniformSchedulerTrace F next n s i p q

/-- A scheduler event records the fragment result and its exit positions (Holzer, Theorem 8). -/
structure UniformSchedulerEvent (I ρ : Type) (k n : ℕ) where
  fragment : I
  result : ρ
  position : HeadPos k n

/-- The actual view at a tuple of positions in a word of the matching length (Holzer, Theorem 8). -/
def uniformObserveAt {k n : ℕ} (w : List Bool) (hw : w.length = n)
    (p : HeadPos k n) : HolzerView Bool k :=
  fun i => HolzerRead w ⟨(p i).val, by have hp := (p i).isLt; omega⟩

/-- The finite event list generated by a scheduler trace (Holzer, Theorem 8). -/
def uniformTraceEvents {k : ℕ} {I ρ S : Type}
    (F : UniformMaskedFragments k I ρ)
    (next : S → I → ρ → UniformScheduleNext S I) (n : ℕ) :
    {s : S} → {i : I} → {p q : HeadPos k n} →
      UniformSchedulerTrace F next n s i p q →
        List (UniformSchedulerEvent I ρ k n)
  | _, _, _, _, .halt _s i _p r p' _execution _stops => [⟨i, r, p'⟩]
  | _, _, _, _, .call _s i _p r p' _s' _i' _q _execution _continues tail =>
      ⟨i, r, p'⟩ :: uniformTraceEvents F next n tail

/-- The scheduler-level data value obtained by folding the event table along scheduled calls, using the actual view at each exit position (Holzer, Theorem 8). -/
def uniformTraceFold {k : ℕ} {I ρ S D : Type}
    (F : UniformMaskedFragments k I ρ)
    (next : S → I → ρ → UniformScheduleNext S I)
    (event : I → ρ → D → HolzerView Bool k → D)
    (n : ℕ) {s : S} {i : I} {p q : HeadPos k n}
    (trace : UniformSchedulerTrace F next n s i p q)
    (w : List Bool) (hw : w.length = n) (d0 : D) : D :=
  (uniformTraceEvents F next n trace).foldl
    (fun d e => event e.fragment e.result d (uniformObserveAt w hw e.position)) d0

/-- The scheduler-level accumulator is the fold of its event function along scheduled calls (Holzer, Theorem 8). -/
theorem uniformSchedulerTrace_fold {k : ℕ} {I ρ S D : Type}
    (F : UniformMaskedFragments k I ρ)
    (next : S → I → ρ → UniformScheduleNext S I)
    (event : I → ρ → D → HolzerView Bool k → D)
    (n : ℕ) {s : S} {i : I} {p q : HeadPos k n}
    (trace : UniformSchedulerTrace F next n s i p q)
    (w : List Bool) (hw : w.length = n) (d0 : D) :
    uniformTraceFold F next event n trace w hw d0 =
      (uniformTraceEvents F next n trace).foldl
        (fun d e => event e.fragment e.result d (uniformObserveAt w hw e.position)) d0 :=
  rfl

/-- A finite scheduler trace gives an exact terminal marker run (Holzer, Theorem 8). -/
theorem uniformSchedulerTrace_timed {k : ℕ} {I ρ S : Type}
    (F : UniformMaskedFragments k I ρ)
    (next : S → I → ρ → UniformScheduleNext S I)
    {n : ℕ} {s : S} {i : I} {p q : HeadPos k n}
    (trace : UniformSchedulerTrace F next n s i p q) :
    ∃ T, MarkerTimed (MarkerStep n (uniformLinkedPlan F next))
      (uniformLinkedState F s i (F.compiled i).entry p) T
      (uniformLinkedHaltState F q) := by
  induction trace with
  | halt s i p r p' execution stops =>
      obtain ⟨t, ht⟩ := uniformFragment_timed F next s i p p' r execution
      have hnext :
          uniformLinkedNextState F next s i r p' =
            uniformLinkedHaltState F p' := by
        simp [uniformLinkedNextState, uniformLinkedHaltState,
          uniformLinkedNextPhase, stops]
      rw [hnext] at ht
      exact ⟨t + 1, ht⟩
  | call s i p r p' s' i' q execution continues tail ih =>
      obtain ⟨t, ht⟩ := uniformFragment_timed F next s i p p' r execution
      have hnext :
          uniformLinkedNextState F next s i r p' =
            uniformLinkedState F s' i' (F.compiled i').entry p' := by
        simp [uniformLinkedNextState, uniformLinkedState,
          uniformLinkedNextPhase, continues]
      rw [hnext] at ht
      obtain ⟨u, hu⟩ := ih
      exact ⟨(t + 1) + u, marker_timed_append ht hu⟩

/-- The linked scheduler starts at the actual first-data positions (Holzer, Theorem 8). -/
theorem uniformLinked_start_eq {k : ℕ} {I ρ S D : Type}
    [Fintype I] [Fintype ρ] [Fintype S]
    (F : UniformMaskedFragments k I ρ) (s0 : S) (i0 : I)
    (next : S → I → ρ → UniformScheduleNext S I) (d0 : D)
    (event : I → ρ → D → HolzerView Bool k → D) (accept : D → Bool)
    (n : ℕ) :
    uniformLinkedState F s0 i0 (F.compiled i0).entry (headOrigin k n) =
      markerStart (uniformLinkedTable F s0 i0 next d0 event accept) n := by
  apply Prod.ext
  · rfl
  · funext i
    simp [uniformLinkedState, uniformHeadDistances, headOrigin,
      HolzerInitial, markerDistance, markerStart]

/-- A finite all-false scheduler trace yields a terminal trace for the numbered uniform machine on every word of that length (Holzer, Theorem 8). -/
theorem uniformSchedulerTrace_terminal {k : ℕ} {I ρ S D : Type}
    [Fintype I] [Fintype ρ] [Fintype S]
    (F : UniformMaskedFragments k I ρ) (s0 : S) (i0 : I)
    (next : S → I → ρ → UniformScheduleNext S I) (d0 : D)
    (event : I → ρ → D → HolzerView Bool k → D) (accept : D → Bool)
    (n : ℕ) {q : HeadPos k n}
    (trace : UniformSchedulerTrace F next n s0 i0 (headOrigin k n) q) :
    ∃ T z, MarkerTimed
      (MarkerStep n (uniformLinkedTable F s0 i0 next d0 event accept).rule)
      (markerStart (uniformLinkedTable F s0 i0 next d0 event accept) n) T z ∧
      (uniformLinkedTable F s0 i0 next d0 event accept).terminal z.1 = true := by
  obtain ⟨T, ht⟩ := uniformSchedulerTrace_timed F next trace
  rw [uniformLinked_start_eq F s0 i0 next d0 event accept n] at ht
  have ht' : MarkerTimed
      (MarkerStep n (uniformLinkedTable F s0 i0 next d0 event accept).rule)
      (markerStart (uniformLinkedTable F s0 i0 next d0 event accept) n) T
      (uniformLinkedHaltState F q) := by
    simpa only [uniformLinked_rule_eq_plan] using ht
  exact ⟨T, _, ht', rfl⟩

/-- If every length has a finite scheduler trace, the linked machine is deterministic and synchronized on all words (Holzer, Theorem 8). -/
theorem uniformSchedulerTrace_machine_holds {k : ℕ} {I ρ S D : Type}
    [Fintype I] [Fintype ρ] [Fintype S] [Fintype D]
    (F : UniformMaskedFragments k I ρ) (s0 : S) (i0 : I)
    (next : S → I → ρ → UniformScheduleNext S I) (d0 : D)
    (event : I → ρ → D → HolzerView Bool k → D) (accept : D → Bool)
    (schedule : ∀ n, ∃ q : HeadPos k n,
      Nonempty (UniformSchedulerTrace F next n s0 i0 (headOrigin k n) q)) :
    HolzerDeterministic
        (uniformLinkedTable F s0 i0 next d0 event accept).machine.instruction ∧
      HolzerU (HolzerUniformExecution
        (uniformLinkedTable F s0 i0 next d0 event accept).machine) ∧
      HolzerF (HolzerUniformExecution
        (uniformLinkedTable F s0 i0 next d0 event accept).machine) := by
  have hT : ∀ n, ∃ T z, MarkerTimed
      (MarkerStep n (uniformLinkedTable F s0 i0 next d0 event accept).rule)
      (markerStart (uniformLinkedTable F s0 i0 next d0 event accept) n) T z ∧
      (uniformLinkedTable F s0 i0 next d0 event accept).terminal z.1 = true := by
    intro n
    obtain ⟨q, ⟨trace⟩⟩ := schedule n
    exact uniformSchedulerTrace_terminal F s0 i0 next d0 event accept n trace
  exact marker_phase_holds _ hT

/-- On every word, acceptance is determined by the actual final data register at the common blocked endpoint (Holzer, Theorem 8). -/
theorem uniformSchedulerTrace_acceptance {k : ℕ} {I ρ S D : Type}
    [Fintype I] [Fintype ρ] [Fintype S] [Fintype D]
    (F : UniformMaskedFragments k I ρ) (s0 : S) (i0 : I)
    (next : S → I → ρ → UniformScheduleNext S I) (d0 : D)
    (event : I → ρ → D → HolzerView Bool k → D) (accept : D → Bool)
    {n : ℕ} {q : HeadPos k n}
    (trace : UniformSchedulerTrace F next n s0 i0 (headOrigin k n) q)
    (w : List Bool) (hw : w.length = n) :
    ∃ T c, HolzerRun (HolzerUniformExecution
        (uniformLinkedTable F s0 i0 next d0 event accept).machine) w T c ∧
      markerAbstract (E := UniformLinkedPhase F S) (D := D) c =
        uniformLinkedHaltState F q ∧
      (HolzerUniformAccepts
        (uniformLinkedTable F s0 i0 next d0 event accept).machine w ↔
        accept ((markerDecode (UniformLinkedPhase F S) D c).1.2) = true) := by
  subst n
  let P := uniformLinkedTable F s0 i0 next d0 event accept
  obtain ⟨T, ht⟩ := uniformSchedulerTrace_timed F next trace
  rw [uniformLinked_start_eq F s0 i0 next d0 event accept w.length] at ht
  have ht' : MarkerTimed (MarkerStep w.length P.rule)
      (markerStart P w.length) T (uniformLinkedHaltState F q) := by
    simpa only [P, uniformLinked_rule_eq_plan] using ht
  obtain ⟨c, hc, he⟩ := marker_run_lift P w T
    (uniformLinkedHaltState F q) ht'
  have hphase : (markerDecode (UniformLinkedPhase F S) D c).1.1 =
      uniformLinkedHaltPhase F S := by
    have hp := congrArg Prod.fst he
    simpa [markerAbstract, markerForget, uniformLinkedHaltState] using hp
  have hterminal : P.terminal (markerDecode (UniformLinkedPhase F S) D c).1.1 = true := by
    rw [hphase]
    rfl
  have haccept := marker_accept_terminal P w T c hc hterminal
  refine ⟨T, c, hc, he, ?_⟩
  simpa [P, uniformLinkedTable, uniformLinkedAccept, uniformLinkedHaltPhase,
    hphase] using haccept


end Agafonov.Holzer
