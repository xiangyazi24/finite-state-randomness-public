module
public import Agafonov.Holzer.UniformSchedulerTrace
@[expose] public section

/-!
# The data register along a scheduler trace

Holzer (2002), Theorem 8. On every word of the right length, the finite data
register of the linked marker machine at its terminal configuration is the
fold of the fragment event function along the scheduler trace, where each
event reads the actual symbols under the heads at the exit positions.
-/

namespace Agafonov.Holzer

/-- A single step of the labelled table changes the data register by exactly
the update function applied to the actual view (Holzer, Theorem 8). -/
theorem marker_bp_data {E D : Type} {k : ℕ} (P : MarkerPhaseTable E D k)
    (w : List Bool) {c d : BpConfiguration (E × D) k w.length}
    (h : BpStep w P.table c d) :
    d.1.2 = P.update c.1.1 c.1.2 (fun i => HolzerRead w (c.2 i)) := by
  obtain ⟨m, hm, _⟩ := h
  exact ((marker_row_mem P c.1 d.1 (fun i => HolzerRead w (c.2 i)) m).mp hm).2

/-- The same on numbered configurations of the compiled machine (Holzer, Theorem 8). -/
theorem marker_number_data {E D : Type} [Fintype E] [Fintype D] {k : ℕ}
    (P : MarkerPhaseTable E D k) (w : List Bool) (t : ℕ)
    {c d : HolzerConfig k (Fintype.card (E × D)) w.length}
    (h : HolzerStep (HolzerUniformExecution P.machine) w t c d) :
    (markerDecode E D d).1.2 =
      P.update (markerDecode E D c).1.1 (markerDecode E D c).1.2
        (HolzerObserve w c) := by
  have hs := (headUniform_step P.machine w t c d).mp h
  have hb : BpStep w P.table (markerDecode E D c) (markerDecode E D d) := by
    apply (bpStep_instruction w P.table (markerDecode E D c)
      (markerDecode E D d)).mpr
    rw [marker_decode_number (E := E) (D := D) c,
      marker_decode_number (E := E) (D := D) d]
    exact hs
  exact marker_bp_data P w hb

section Trace

variable {k : ℕ} {I ρ S D : Type} [Fintype I] [Fintype ρ] [Fintype S]
  [Fintype D] (F : UniformMaskedFragments k I ρ) (s0 : S) (i0 : I)
  (next : S → I → ρ → UniformScheduleNext S I) (d0 : D)
  (event : I → ρ → D → HolzerView Bool k → D) (accept : D → Bool)

/-- Equal right distances give equal physical positions (Holzer, Theorem 8). -/
theorem uniformPos_of_distance {n : ℕ} (a b : Fin (n + 2))
    (h : markerDistance a = markerDistance b) : a.val = b.val := by
  have h1 := marker_distance_balance a
  have h2 := marker_distance_balance b
  omega

omit [Fintype I] [Fintype ρ] [Fintype S] [Fintype D] in
/-- The stationary scheduler row at an exit is a legal marker step (Holzer, Theorem 8). -/
theorem uniformExit_gate (s : S) (i : I) (r : ρ) {n : ℕ} (p' : HeadPos k n) :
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

/-- Internal fragment steps leave the data register unchanged (Holzer, Theorem 8). -/
theorem uniformFragment_data (s : S) (i : I) (w : List Bool)
    {x y : HolzerConfig k (F.compiled i).states (List.replicate w.length false).length}
    (h : Relation.ReflTransGen
      (HeadLocal (F.compiled i).instr (List.replicate w.length false)) x y)
    (t0 : ℕ)
    (c0 : HolzerConfig k (Fintype.card (UniformLinkedPhase F S × D)) w.length)
    (hc0 : HolzerRun (HolzerUniformExecution
      (uniformLinkedTable F s0 i0 next d0 event accept).machine) w t0 c0)
    (habs : markerAbstract (E := UniformLinkedPhase F S) (D := D) c0 =
      uniformLinkedState F s i x.state x.pos) :
    ∃ t c, HolzerRun (HolzerUniformExecution
        (uniformLinkedTable F s0 i0 next d0 event accept).machine) w (t0 + t) c ∧
      markerAbstract (E := UniformLinkedPhase F S) (D := D) c =
        uniformLinkedState F s i y.state y.pos ∧
      (markerDecode (UniformLinkedPhase F S) D c).1.2 =
        (markerDecode (UniformLinkedPhase F S) D c0).1.2 := by
  induction h with
  | refl => exact ⟨0, c0, hc0, habs, rfl⟩
  | @tail b y _hxb hby ih =>
      obtain ⟨t, c, hc, hab, hdat⟩ := ih
      have hedge := uniformFragment_edge F next s i hby
      have hedge' : MarkerStep w.length
          (uniformLinkedTable F s0 i0 next d0 event accept).rule
          (markerAbstract (E := UniformLinkedPhase F S) (D := D) c)
          (uniformLinkedState F s i y.state y.pos) := by
        rw [uniformLinked_rule_eq_plan, hab]
        exact hedge
      obtain ⟨d', hstep, hz⟩ := marker_number_lift
        (uniformLinkedTable F s0 i0 next d0 event accept) w (t0 + t) c _ hedge'
      refine ⟨t + 1, d', ?_, hz, ?_⟩
      · rw [← Nat.add_assoc]
        exact ⟨c, hc, hstep⟩
      · have hd := marker_number_data
          (uniformLinkedTable F s0 i0 next d0 event accept) w (t0 + t) hstep
        have hph : (markerDecode (UniformLinkedPhase F S) D c).1.1 =
            uniformLinkedRunPhase F s i b.state := by
          simpa [markerAbstract, markerForget, uniformLinkedState] using
            congrArg Prod.fst hab
        have hExit := uniformExitResult?_none_of_local F i b.state y.state
          b.pos y.pos hby
        rw [hd, hph, ← hdat]
        simp only [uniformLinkedTable, uniformLinkedUpdate, uniformLinkedRunPhase,
          hExit]

/-- The exit row applies the event function to the actual view at the exit positions (Holzer, Theorem 8). -/
theorem uniformExit_data (s : S) (i : I) (r : ρ) (w : List Bool)
    (p' : HeadPos k w.length) (t0 : ℕ)
    (c0 : HolzerConfig k (Fintype.card (UniformLinkedPhase F S × D)) w.length)
    (hc0 : HolzerRun (HolzerUniformExecution
      (uniformLinkedTable F s0 i0 next d0 event accept).machine) w t0 c0)
    (habs : markerAbstract (E := UniformLinkedPhase F S) (D := D) c0 =
      uniformLinkedState F s i ((F.compiled i).exit r) p') :
    ∃ c, HolzerRun (HolzerUniformExecution
        (uniformLinkedTable F s0 i0 next d0 event accept).machine) w (t0 + 1) c ∧
      markerAbstract (E := UniformLinkedPhase F S) (D := D) c =
        uniformLinkedNextState F next s i r p' ∧
      (markerDecode (UniformLinkedPhase F S) D c).1.2 =
        event i r (markerDecode (UniformLinkedPhase F S) D c0).1.2
          (uniformObserveAt w rfl p') := by
  have hgate := uniformExit_gate F next s i r p'
  have hgate' : MarkerStep w.length
      (uniformLinkedTable F s0 i0 next d0 event accept).rule
      (markerAbstract (E := UniformLinkedPhase F S) (D := D) c0)
      (uniformLinkedNextState F next s i r p') := by
    rw [uniformLinked_rule_eq_plan, habs]
    exact hgate
  obtain ⟨d', hstep, hz⟩ := marker_number_lift
    (uniformLinkedTable F s0 i0 next d0 event accept) w t0 c0 _ hgate'
  refine ⟨d', ⟨c0, hc0, hstep⟩, hz, ?_⟩
  have hd := marker_number_data
    (uniformLinkedTable F s0 i0 next d0 event accept) w t0 hstep
  have hph : (markerDecode (UniformLinkedPhase F S) D c0).1.1 =
      uniformLinkedRunPhase F s i ((F.compiled i).exit r) := by
    simpa [markerAbstract, markerForget, uniformLinkedState] using
      congrArg Prod.fst habs
  have hpos : ∀ j, (c0.pos j).val = (p' j).val := by
    intro j
    have h2 := congrFun (congrArg Prod.snd habs) j
    apply uniformPos_of_distance
    simpa [markerAbstract, markerForget, uniformLinkedState, markerDecode,
      uniformHeadDistances] using h2
  have hview : HolzerObserve w c0 = uniformObserveAt w rfl p' := by
    funext j
    unfold HolzerObserve uniformObserveAt
    congr 1
    exact Fin.ext (hpos j)
  rw [hd, hph, hview]
  simp only [uniformLinkedTable, uniformLinkedUpdate, uniformLinkedRunPhase,
    uniformExitResult?_at_exit]

/-- The data register along a scheduler trace is the fold of the events (Holzer, Theorem 8). -/
theorem uniformTrace_data (w : List Bool) {s : S} {i : I}
    {p q : HeadPos k w.length}
    (trace : UniformSchedulerTrace F next w.length s i p q) (t0 : ℕ)
    (c0 : HolzerConfig k (Fintype.card (UniformLinkedPhase F S × D)) w.length)
    (hc0 : HolzerRun (HolzerUniformExecution
      (uniformLinkedTable F s0 i0 next d0 event accept).machine) w t0 c0)
    (habs : markerAbstract (E := UniformLinkedPhase F S) (D := D) c0 =
      uniformLinkedState F s i (F.compiled i).entry p) :
    ∃ t c, HolzerRun (HolzerUniformExecution
        (uniformLinkedTable F s0 i0 next d0 event accept).machine) w (t0 + t) c ∧
      markerAbstract (E := UniformLinkedPhase F S) (D := D) c =
        uniformLinkedHaltState F q ∧
      (markerDecode (UniformLinkedPhase F S) D c).1.2 =
        (uniformTraceEvents F next w.length trace).foldl
          (fun d e => event e.fragment e.result d
            (uniformObserveAt w rfl e.position))
          (markerDecode (UniformLinkedPhase F S) D c0).1.2 := by
  induction trace generalizing t0 c0 with
  | halt s i p r p' execution stops =>
      have hpath := ((F.correct i).2.2.2 (List.replicate w.length false)
        (uniformReplicateHeadPos p) (uniformReplicateHeadPos p') r).mpr execution
      have habs' : markerAbstract (E := UniformLinkedPhase F S) (D := D) c0 =
          uniformLinkedState F s i
            (⟨(F.compiled i).entry, uniformReplicateHeadPos p⟩ :
              HolzerConfig k (F.compiled i).states
                (List.replicate w.length false).length).state
            (⟨(F.compiled i).entry, uniformReplicateHeadPos p⟩ :
              HolzerConfig k (F.compiled i).states
                (List.replicate w.length false).length).pos := by
        rw [habs]
        apply Prod.ext
        · rfl
        · exact (uniformHeadDistances_replicate p).symm
      obtain ⟨t1, c1, hc1, hab1, hdat1⟩ := uniformFragment_data F s0 i0 next d0
        event accept s i w hpath t0 c0 hc0 habs'
      have hab1' : markerAbstract (E := UniformLinkedPhase F S) (D := D) c1 =
          uniformLinkedState F s i ((F.compiled i).exit r) p' := by
        rw [hab1]
        apply Prod.ext
        · rfl
        · exact uniformHeadDistances_replicate p'
      obtain ⟨c2, hc2, hab2, hdat2⟩ := uniformExit_data F s0 i0 next d0 event
        accept s i r w p' (t0 + t1) c1 hc1 hab1'
      refine ⟨t1 + 1, c2, ?_, ?_, ?_⟩
      · rw [← Nat.add_assoc]
        exact hc2
      · rw [hab2]
        simp [uniformLinkedNextState, uniformLinkedHaltState,
          uniformLinkedNextPhase, stops]
      · rw [hdat2, hdat1]
        simp [uniformTraceEvents]
  | call s i p r p' s' i' q execution continues tail ih =>
      have hpath := ((F.correct i).2.2.2 (List.replicate w.length false)
        (uniformReplicateHeadPos p) (uniformReplicateHeadPos p') r).mpr execution
      have habs' : markerAbstract (E := UniformLinkedPhase F S) (D := D) c0 =
          uniformLinkedState F s i
            (⟨(F.compiled i).entry, uniformReplicateHeadPos p⟩ :
              HolzerConfig k (F.compiled i).states
                (List.replicate w.length false).length).state
            (⟨(F.compiled i).entry, uniformReplicateHeadPos p⟩ :
              HolzerConfig k (F.compiled i).states
                (List.replicate w.length false).length).pos := by
        rw [habs]
        apply Prod.ext
        · rfl
        · exact (uniformHeadDistances_replicate p).symm
      obtain ⟨t1, c1, hc1, hab1, hdat1⟩ := uniformFragment_data F s0 i0 next d0
        event accept s i w hpath t0 c0 hc0 habs'
      have hab1' : markerAbstract (E := UniformLinkedPhase F S) (D := D) c1 =
          uniformLinkedState F s i ((F.compiled i).exit r) p' := by
        rw [hab1]
        apply Prod.ext
        · rfl
        · exact uniformHeadDistances_replicate p'
      obtain ⟨c2, hc2, hab2, hdat2⟩ := uniformExit_data F s0 i0 next d0 event
        accept s i r w p' (t0 + t1) c1 hc1 hab1'
      have hnext : uniformLinkedNextState F next s i r p' =
          uniformLinkedState F s' i' (F.compiled i').entry p' := by
        simp [uniformLinkedNextState, uniformLinkedState, uniformLinkedNextPhase,
          continues, uniformLinkedRunPhase]
      rw [hnext] at hab2
      obtain ⟨t2, c3, hc3, hab3, hdat3⟩ := ih (t0 + t1 + 1) c2 hc2 hab2
      refine ⟨t1 + 1 + t2, c3, ?_, hab3, ?_⟩
      · rw [← Nat.add_assoc, ← Nat.add_assoc]
        exact hc3
      · rw [hdat3, hdat2, hdat1]
        simp [uniformTraceEvents]

/-- The terminal run on a word carries the fold of the events in its data register (Holzer, Theorem 8). -/
theorem uniformSchedulerTrace_run_data (w : List Bool) {q : HeadPos k w.length}
    (trace : UniformSchedulerTrace F next w.length s0 i0
      (headOrigin k w.length) q) :
    ∃ t c, HolzerRun (HolzerUniformExecution
        (uniformLinkedTable F s0 i0 next d0 event accept).machine) w t c ∧
      markerAbstract (E := UniformLinkedPhase F S) (D := D) c =
        uniformLinkedHaltState F q ∧
      (markerDecode (UniformLinkedPhase F S) D c).1.2 =
        uniformTraceFold F next event w.length trace w rfl d0 := by
  have hstart : markerAbstract (E := UniformLinkedPhase F S) (D := D)
      (HolzerInitial (k := k) (n := w.length)
        (uniformLinkedTable F s0 i0 next d0 event accept).machine.start) =
      uniformLinkedState F s0 i0 (F.compiled i0).entry (headOrigin k w.length) := by
    rw [marker_abstract_initial, uniformLinked_start_eq F s0 i0 next d0 event accept]
  obtain ⟨t, c, hc, hab, hdat⟩ := uniformTrace_data F s0 i0 next d0 event accept w
    trace 0 _ rfl hstart
  refine ⟨0 + t, c, hc, hab, ?_⟩
  rw [hdat]
  have hinit : (markerDecode (UniformLinkedPhase F S) D
      (HolzerInitial (k := k) (n := w.length)
        (HolzerUniformExecution
          (uniformLinkedTable F s0 i0 next d0 event accept).machine).start)).1.2 =
      d0 := by
    simp [markerDecode, HolzerInitial, MarkerPhaseTable.machine,
      HolzerUniformExecution, uniformLinkedTable]
  rw [hinit]
  rfl

/-- Acceptance of the linked machine is acceptance of the folded data value (Holzer, Theorem 8). -/
theorem uniformSchedulerTrace_accepts_fold (w : List Bool)
    {q : HeadPos k w.length}
    (trace : UniformSchedulerTrace F next w.length s0 i0
      (headOrigin k w.length) q) :
    HolzerUniformAccepts
        (uniformLinkedTable F s0 i0 next d0 event accept).machine w ↔
      accept (uniformTraceFold F next event w.length trace w rfl d0) = true := by
  obtain ⟨t, c, hc, hab, hdat⟩ := uniformSchedulerTrace_run_data F s0 i0 next d0
    event accept w trace
  have hphase : (markerDecode (UniformLinkedPhase F S) D c).1.1 =
      uniformLinkedHaltPhase F S := by
    have hp := congrArg Prod.fst hab
    simpa [markerAbstract, markerForget, uniformLinkedHaltState] using hp
  have hterminal : (uniformLinkedTable F s0 i0 next d0 event accept).terminal
      (markerDecode (UniformLinkedPhase F S) D c).1.1 = true := by
    rw [hphase]
    rfl
  have haccept := marker_accept_terminal
    (uniformLinkedTable F s0 i0 next d0 event accept) w t c hc hterminal
  rw [haccept]
  simp [uniformLinkedTable, uniformLinkedAccept, uniformLinkedHaltPhase, hphase,
    hdat]

end Trace

end Agafonov.Holzer
