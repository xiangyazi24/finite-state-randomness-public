module
public import Agafonov.Holzer.UniformStreamMachine
public import Agafonov.Holzer.Trajectory
@[expose] public section

/-!
# Uniform one-query streams are recognised by synchronized machines

Holzer (2002), Theorem 8. The scheduler trace of the stream family folds the
step events into the interval fold of the stream, so the linked machine accepts
exactly the stream language; it is deterministic and synchronized on every word.
-/

namespace Agafonov.Holzer

noncomputable section

theorem rep_injective {K n : ℕ} :
    Function.Injective (uniformReplicateHeadPos : HeadPos K n → _) := by
  intro p q h
  funext i
  have h2 := congrFun h i
  have h3 := congrArg Fin.val h2
  exact Fin.ext h3

theorem foldInterval_succ_left (S : CWStreamSpec) {n : ℕ} (x : Fin n → Bool) (a len : ℕ)
    (s : Fin S.b) :
    cwStreamFoldInterval S x a (len + 1) s =
      cwStreamFoldInterval S x (a + 1) len (cwStreamApply x (cwStreamInstruction S n a) s) := by
  have h := cwStreamFoldInterval_append S x a 1 len s
  rw [Nat.add_comm 1 len] at h
  rw [h]
  rfl

section Fold

variable (S : CWStreamSpec) (P1 : RProg 2 (streamAddr S)) (P2 : RProg 2 (streamInfo S))
  (d : ℕ)

/-- Along a trace of steps the event fold is the interval fold of the stream
(Holzer, Theorem 8). -/
theorem stream_trace_fold
    (hcap : ∀ n t, t ≤ S.depth n →
      rCap ![n, t] P1.d ≤ headCap n d ∧ rCap ![n, t] P2.d ≤ headCap n d)
    (w : List Bool) {s : Unit} {i : Fin 2}
    {p q : HeadPos ((5 + P1.m + P2.m + 2) * d + 1) w.length}
    (tr : UniformSchedulerTrace (streamFamily P1 P2 d (streamLabelBound S))
      (streamNext (streamLabelBound S)) w.length s i p q) :
    i = 1 → ∀ t, GInv P1.m P2.m d w.length p t → t ≤ S.depth w.length → ∀ d0,
      uniformTraceFold (streamFamily P1 P2 d (streamLabelBound S))
        (streamNext (streamLabelBound S))
        (streamEvent S (fSeek P1.m P2.m d).readHead (streamLabelBound S))
        w.length tr w rfl d0 =
      cwStreamFoldInterval S (HolzerBPInput w) t (S.depth w.length - t) d0 := by
  induction tr with
  | halt s i p r p' execution stops =>
    intro hi t hp ht d0
    subst hi
    have ex2 := execution
    rw [streamFamily_one] at ex2
    obtain ⟨q, hex, -, -⟩ := step_exec P1 P2 d _ w.length t p hp (hcap _ t ht).1
      (hcap _ t ht).2 (streamInfo_lt S _ t)
    obtain ⟨hr, -⟩ := headExec_det_unique hex (fStep_det P1 P2 d _) r _ ex2
    have hr0 : r.val = 0 := by
      by_contra hne
      simp [streamNext, hne] at stops
    have h1 : streamInfo S ![w.length, t] = r.val := congrArg Fin.val hr
    have h0 : streamInfo S ![w.length, t] = 0 := h1.trans hr0
    have hnl := (streamInfo_eq_zero_iff S w.length t).mp h0
    have hlen : S.depth w.length - t = 0 := by omega
    have hev : streamEvent S (fSeek P1.m P2.m d).readHead (streamLabelBound S) 1 r d0
        (uniformObserveAt w rfl p') = d0 := by
      unfold streamEvent
      rw [ite_eq_right (fun h => h.2 hr0)]
    simp only [uniformTraceFold, uniformTraceEvents, List.foldl_cons, List.foldl_nil]
    rw [hev, hlen]
    rfl
  | call s i p r p' s' i' q execution continues tail ih =>
    intro hi t hp ht d0
    subst hi
    have ex2 := execution
    rw [streamFamily_one] at ex2
    obtain ⟨q', hex, hq', hpos⟩ := step_exec P1 P2 d _ w.length t p hp (hcap _ t ht).1
      (hcap _ t ht).2 (streamInfo_lt S _ t)
    obtain ⟨hr, hrep⟩ := headExec_det_unique hex (fStep_det P1 P2 d _) r _ ex2
    have hpq : q' = p' := rep_injective hrep
    rw [hpq] at hq' hpos
    have hne : r.val ≠ 0 := by
      intro h0
      have hh : streamNext (streamLabelBound S) () 1 r = .halt := by simp [streamNext, h0]
      rw [hh] at continues
      cases continues
    have hcall : streamNext (streamLabelBound S) () 1 r = .call () 1 := by
      simp [streamNext, hne]
    rw [hcall] at continues
    injection continues with _ hi'
    have h1 : streamInfo S ![w.length, t] = r.val := congrArg Fin.val hr
    have htd : t < S.depth w.length := by
      by_contra hlt
      exact hne (h1.symm.trans ((streamInfo_eq_zero_iff S w.length t).mpr hlt))
    have hev : streamEvent S (fSeek P1.m P2.m d).readHead (streamLabelBound S) 1 r d0
        (uniformObserveAt w rfl p') =
        cwStreamApply (HolzerBPInput w) (cwStreamInstruction S w.length t) d0 := by
      unfold streamEvent
      rw [ite_eq_left ⟨rfl, hne⟩, ← h1]
      exact streamDecode_sem S w t htd d0 ⟨(p' (fSeek P1.m P2.m d).readHead).val,
        (p' (fSeek P1.m P2.m d).readHead).isLt⟩ hpos
    simp only [uniformTraceFold, uniformTraceEvents, List.foldl_cons]
    have ih' := ih hi'.symm (t + 1) hq' htd
      (streamEvent S (fSeek P1.m P2.m d).readHead (streamLabelBound S) 1 r d0
        (uniformObserveAt w rfl p'))
    simp only [uniformTraceFold] at ih'
    rw [ih', hev, show S.depth w.length - t = (S.depth w.length - (t + 1)) + 1 by omega,
      foldInterval_succ_left]

/-- From the origin, the first fragment initialises and the rest is the step
trace (Holzer, Theorem 8). -/
theorem stream_trace_fold_zero
    (hcap : ∀ n t, t ≤ S.depth n →
      rCap ![n, t] P1.d ≤ headCap n d ∧ rCap ![n, t] P2.d ≤ headCap n d)
    (hd : 1 ≤ d) (w : List Bool)
    {q : HeadPos ((5 + P1.m + P2.m + 2) * d + 1) w.length}
    (tr : UniformSchedulerTrace (streamFamily P1 P2 d (streamLabelBound S))
      (streamNext (streamLabelBound S)) w.length () 0 (headOrigin _ w.length) q) :
    uniformTraceFold (streamFamily P1 P2 d (streamLabelBound S))
        (streamNext (streamLabelBound S))
        (streamEvent S (fSeek P1.m P2.m d).readHead (streamLabelBound S))
        w.length tr w rfl S.start =
      cwStreamFoldInterval S (HolzerBPInput w) 0 (S.depth w.length) S.start := by
  cases tr with
  | halt _ _ _ r p' execution stops =>
    exfalso
    simp [streamNext] at stops
  | call _ _ _ r p' s' i' q execution continues tail =>
    have ex2 := execution
    rw [streamFamily_zero] at ex2
    obtain ⟨q1, hex, hq1⟩ := init_exec P1 P2 d _ w.length hd (headOrigin _ w.length)
    obtain ⟨hr, hrep⟩ := headExec_det_unique hex (fInit_det _ _ _ _) r _ ex2
    have hpq : q1 = p' := rep_injective hrep
    have hcall : streamNext (streamLabelBound S) () 0 r = .call () 1 := by
      simp [streamNext]
    rw [hcall] at continues
    injection continues with _ hi'
    have hq : GInv P1.m P2.m d w.length p' 0 := by
      rw [← hpq]
      exact hq1
    have hev : streamEvent S (fSeek P1.m P2.m d).readHead (streamLabelBound S) 0 r S.start
        (uniformObserveAt w rfl p') = S.start := by
      unfold streamEvent
      rw [ite_eq_right (by simp)]
    simp only [uniformTraceFold, uniformTraceEvents, List.foldl_cons]
    have ih' := stream_trace_fold S P1 P2 d hcap w tail hi'.symm 0 hq (Nat.zero_le _)
      (streamEvent S (fSeek P1.m P2.m d).readHead (streamLabelBound S) 0 r S.start
        (uniformObserveAt w rfl p'))
    simp only [uniformTraceFold] at ih'
    rw [ih', hev, Nat.sub_zero]

/-- The linked machine accepts exactly the stream language (Holzer, Theorem 8). -/
theorem stream_machine_accepts (hd : 1 ≤ d)
    (hcap : ∀ n t, t ≤ S.depth n →
      rCap ![n, t] P1.d ≤ headCap n d ∧ rCap ![n, t] P2.d ≤ headCap n d)
    (w : List Bool) :
    HolzerUniformAccepts (uniformLinkedTable (streamFamily P1 P2 d (streamLabelBound S))
        () 0 (streamNext (streamLabelBound S)) S.start
        (streamEvent S (fSeek P1.m P2.m d).readHead (streamLabelBound S))
        (streamAccept S)).machine w ↔
      cwStreamAccepts S w := by
  obtain ⟨q, ⟨tr⟩⟩ := stream_schedule S P1 P2 d hd hcap w.length
  rw [uniformSchedulerTrace_accepts_fold (streamFamily P1 P2 d (streamLabelBound S)) () 0
    (streamNext (streamLabelBound S)) S.start
    (streamEvent S (fSeek P1.m P2.m d).readHead (streamLabelBound S)) (streamAccept S) w tr,
    stream_trace_fold_zero S P1 P2 d hcap hd w tr]
  simp [streamAccept, cwStreamAccepts]

end Fold

/-- Uniform one-query streams are synchronized deterministic multi-head languages
(Holzer, Theorem 8). -/
theorem uniformCWStream_subset_diUnion_synchronized :
    UniformCWStream ⊆ HolzerDiUnion .synchronized := by
  intro A hA'
  obtain ⟨S, hS, hA⟩ := hA'
  obtain ⟨P1⟩ := streamAddr_regComp S hS
  obtain ⟨P2⟩ := streamInfo_regComp S hS
  obtain ⟨dd, hdd, hcapdd⟩ := stream_capacity S hS.1 (max P1.d P2.d)
  have hcap : ∀ n t, t ≤ S.depth n →
      rCap ![n, t] P1.d ≤ headCap n dd ∧ rCap ![n, t] P2.d ≤ headCap n dd :=
    fun n t ht => ⟨(rCap_mono _ (le_max_left _ _)).trans (hcapdd n t ht),
      (rCap_mono _ (le_max_right _ _)).trans (hcapdd n t ht)⟩
  have hmach := uniformSchedulerTrace_machine_holds
    (streamFamily P1 P2 dd (streamLabelBound S)) () 0 (streamNext (streamLabelBound S))
    S.start (streamEvent S (fSeek P1.m P2.m dd).readHead (streamLabelBound S))
    (streamAccept S) (stream_schedule S P1 P2 dd hdd hcap)
  refine ⟨(5 + P1.m + P2.m + 2) * dd + 1, Nat.succ_pos _, inferInstance, ⟨true⟩,
    Nat.succ_pos _, _, (uniformLinkedTable (streamFamily P1 P2 dd (streamLabelBound S))
      () 0 (streamNext (streamLabelBound S)) S.start
      (streamEvent S (fSeek P1.m P2.m dd).readHead (streamLabelBound S))
      (streamAccept S)).machine, fun _ => hmach.1, fun h => absurd h (by decide),
    hmach.2.1, ?_⟩
  ext w
  exact (stream_machine_accepts S P1 P2 dd hdd hcap w).trans (hA w).symm

end

end Agafonov.Holzer
