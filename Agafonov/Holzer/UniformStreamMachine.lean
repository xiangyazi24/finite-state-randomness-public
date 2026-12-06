module
public import Agafonov.Holzer.UniformStreamCodes
public import Agafonov.Holzer.UniformSchedulerData
@[expose] public section

/-!
# The scheduler family of a stream machine

Holzer (2002), Theorem 8. Two compiled fragments, initialisation and step, a
scheduler that runs the initialisation once and then the step until the label
is zero, and the proof that on every length this scheduler finishes after
exactly `depth + 1` steps with the register file in the expected state.
-/

namespace Agafonov.Holzer

noncomputable section

local notation "V" => headRegValue

section Family

variable {g1 g2 : (Fin 2 → ℕ) → ℕ} (P1 : RProg 2 g1) (P2 : RProg 2 g2) (d N : ℕ)

/-- The two fragments: index zero initialises, index one steps. -/
def stepProgram : Fin 2 → HeadProg ((5 + P1.m + P2.m + 2) * d + 1) (Fin (N + 1)) :=
  fun i => if i = 0 then fInit P1.m P2.m d N else fStep P1 P2 d N

theorem stepProgram_det (i : Fin 2) : HeadDet (stepProgram P1 P2 d N i) := by
  unfold stepProgram
  split
  · exact fInit_det _ _ _ _
  · exact fStep_det _ _ _ _

/-- The compiled family of the two fragments. -/
def streamFamily :
    UniformMaskedFragments ((5 + P1.m + P2.m + 2) * d + 1) (Fin 2) (Fin (N + 1)) where
  program := stepProgram P1 P2 d N
  compiled i := (headCompile_holds _ _ (stepProgram P1 P2 d N i)).choose
  correct i := (headCompile_holds _ _ (stepProgram P1 P2 d N i)).choose_spec
  deterministic := stepProgram_det P1 P2 d N

theorem streamFamily_zero :
    (streamFamily P1 P2 d N).program 0 = fInit P1.m P2.m d N :=
  by simp [streamFamily, stepProgram]

theorem streamFamily_one :
    (streamFamily P1 P2 d N).program 1 = fStep P1 P2 d N :=
  by simp [streamFamily, stepProgram]

end Family

/-- The scheduler: step until the label is zero. -/
def streamNext (N : ℕ) : Unit → Fin 2 → Fin (N + 1) → UniformScheduleNext Unit (Fin 2) :=
  fun _ i r => if i = 1 ∧ r.val = 0 then .halt else .call () 1

/-- The data update: a step with a nonzero label applies the selected map. -/
def streamEvent (S : CWStreamSpec) {K : ℕ} (rh : Fin K) (N : ℕ) :
    Fin 2 → Fin (N + 1) → Fin S.b → HolzerView Bool K → Fin S.b :=
  fun i r d v =>
    if i = 1 ∧ r.val ≠ 0 then streamDecode S r.val (decide (v rh = .letter true)) d else d

/-- Acceptance of the final data value. -/
def streamAccept (S : CWStreamSpec) (d : Fin S.b) : Bool := decide (d ∈ S.accepting)

section Transport

/-- Forget the replicated-word index. -/
def unrepPos {K n : ℕ} (p : HeadPos K (List.replicate n false).length) : HeadPos K n :=
  fun i => ⟨(p i).val, by simpa using (p i).isLt⟩

theorem rep_unrepPos {K n : ℕ} (p : HeadPos K (List.replicate n false).length) :
    uniformReplicateHeadPos (unrepPos p) = p := by
  funext i
  exact Fin.ext rfl

theorem regValue_rep {K d n : ℕ} (R : HeadReg K d) (p : HeadPos K n) :
    V R (uniformReplicateHeadPos p) = V R p := by
  simp [headRegValue, uniformReplicateHeadPos]

/-- The register invariant on positions at length `n`. -/
def GInv (a b d n : ℕ) (p : HeadPos ((5 + a + b + 2) * d + 1) n) (t : ℕ) : Prop :=
  V ((fLay a b d).reg (rI (sN a b))) p = n ∧
    V ((fLay a b d).reg (rI (sCnt a b))) p = t ∧
    V ((fLay a b d).reg (rZ (5 + a + b))) p = 0

theorem ginv_iff (a b d n : ℕ) (p : HeadPos ((5 + a + b + 2) * d + 1) n) (t : ℕ) :
    GInv a b d n p t ↔ FInv a b d (List.replicate n false) (uniformReplicateHeadPos p) t := by
  simp [GInv, FInv, regValue_rep]

end Transport

section Exec

variable {g1 g2 : (Fin 2 → ℕ) → ℕ} (P1 : RProg 2 g1) (P2 : RProg 2 g2) (d N : ℕ)

theorem step_exec_aux (w : List Bool) (n : ℕ) (hw : w.length = n)
    (p : HeadPos ((5 + P1.m + P2.m + 2) * d + 1) w.length) (t : ℕ)
    (hp : FInv P1.m P2.m d w p t)
    (hC1 : rCap ![n, t] P1.d ≤ headCap n d) (hC2 : rCap ![n, t] P2.d ≤ headCap n d)
    (hI : g2 ![n, t] < N + 1) :
    ∃ q, HeadExec w (fStep P1 P2 d N) p ⟨g2 ![n, t], hI⟩ q ∧
      FInv P1.m P2.m d w q (t + 1) ∧
      (q (fSeek P1.m P2.m d).readHead).val = min (g1 ![n, t]) (n + 1) := by
  subst hw
  exact fStep_exists P1 P2 d N w p t hp hC1 hC2 hI

/-- One step fragment on the replicated word (Holzer, Theorem 8). -/
theorem step_exec (n t : ℕ) (p : HeadPos ((5 + P1.m + P2.m + 2) * d + 1) n)
    (hp : GInv P1.m P2.m d n p t)
    (hC1 : rCap ![n, t] P1.d ≤ headCap n d) (hC2 : rCap ![n, t] P2.d ≤ headCap n d)
    (hI : g2 ![n, t] < N + 1) :
    ∃ q : HeadPos ((5 + P1.m + P2.m + 2) * d + 1) n,
      HeadExec (List.replicate n false) (fStep P1 P2 d N) (uniformReplicateHeadPos p)
        ⟨g2 ![n, t], hI⟩ (uniformReplicateHeadPos q) ∧
      GInv P1.m P2.m d n q (t + 1) ∧
      (q (fSeek P1.m P2.m d).readHead).val = min (g1 ![n, t]) (n + 1) := by
  obtain ⟨q, hex, hq, hpos⟩ := step_exec_aux P1 P2 d N (List.replicate n false) n
    (List.length_replicate ..) (uniformReplicateHeadPos p) t ((ginv_iff _ _ _ _ _ _).mp hp)
    hC1 hC2 hI
  refine ⟨unrepPos q, ?_, ?_, hpos⟩
  · rw [rep_unrepPos]
    exact hex
  · apply (ginv_iff _ _ _ _ _ _).mpr
    rw [rep_unrepPos]
    exact hq

/-- The initialisation fragment from any positions (Holzer, Theorem 8). -/
theorem init_exec (n : ℕ) (hd : 1 ≤ d) (p : HeadPos ((5 + P1.m + P2.m + 2) * d + 1) n) :
    ∃ q : HeadPos ((5 + P1.m + P2.m + 2) * d + 1) n,
      HeadExec (List.replicate n false) (fInit P1.m P2.m d N) (uniformReplicateHeadPos p)
        0 (uniformReplicateHeadPos q) ∧ GInv P1.m P2.m d n q 0 := by
  have hcap : (List.replicate n false).length < headCap (List.replicate n false).length d := by
    simp only [List.length_replicate, headCap]
    calc n < n + 2 := by omega
      _ = (n + 2) ^ 1 := (pow_one _).symm
      _ ≤ (n + 2) ^ d := Nat.pow_le_pow_right (by omega) hd
  obtain ⟨q, hex, hq⟩ := fInit_exists P1.m P2.m d N (List.replicate n false)
    (uniformReplicateHeadPos p) hcap
  refine ⟨unrepPos q, ?_, ?_⟩
  · rw [rep_unrepPos]
    exact hex
  · apply (ginv_iff _ _ _ _ _ _).mpr
    rw [rep_unrepPos]
    exact hq

end Exec

section Schedule

variable (S : CWStreamSpec) (P1 : RProg 2 (streamAddr S)) (P2 : RProg 2 (streamInfo S))
  (d : ℕ)

theorem streamInfo_lt (n t : ℕ) : streamInfo S ![n, t] < streamLabelBound S + 1 :=
  Nat.lt_succ_of_le (streamInfo_le S n t)

/-- From any state of the counter, the scheduler runs to its end (Holzer, Theorem 8). -/
theorem stream_schedule_from
    (hcap : ∀ n t, t ≤ S.depth n →
      rCap ![n, t] P1.d ≤ headCap n d ∧ rCap ![n, t] P2.d ≤ headCap n d) (n : ℕ) :
    ∀ j t (p : HeadPos ((5 + P1.m + P2.m + 2) * d + 1) n),
      GInv P1.m P2.m d n p t → t + j = S.depth n →
      ∃ q, Nonempty (UniformSchedulerTrace (streamFamily P1 P2 d (streamLabelBound S))
        (streamNext (streamLabelBound S)) n () 1 p q) := by
  intro j
  induction j with
  | zero =>
    intro t p hp ht
    obtain ⟨q, hex, -, -⟩ := step_exec P1 P2 d _ n t p hp (hcap n t (by omega)).1
      (hcap n t (by omega)).2 (streamInfo_lt S n t)
    refine ⟨q, ⟨.halt () 1 p ⟨streamInfo S ![n, t], streamInfo_lt S n t⟩ q ?_ ?_⟩⟩
    · rw [streamFamily_one]
      exact hex
    · have h0 : streamInfo S ![n, t] = 0 := (streamInfo_eq_zero_iff S n t).mpr (by omega)
      simp [streamNext, h0]
  | succ j ih =>
    intro t p hp ht
    obtain ⟨q, hex, hq, -⟩ := step_exec P1 P2 d _ n t p hp (hcap n t (by omega)).1
      (hcap n t (by omega)).2 (streamInfo_lt S n t)
    obtain ⟨q', ⟨tr⟩⟩ := ih (t + 1) q hq (by omega)
    refine ⟨q', ⟨.call () 1 p ⟨streamInfo S ![n, t], streamInfo_lt S n t⟩ q () 1 q' ?_ ?_ tr⟩⟩
    · rw [streamFamily_one]
      exact hex
    · have hne : streamInfo S ![n, t] ≠ 0 := fun h =>
        (streamInfo_eq_zero_iff S n t).mp h (by omega)
      simp [streamNext, hne]

/-- Every length has a finite scheduler trace (Holzer, Theorem 8). -/
theorem stream_schedule (hd : 1 ≤ d)
    (hcap : ∀ n t, t ≤ S.depth n →
      rCap ![n, t] P1.d ≤ headCap n d ∧ rCap ![n, t] P2.d ≤ headCap n d) (n : ℕ) :
    ∃ q : HeadPos ((5 + P1.m + P2.m + 2) * d + 1) n,
      Nonempty (UniformSchedulerTrace (streamFamily P1 P2 d (streamLabelBound S))
        (streamNext (streamLabelBound S)) n () 0 (headOrigin _ n) q) := by
  obtain ⟨q1, hex, hq1⟩ := init_exec P1 P2 d (streamLabelBound S) n hd (headOrigin _ n)
  obtain ⟨q, ⟨tr⟩⟩ := stream_schedule_from S P1 P2 d hcap n (S.depth n) 0 q1 hq1 (by omega)
  refine ⟨q, ⟨.call () 0 _ 0 q1 () 1 q ?_ ?_ tr⟩⟩
  · rw [streamFamily_zero]
    exact hex
  · simp [streamNext]

end Schedule

end

end Agafonov.Holzer
