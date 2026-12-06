module
public import Agafonov.Holzer.MarkerPhaseTables
@[expose] public section

/-!
# Marker-masked finite fragment linking

The construction replaces every ordinary observation by the false letter
while retaining both end markers. Fragment exits are intercepted by a
stationary scheduler row. The finite data register is updated only on
those exit rows (Holzer, Theorem 8).
-/

namespace Agafonov.Holzer

/-- Replace every ordinary symbol in a view by the false letter (Holzer, Theorem 8). -/
def uniformMaskView {k : ℕ} (v : HolzerView Bool k) : HolzerView Bool k :=
  fun i =>
    match v i with
    | .left => .left
    | .letter _ => .letter false
    | .right => .right

/-- Turn a marker view into its canonical false-letter view (Holzer, Theorem 8). -/
def uniformMarkerView {k : ℕ} (v : MarkerView k) : HolzerView Bool k :=
  fun i =>
    match v i with
    | .left => .left
    | .inside => .letter false
    | .right => .right

/-- Transport a configuration to the length index of the replicated false word (Holzer, Theorem 8). -/
def uniformReplicateConfig {k q n : ℕ} (c : HolzerConfig k q n) :
    HolzerConfig k q (List.replicate n false).length :=
  ⟨c.state, fun i => ⟨(c.pos i).val, by simp⟩⟩

/-- Masking an observation is observation on the all-false word, with its required length transport (Holzer, Theorem 8). -/
theorem uniformMaskView_observe {k q : ℕ} (w : List Bool)
    (c : HolzerConfig k q w.length) :
    uniformMaskView (HolzerObserve w c) =
      HolzerObserve (List.replicate w.length false) (uniformReplicateConfig c) := by
  funext i
  by_cases hl : (c.pos i).val = 0
  · simp [uniformMaskView, HolzerObserve, HolzerRead, uniformReplicateConfig, hl]
  · by_cases hr : (c.pos i).val = w.length + 1
    · simp [uniformMaskView, HolzerObserve, HolzerRead, uniformReplicateConfig, hr]
    · simp [uniformMaskView, HolzerObserve, HolzerRead, uniformReplicateConfig, hl, hr]

/-- The canonical marker view forgets only ordinary letter values (Holzer, Theorem 8). -/
theorem uniformMarkerView_markerMask {k : ℕ} (v : HolzerView Bool k) :
    uniformMarkerView (markerMask v) = uniformMaskView v := by
  funext i
  unfold uniformMarkerView uniformMaskView markerMask
  generalize v i = x
  cases x <;> rfl

/-- The marker view of an arbitrary observation agrees with the transported all-false observation (Holzer, Theorem 8). -/
theorem uniformMarkerView_actual_eq_zero {k q : ℕ} (w : List Bool)
    (c : HolzerConfig k q w.length) :
    uniformMarkerView (markerMask (HolzerObserve w c)) =
      HolzerObserve (List.replicate w.length false) (uniformReplicateConfig c) := by
  rw [uniformMarkerView_markerMask]
  exact uniformMaskView_observe w c

/-- Select the unique legal action in a masked row, if one exists (Holzer, Theorem 8). -/
noncomputable def uniformMaskedAction? {k q : ℕ}
    (δ : HolzerInstruction Bool k q) (s : Fin q) (v : MarkerView k) :
    Option (HolzerAction k q) := by
  classical
  exact if h : ∃ a, HolzerEnabled δ s (uniformMarkerView v) a then
    some (Classical.choose h) else none

/-- The selected masked action is exactly the unique effective action (Holzer, Theorem 8). -/
theorem uniformMaskedAction?_spec {k q : ℕ}
    (δ : HolzerInstruction Bool k q) (hdet : HolzerDeterministic δ)
    (s : Fin q) (v : MarkerView k) (a : HolzerAction k q) :
    uniformMaskedAction? δ s v = some a ↔
      HolzerEnabled δ s (uniformMarkerView v) a := by
  classical
  unfold uniformMaskedAction?
  by_cases h : ∃ b, HolzerEnabled δ s (uniformMarkerView v) b
  · rw [dite_eq_left h]
    constructor
    · intro he
      have hc : Classical.choose h = a := Option.some.inj he
      rw [← hc]
      exact Classical.choose_spec h
    · intro ha
      exact congrArg some
        (hdet s (uniformMarkerView v) (Classical.choose h) a
          (Classical.choose_spec h) ha)
  · rw [dite_eq_right h]
    constructor
    · intro he
      cases he
    · intro ha
      exact (h ⟨a, ha⟩).elim

/-- A finite family of compiled fragments with a common head set and a common finite result type (Holzer, Theorem 8). -/
structure UniformMaskedFragments (k : ℕ) (I ρ : Type) where
  program : I → HeadProg k ρ
  compiled : I → HeadCompiled k ρ
  correct : ∀ i, HeadCompiledCorrect (program i) (compiled i)
  deterministic : ∀ i, HeadDet (program i)

/-- Effective determinism follows from structured-program determinism and compilation correctness (Holzer, Theorem 8). -/
theorem uniformMaskedFragment_deterministic {k : ℕ} {I ρ : Type}
    (F : UniformMaskedFragments k I ρ) (i : I) :
    HolzerDeterministic (F.compiled i).instr :=
  (F.correct i).2.2.1 (F.deterministic i)

/-- Every compiled return label has an empty row (Holzer, Theorem 8). -/
theorem uniformMaskedFragment_exit_row {k : ℕ} {I ρ : Type}
    (F : UniformMaskedFragments k I ρ) (i : I) (r : ρ)
    (v : HolzerView Bool k) :
    (F.compiled i).instr ((F.compiled i).exit r) v = ∅ :=
  (F.correct i).2.1 r v

/-- A scheduler either invokes another fragment or finishes (Holzer, Theorem 8). -/
inductive UniformScheduleNext (S I : Type) where
  | call (state : S) (fragment : I)
  | halt

/-- Recognize a compiled return state, if the state is one of its exits (Holzer, Theorem 8). -/
noncomputable def uniformExitResult? {k : ℕ} {ρ : Type}
    (C : HeadCompiled k ρ) (q : Fin C.states) : Option ρ := by
  classical
  exact if h : ∃ r, C.exit r = q then some (Classical.choose h) else none

/-- The exit recognizer returns the label at every compiled exit (Holzer, Theorem 8). -/
theorem uniformExitResult?_at_exit {k : ℕ} {ρ : Type}
    (C : HeadCompiled k ρ) (r : ρ) :
    uniformExitResult? C (C.exit r) = some r := by
  classical
  unfold uniformExitResult?
  have h : ∃ r', C.exit r' = C.exit r := ⟨r, rfl⟩
  rw [dite_eq_left h]
  apply congrArg some
  exact C.exit.injective (Classical.choose_spec h)

/-- A successful exit recognition identifies the compiled label (Holzer, Theorem 8). -/
theorem uniformExitResult?_eq_some {k : ℕ} {ρ : Type}
    (C : HeadCompiled k ρ) (q : Fin C.states) (r : ρ)
    (h : uniformExitResult? C q = some r) :
    C.exit r = q := by
  classical
  unfold uniformExitResult? at h
  by_cases hq : ∃ r', C.exit r' = q
  · rw [dite_eq_left hq] at h
    have he : Classical.choose hq = r := Option.some.inj h
    rw [← he]
    exact Classical.choose_spec hq
  · rw [dite_eq_right hq] at h
    cases h

/-- No local compiled step can start at a return label (Holzer, Theorem 8). -/
theorem uniformExitResult?_none_of_local {k : ℕ} {I ρ : Type}
    (F : UniformMaskedFragments k I ρ) (i : I) {w : List Bool}
    (q q' : Fin (F.compiled i).states) (p p' : HeadPos k w.length)
    (h : HeadLocal (F.compiled i).instr w ⟨q, p⟩ ⟨q', p'⟩) :
    uniformExitResult? (F.compiled i) q = none := by
  classical
  by_contra hnone
  cases he : uniformExitResult? (F.compiled i) q with
  | none =>
      exact hnone he
  | some r =>
      have hq := uniformExitResult?_eq_some (F.compiled i) q r he
      obtain ⟨a, ha⟩ := h
      have hm : a ∈ (F.compiled i).instr ((F.compiled i).exit r)
          (HolzerObserve w ⟨(F.compiled i).exit r, p⟩) := by
        simpa only [← hq] using ha.1.1
      rw [uniformMaskedFragment_exit_row F i r] at hm
      exact Finset.notMem_empty _ hm

/-- The disjoint finite control contains a copy of every fragment state and one common terminal state (Holzer, Theorem 8). -/
abbrev UniformLinkedPhase {k : ℕ} {I ρ : Type}
    (F : UniformMaskedFragments k I ρ) (S : Type) :=
  (Σ _ : S, Σ i : I, Fin (F.compiled i).states) ⊕ Unit

/-- The phase for an invocation of a particular compiled fragment (Holzer, Theorem 8). -/
def uniformLinkedRunPhase {k : ℕ} {I ρ S : Type}
    (F : UniformMaskedFragments k I ρ) (s : S) (i : I)
    (q : Fin (F.compiled i).states) : UniformLinkedPhase F S :=
  Sum.inl ⟨s, ⟨i, q⟩⟩

/-- The single terminal phase (Holzer, Theorem 8). -/
def uniformLinkedHaltPhase {k : ℕ} {I ρ : Type}
    (F : UniformMaskedFragments k I ρ) (S : Type) : UniformLinkedPhase F S :=
  Sum.inr ()

/-- The scheduler's next phase is independent of the data register (Holzer, Theorem 8). -/
def uniformLinkedNextPhase {k : ℕ} {I ρ S : Type}
    (F : UniformMaskedFragments k I ρ)
    (next : S → I → ρ → UniformScheduleNext S I)
    (s : S) (i : I) (r : ρ) : UniformLinkedPhase F S :=
  match next s i r with
  | .call s' i' =>
      uniformLinkedRunPhase F s' i' (F.compiled i').entry
  | .halt => uniformLinkedHaltPhase F S

/-- Run a masked fragment internally and replace each compiled exit row by one stationary scheduler transition (Holzer, Theorem 8). -/
noncomputable def uniformLinkedPlan {k : ℕ} {I ρ S : Type}
    (F : UniformMaskedFragments k I ρ)
    (next : S → I → ρ → UniformScheduleNext S I) :
    MarkerPlan (UniformLinkedPhase F S) k :=
  fun phase v =>
    match phase with
    | .inr () => none
    | .inl ⟨s, ⟨i, q⟩⟩ =>
        match uniformExitResult? (F.compiled i) q with
        | some r =>
            some (uniformLinkedNextPhase F next s i r, fun _ => .stay)
        | none =>
            match uniformMaskedAction? (F.compiled i).instr q v with
            | some a =>
                some (uniformLinkedRunPhase F s i a.1, a.2)
            | none => none

/-- The data register changes only at a compiled fragment exit (Holzer, Theorem 8). -/
noncomputable def uniformLinkedUpdate {k : ℕ} {I ρ S D : Type}
    (F : UniformMaskedFragments k I ρ)
    (event : I → ρ → D → HolzerView Bool k → D) :
    UniformLinkedPhase F S → D → HolzerView Bool k → D
  | .inr (), d, _ => d
  | .inl ⟨_s, ⟨i, q⟩⟩, d, v =>
      match uniformExitResult? (F.compiled i) q with
      | some r => event i r d v
      | none => d

/-- Only the terminal phase blocks (Holzer, Theorem 8). -/
def uniformLinkedTerminal {k : ℕ} {I ρ S : Type}
    (F : UniformMaskedFragments k I ρ) :
    UniformLinkedPhase F S → Bool
  | .inl _ => false
  | .inr _ => true

/-- Acceptance is tested from the final data value, not by the scheduler (Holzer, Theorem 8). -/
def uniformLinkedAccept {k : ℕ} {I ρ S D : Type}
    (F : UniformMaskedFragments k I ρ) (accept : D → Bool) :
    UniformLinkedPhase F S → D → Bool
  | .inl _, _ => false
  | .inr _, d => accept d

/-- The finite data overlay of the linked marker-masked schedule (Holzer, Theorem 8). -/
noncomputable def uniformLinkedTable {k : ℕ} {I ρ S D : Type}
    [Fintype I] [Fintype ρ] [Fintype S]
    (F : UniformMaskedFragments k I ρ) (s0 : S) (i0 : I)
    (next : S → I → ρ → UniformScheduleNext S I) (d0 : D)
    (event : I → ρ → D → HolzerView Bool k → D)
    (accept : D → Bool) : MarkerPhaseTable (UniformLinkedPhase F S) D k where
  start := uniformLinkedRunPhase F s0 i0 (F.compiled i0).entry
  initData := d0
  terminal := uniformLinkedTerminal F
  plan := uniformLinkedPlan F next
  update := uniformLinkedUpdate F event
  accept := uniformLinkedAccept F accept

/-- The terminal gate and the plan agree, since the plan is already empty at its unique terminal phase (Holzer, Theorem 8). -/
theorem uniformLinked_rule_eq_plan {k : ℕ} {I ρ S D : Type}
    [Fintype I] [Fintype ρ] [Fintype S]
    (F : UniformMaskedFragments k I ρ) (s0 : S) (i0 : I)
    (next : S → I → ρ → UniformScheduleNext S I) (d0 : D)
    (event : I → ρ → D → HolzerView Bool k → D) (accept : D → Bool) :
    (uniformLinkedTable F s0 i0 next d0 event accept).rule =
      uniformLinkedPlan F next := by
  funext phase v
  cases phase with
  | inl _a => rfl
  | inr _u => rfl

/-- An internal linked row is exactly the selected legal row of the corresponding all-false fragment table (Holzer, Theorem 8). -/
theorem uniformLinkedPlan_internal_spec {k : ℕ} {I ρ S : Type}
    (F : UniformMaskedFragments k I ρ)
    (next : S → I → ρ → UniformScheduleNext S I)
    (s : S) (i : I) (q : Fin (F.compiled i).states)
    (v : MarkerView k)
    (hExit : uniformExitResult? (F.compiled i) q = none) :
    uniformLinkedPlan F next (uniformLinkedRunPhase F s i q) v =
      (uniformMaskedAction? (F.compiled i).instr q v).map
        (fun a => (uniformLinkedRunPhase F s i a.1, a.2)) := by
  simp only [uniformLinkedPlan, uniformLinkedRunPhase, hExit]
  cases uniformMaskedAction? (F.compiled i).instr q v <;> rfl

/-- At an exit, the linked plan makes one stationary transition to the next fragment or to the terminal phase (Holzer, Theorem 8). -/
theorem uniformLinkedPlan_at_exit {k : ℕ} {I ρ S : Type}
    (F : UniformMaskedFragments k I ρ)
    (next : S → I → ρ → UniformScheduleNext S I)
    (s : S) (i : I) (r : ρ) (v : MarkerView k) :
    uniformLinkedPlan F next
      (uniformLinkedRunPhase F s i ((F.compiled i).exit r)) v =
        some (uniformLinkedNextPhase F next s i r, fun _ => .stay) := by
  simp only [uniformLinkedPlan, uniformLinkedRunPhase, uniformExitResult?_at_exit]

/-- Internal fragment steps leave the data register unchanged (Holzer, Theorem 8). -/
theorem uniformLinkedUpdate_internal {k : ℕ} {I ρ S D : Type}
    (F : UniformMaskedFragments k I ρ)
    (event : I → ρ → D → HolzerView Bool k → D)
    (s : S) (i : I) (q : Fin (F.compiled i).states) (d : D)
    (v : HolzerView Bool k)
    (hExit : uniformExitResult? (F.compiled i) q = none) :
    uniformLinkedUpdate F event (uniformLinkedRunPhase F s i q) d v = d := by
  simp only [uniformLinkedUpdate, uniformLinkedRunPhase, hExit]

/-- An exit event uses the actual, unmasked observation (Holzer, Theorem 8). -/
theorem uniformLinkedUpdate_at_exit {k : ℕ} {I ρ S D : Type}
    (F : UniformMaskedFragments k I ρ)
    (event : I → ρ → D → HolzerView Bool k → D)
    (s : S) (i : I) (r : ρ) (d : D) (v : HolzerView Bool k) :
    uniformLinkedUpdate F event
      (uniformLinkedRunPhase F s i ((F.compiled i).exit r)) d v =
        event i r d v := by
  simp only [uniformLinkedUpdate, uniformLinkedRunPhase, uniformExitResult?_at_exit]

/-- The numbered linked machine is deterministic (Holzer, Theorem 8). -/
theorem uniformLinkedMachine_deterministic {k : ℕ} {I ρ S D : Type}
    [Fintype I] [Fintype ρ] [Fintype S] [Fintype D]
    (F : UniformMaskedFragments k I ρ) (s0 : S) (i0 : I)
    (next : S → I → ρ → UniformScheduleNext S I) (d0 : D)
    (event : I → ρ → D → HolzerView Bool k → D)
    (accept : D → Bool) :
    HolzerDeterministic
      (uniformLinkedTable F s0 i0 next d0 event accept).machine.instruction := by
  exact marker_machine_det
    (uniformLinkedTable F s0 i0 next d0 event accept)


end Agafonov.Holzer
