module
public import Agafonov.Holzer.UniformMachineStep
public import Agafonov.Holzer.Trajectory
@[expose] public section

/-!
# The reference run of a machine with position-independent trajectories

Holzer (2002), Theorem 8. The numerical run of a deterministic machine on a
word records only the state and the head positions. Along every padded
reachable configuration the actual run agrees with it, and under the
position-independence condition F the positions do not depend on the word.
-/

namespace Agafonov.Holzer

noncomputable section

variable {k q : ℕ}

/-- The view of a position tuple on a word of length `n`. -/
def refView (n : ℕ) (w : List Bool) (p : Fin k → ℕ) : HolzerView Bool k :=
  fun i => if p i = 0 then .left else if p i = n + 1 then .right
    else .letter (w.getD (p i - 1) false)

/-- One numerical step: freeze when no action is enabled. -/
def refStep (M : HolzerMachine Bool k q) (n : ℕ) (w : List Bool)
    (c : Fin q × (Fin k → ℕ)) : Fin q × (Fin k → ℕ) :=
  match act0 M c.1 (refView n w c.2) with
  | none => c
  | some a => (a.1, fun i => c.2 i + dirCode (a.2 i) - 1)

/-- The initial numerical configuration. -/
def refInit (M : HolzerMachine Bool k q) : Fin q × (Fin k → ℕ) := (M.start, fun _ => 1)

/-- The padded numerical run. -/
def refRun (M : HolzerMachine Bool k q) (n : ℕ) (w : List Bool) (t : ℕ) :
    Fin q × (Fin k → ℕ) :=
  (refStep M n w)^[t] (refInit M)

/-- No action is enabled at the numerical configuration reached at time `t`. -/
def RefBlocked (M : HolzerMachine Bool k q) (n : ℕ) (w : List Bool) (t : ℕ) : Prop :=
  act0 M (refRun M n w t).1 (refView n w (refRun M n w t).2) = none

theorem act0_enabled (M : HolzerMachine Bool k q) {s : Fin q} {v : HolzerView Bool k}
    {a : HolzerAction k q} (h : act0 M s v = some a) :
    HolzerEnabled M.instruction s v a := by
  unfold act0 at h
  split_ifs at h with hex
  · rw [Option.some.injEq] at h
    rw [← h]
    exact hex.choose_spec

theorem act0_eq_some (M : HolzerMachine Bool k q) (hdet : HolzerDeterministic M.instruction)
    {s : Fin q} {v : HolzerView Bool k} {a : HolzerAction k q}
    (h : HolzerEnabled M.instruction s v a) : act0 M s v = some a := by
  unfold act0
  have hex : ∃ a, HolzerEnabled M.instruction s v a := ⟨a, h⟩
  rw [dite_eq_left hex, hdet s v _ a hex.choose_spec h]

theorem refRun_zero (M : HolzerMachine Bool k q) (n : ℕ) (w : List Bool) :
    refRun M n w 0 = refInit M := rfl

theorem refRun_succ (M : HolzerMachine Bool k q) (n : ℕ) (w : List Bool) (t : ℕ) :
    refRun M n w (t + 1) = refStep M n w (refRun M n w t) :=
  Function.iterate_succ_apply' _ _ _

theorem refRun_blocked_step (M : HolzerMachine Bool k q) {n : ℕ} {w : List Bool} {t : ℕ}
    (h : RefBlocked M n w t) : refRun M n w (t + 1) = refRun M n w t := by
  rw [refRun_succ]
  unfold RefBlocked at h
  simp only [refStep, h]

theorem refRun_frozen (M : HolzerMachine Bool k q) {n : ℕ} {w : List Bool} {t : ℕ}
    (h : RefBlocked M n w t) (m : ℕ) :
    refRun M n w (t + m) = refRun M n w t ∧ RefBlocked M n w (t + m) := by
  induction m with
  | zero => exact ⟨rfl, h⟩
  | succ m ih =>
      have h1 : refRun M n w (t + (m + 1)) = refRun M n w t := by
        rw [← Nat.add_assoc, refRun_blocked_step M ih.2]
        exact ih.1
      refine ⟨h1, ?_⟩
      unfold RefBlocked at h ⊢
      rw [h1]
      exact h

theorem refRun_eq_of_blocked (M : HolzerMachine Bool k q) {n : ℕ} {w : List Bool} {s s' : ℕ}
    (hs : RefBlocked M n w s) (hs' : RefBlocked M n w s') :
    refRun M n w s = refRun M n w s' := by
  rcases le_total s s' with h | h
  · have := (refRun_frozen M hs (s' - s)).1
    rw [Nat.add_sub_cancel' h] at this
    exact this.symm
  · have := (refRun_frozen M hs' (s - s')).1
    rw [Nat.add_sub_cancel' h] at this
    exact this

theorem observe_eq_refView {w : List Bool} (c : HolzerConfig k q w.length) :
    HolzerObserve w c = refView w.length w (HolzerPositions c) := by
  funext i
  have hp := (c.pos i).isLt
  simp only [HolzerObserve, HolzerRead, refView]
  by_cases h0 : (c.pos i).val = 0
  · have h0' : HolzerPositions c i = 0 := h0
    rw [dite_eq_left h0, ite_eq_left h0']
  · have h0' : HolzerPositions c i ≠ 0 := h0
    by_cases h1 : (c.pos i).val = w.length + 1
    · have h1' : HolzerPositions c i = w.length + 1 := h1
      rw [dite_eq_right h0, dite_eq_left h1, ite_eq_right h0', ite_eq_left h1']
    · have h1' : HolzerPositions c i ≠ w.length + 1 := h1
      have hlt : (c.pos i).val - 1 < w.length := by omega
      rw [dite_eq_right h0, dite_eq_right h1, ite_eq_right h0', ite_eq_right h1']
      simp only [HolzerPositions, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt,
        Option.getD_some]

theorem legal_refView {n : ℕ} {w : List Bool} {p : Fin k → ℕ} {m : Fin k → HolzerDir}
    (h : HolzerLegal (refView n w p) m) (i : Fin k) :
    (p i = 0 → m i ≠ .left) ∧ (p i = n + 1 → m i ≠ .right) := by
  have hi := h i
  constructor
  · intro h0
    exact hi.1 (by simp [refView, h0])
  · intro h1
    exact hi.2 (by simp [refView, h1])

theorem exists_localStep (M : HolzerMachine Bool k q) (w : List Bool)
    (c : HolzerConfig k q w.length) {a : HolzerAction k q}
    (h : HolzerEnabled M.instruction c.state (HolzerObserve w c) a) :
    ∃ d : HolzerConfig k q w.length, HolzerLocalStep M.instruction w c a d ∧
      d.state = a.1 ∧
      HolzerPositions d = fun i => HolzerPositions c i + dirCode (a.2 i) - 1 := by
  have hl : HolzerLegal (refView w.length w (HolzerPositions c)) a.2 := by
    rw [← observe_eq_refView c]
    exact h.2
  have hb : ∀ i, HolzerPositions c i + dirCode (a.2 i) - 1 < w.length + 2 := by
    intro i
    have hi := legal_refView hl i
    have hp := (c.pos i).isLt
    have hpi : HolzerPositions c i = (c.pos i).val := rfl
    cases hd : a.2 i with
    | left => simp only [dirCode]; omega
    | stay => simp only [dirCode]; omega
    | right =>
        have hne : HolzerPositions c i ≠ w.length + 1 := fun e => hi.2 e hd
        simp only [dirCode]
        omega
  refine ⟨⟨a.1, fun i => ⟨HolzerPositions c i + dirCode (a.2 i) - 1, hb i⟩⟩, ⟨h, rfl, ?_⟩,
    rfl, rfl⟩
  intro i
  have hi := legal_refView hl i
  have hpi : HolzerPositions c i = (c.pos i).val := rfl
  show ((HolzerPositions c i + dirCode (a.2 i) - 1 : ℕ) : ℤ) =
    ((c.pos i).val : ℤ) + HolzerOffset (a.2 i)
  cases hd : a.2 i with
  | left =>
      have hne : HolzerPositions c i ≠ 0 := fun e => hi.1 e hd
      simp only [dirCode, HolzerOffset]
      omega
  | stay => simp only [dirCode, HolzerOffset]; omega
  | right => simp only [dirCode, HolzerOffset]; omega

/-- Without earlier blocking, the actual run has the numerical state and positions. -/
theorem run_of_ref (M : HolzerMachine Bool k q) (w : List Bool) :
    ∀ t, (∀ s < t, ¬ RefBlocked M w.length w s) →
      ∃ c : HolzerConfig k q w.length, HolzerRun (HolzerUniformExecution M) w t c ∧
        c.state = (refRun M w.length w t).1 ∧
        HolzerPositions c = (refRun M w.length w t).2 := by
  intro t
  induction t with
  | zero => intro _; exact ⟨HolzerInitial M.start, rfl, rfl, rfl⟩
  | succ t ih =>
      intro hnb
      obtain ⟨c, hrun, hst, hpos⟩ := ih (fun s hs => hnb s (by omega))
      have hb := hnb t (by omega)
      unfold RefBlocked at hb
      obtain ⟨a, ha⟩ : ∃ a, act0 M (refRun M w.length w t).1
          (refView w.length w (refRun M w.length w t).2) = some a := by
        cases h : act0 M (refRun M w.length w t).1
            (refView w.length w (refRun M w.length w t).2) with
        | none => exact absurd h hb
        | some a => exact ⟨a, rfl⟩
      have hen : HolzerEnabled M.instruction c.state (HolzerObserve w c) a := by
        rw [observe_eq_refView, hst, hpos]
        exact act0_enabled M ha
      obtain ⟨d, hls, hds, hdp⟩ := exists_localStep M w c hen
      refine ⟨d, ⟨c, hrun, a, M.instruction, rfl, hls⟩, ?_, ?_⟩
      · rw [hds, refRun_succ]
        simp only [refStep, ha]
      · rw [hdp, refRun_succ, hpos]
        simp only [refStep, ha]

/-- Every actual run is the numerical run and is not blocked earlier. -/
theorem ref_of_run (M : HolzerMachine Bool k q) (hdet : HolzerDeterministic M.instruction)
    (w : List Bool) : ∀ t (c : HolzerConfig k q w.length),
      HolzerRun (HolzerUniformExecution M) w t c →
        c.state = (refRun M w.length w t).1 ∧
        HolzerPositions c = (refRun M w.length w t).2 ∧
        ∀ s < t, ¬ RefBlocked M w.length w s := by
  intro t
  induction t with
  | zero =>
      intro c hc
      subst hc
      exact ⟨rfl, rfl, fun s hs => absurd hs (Nat.not_lt_zero _)⟩
  | succ t ih =>
      rintro c ⟨d, hd, a, δ, hδ, hls⟩
      have hδ' : M.instruction = δ := Option.some.inj hδ
      subst hδ'
      obtain ⟨hst, hpos, hnb⟩ := ih d hd
      have ha : act0 M (refRun M w.length w t).1
          (refView w.length w (refRun M w.length w t).2) = some a := by
        rw [← hst, ← hpos, ← observe_eq_refView]
        exact act0_eq_some M hdet hls.1
      refine ⟨?_, ?_, ?_⟩
      · rw [hls.2.1, refRun_succ]
        simp only [refStep, ha]
      · funext i
        rw [refRun_succ]
        simp only [refStep, ha]
        show (c.pos i).val = _
        rw [dir_pos_formula _ _ _ (hls.2.2 i)]
        have h4 : (d.pos i).val = (refRun M w.length w t).2 i := congrFun hpos i
        rw [h4]
      · intro s hs
        by_cases hst' : s < t
        · exact hnb s hst'
        · have : s = t := by omega
          subst this
          unfold RefBlocked
          rw [ha]
          simp

theorem blocked_iff_ref (M : HolzerMachine Bool k q) (hdet : HolzerDeterministic M.instruction)
    (w : List Bool) {t : ℕ} {c : HolzerConfig k q w.length}
    (hc : HolzerRun (HolzerUniformExecution M) w t c) :
    HolzerBlocked (HolzerUniformExecution M) w t c ↔ RefBlocked M w.length w t := by
  obtain ⟨hst, hpos, -⟩ := ref_of_run M hdet w t c hc
  have hobs : act0 M c.state (HolzerObserve w c) =
      act0 M (refRun M w.length w t).1 (refView w.length w (refRun M w.length w t).2) := by
    rw [observe_eq_refView, hst, hpos]
  constructor
  · intro hb
    unfold RefBlocked
    rw [← hobs]
    cases h : act0 M c.state (HolzerObserve w c) with
    | none => rfl
    | some a =>
        obtain ⟨d, hls, -, -⟩ := exists_localStep M w c (act0_enabled M h)
        exact absurd ⟨a, M.instruction, rfl, hls⟩ (hb d)
  · intro hb d hd
    obtain ⟨a, δ, hδ, hls⟩ := hd
    have hδ' : M.instruction = δ := Option.some.inj hδ
    subst hδ'
    unfold RefBlocked at hb
    rw [← hobs, act0_eq_some M hdet hls.1] at hb
    cases hb

/-- Every padded reachable configuration at time `t` is realised. -/
theorem padded_of_ref (M : HolzerMachine Bool k q) (hdet : HolzerDeterministic M.instruction)
    (w : List Bool) (t : ℕ) :
    ∃ c : HolzerConfig k q w.length,
      HolzerPaddedReach (HolzerUniformExecution M) w t c ∧
        c.state = (refRun M w.length w t).1 ∧
        HolzerPositions c = (refRun M w.length w t).2 := by
  classical
  by_cases h : ∀ s < t, ¬ RefBlocked M w.length w s
  · obtain ⟨c, hc, h1, h2⟩ := run_of_ref M w t h
    exact ⟨c, Or.inl hc, h1, h2⟩
  · have h : ∃ s, s < t ∧ RefBlocked M w.length w s := by
      by_contra hc
      exact h (fun s hs hb => hc ⟨s, hs, hb⟩)
    have hs0 := Nat.find_spec h
    have hmin : ∀ s < Nat.find h, ¬ (s < t ∧ RefBlocked M w.length w s) :=
      fun s hs => Nat.find_min h hs
    obtain ⟨c, hc, h1, h2⟩ := run_of_ref M w (Nat.find h)
      (fun s hs hb => hmin s hs ⟨by omega, hb⟩)
    have hfr := (refRun_frozen M hs0.2 (t - Nat.find h)).1
    rw [Nat.add_sub_cancel' hs0.1.le] at hfr
    refine ⟨c, Or.inr ⟨Nat.find h, hs0.1.le, hc, (blocked_iff_ref M hdet w hc).mpr hs0.2⟩,
      ?_, ?_⟩
    · rw [h1, hfr]
    · rw [h2, hfr]

/-- Under F the numerical positions do not depend on the word (Definition 1). -/
theorem ref_positions_eq (M : HolzerMachine Bool k q) (hdet : HolzerDeterministic M.instruction)
    (hF : HolzerF (HolzerUniformExecution M)) {w v : List Bool} (hlen : w.length = v.length)
    (t : ℕ) : (refRun M w.length w t).2 = (refRun M v.length v t).2 := by
  obtain ⟨c, hc, -, hcp⟩ := padded_of_ref M hdet w t
  obtain ⟨d, hd, -, hdp⟩ := padded_of_ref M hdet v t
  rw [← hcp, ← hdp]
  exact hF w v hlen t c d hc hd

end

end Agafonov.Holzer
