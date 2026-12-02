import Agafonov.Holzer.SubsetKernel
import Mathlib.Data.Fin.Basic

/-!
# Head monotonicity and conditional complexity comparison

Holzer, TCS 286 (2002), Theorem 19.
An additional stationary head leaves the original computation unchanged.
-/

namespace Agafonov.Holzer

private def extendAction {k q : ℕ} (a : HolzerAction k q) :
    HolzerAction (k+1) q :=
  (a.1, Fin.lastCases .stay a.2)

private noncomputable def extendMachine {α : Type} {k q : ℕ}
    (M : HolzerMachine α k q) : HolzerMachine α (k+1) q where
  start := M.start
  final := M.final
  instruction s v := (M.instruction s (fun i => v i.castSucc)).image extendAction

private def restrictConfig {k q n : ℕ} (c : HolzerConfig (k+1) q n) :
    HolzerConfig k q n :=
  ⟨c.state, fun i => c.pos i.castSucc⟩

private def extendConfig {k q n : ℕ} (c : HolzerConfig k q n) :
    HolzerConfig (k+1) q n :=
  ⟨c.state, Fin.lastCases ⟨1, by omega⟩ c.pos⟩

private theorem restrict_extend {k q n : ℕ} (c : HolzerConfig k q n) :
    restrictConfig (extendConfig c) = c := by
  cases c
  simp [restrictConfig, extendConfig]

private theorem extend_enabled {α : Type} {k q : ℕ}
    (M : HolzerMachine α k q) (s : Fin q) (v : HolzerView α (k+1))
    (a : HolzerAction (k+1) q) :
    HolzerEnabled (extendMachine M).instruction s v a ↔
      ∃ b, HolzerEnabled M.instruction s (fun i => v i.castSucc) b ∧
        extendAction b = a := by
  classical
  constructor
  · intro h
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp h.1
    refine ⟨b,⟨hb,?_⟩,rfl⟩
    intro i
    have hi := h.2 i.castSucc
    simpa [extendAction] using hi
  · rintro ⟨b,hb,rfl⟩
    refine ⟨Finset.mem_image.mpr ⟨b,hb.1,rfl⟩,?_⟩
    intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp [extendAction]
    · simpa [extendAction] using hb.2 j

private theorem extend_det {α : Type} {k q : ℕ}
    (M : HolzerMachine α k q) (h : HolzerDeterministic M.instruction) :
    HolzerDeterministic (extendMachine M).instruction := by
  intro s v a b ha hb
  obtain ⟨u,hu,rfl⟩ := (extend_enabled M s v a).mp ha
  obtain ⟨z,hz,rfl⟩ := (extend_enabled M s v b).mp hb
  exact congrArg extendAction (h s (fun i => v i.castSucc) u z hu hz)

private theorem restrict_step {α : Type} {k q : ℕ}
    (M : HolzerMachine α k q) (w : List α) (t : ℕ)
    (c d : HolzerConfig (k+1) q w.length)
    (h : HolzerStep (HolzerUniformExecution (extendMachine M)) w t c d) :
    HolzerStep (HolzerUniformExecution M) w t (restrictConfig c) (restrictConfig d) := by
  obtain ⟨a,δ,hδ,ha,hs,hm⟩ := h
  change some (extendMachine M).instruction = some δ at hδ
  have he := Option.some.inj hδ
  subst δ
  obtain ⟨b,hb,rfl⟩ := (extend_enabled M c.state (HolzerObserve w c) a).mp ha
  refine ⟨b,M.instruction,rfl,hb,hs,?_⟩
  intro i
  have hi := hm i.castSucc
  simpa [restrictConfig, extendAction] using hi

private theorem extend_step {α : Type} {k q : ℕ}
    (M : HolzerMachine α k q) (w : List α) (t : ℕ)
    (c d : HolzerConfig k q w.length)
    (h : HolzerStep (HolzerUniformExecution M) w t c d) :
    HolzerStep (HolzerUniformExecution (extendMachine M)) w t
      (extendConfig c) (extendConfig d) := by
  obtain ⟨a,δ,hδ,ha,hs,hm⟩ := h
  change some M.instruction = some δ at hδ
  have he := Option.some.inj hδ
  subst δ
  have hv : (fun i : Fin k => HolzerObserve w (extendConfig c) i.castSucc) =
      HolzerObserve w c := by
    funext i
    simp [HolzerObserve, extendConfig]
  refine ⟨extendAction a,(extendMachine M).instruction,rfl,?_,hs,?_⟩
  · apply (extend_enabled M _ _ _).mpr
    exact ⟨a,by rw [hv]; exact ha,rfl⟩
  · intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp [extendConfig, extendAction, HolzerOffset]
    · simpa [extendConfig, extendAction] using hm j

private theorem restrict_run {α : Type} {k q : ℕ}
    (M : HolzerMachine α k q) (w : List α) (t : ℕ)
    (c : HolzerConfig (k+1) q w.length)
    (h : HolzerRun (HolzerUniformExecution (extendMachine M)) w t c) :
    HolzerRun (HolzerUniformExecution M) w t (restrictConfig c) := by
  induction t generalizing c with
  | zero =>
      change c = HolzerInitial M.start at h
      rw [h]
      rfl
  | succ t ih =>
      obtain ⟨d,hd,hs⟩ := h
      exact ⟨restrictConfig d,ih d hd,restrict_step M w t d c hs⟩

private theorem extend_run {α : Type} {k q : ℕ}
    (M : HolzerMachine α k q) (w : List α) (t : ℕ)
    (c : HolzerConfig k q w.length)
    (h : HolzerRun (HolzerUniformExecution M) w t c) :
    HolzerRun (HolzerUniformExecution (extendMachine M)) w t (extendConfig c) := by
  induction t generalizing c with
  | zero =>
      change c = HolzerInitial M.start at h
      rw [h]
      change extendConfig (HolzerInitial M.start) = HolzerInitial M.start
      apply congrArg (HolzerConfig.mk M.start)
      funext i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · exact Fin.lastCases_last (motive := fun _ : Fin (k+1) => Fin (w.length+2))
      · exact Fin.lastCases_castSucc (motive := fun _ : Fin (k+1) => Fin (w.length+2)) j
  | succ t ih =>
      obtain ⟨d,hd,hs⟩ := h
      exact ⟨extendConfig d,ih d hd,extend_step M w t d c hs⟩

private theorem restrict_blocked {α : Type} {k q : ℕ}
    (M : HolzerMachine α k q) (w : List α) (t : ℕ)
    (c : HolzerConfig (k+1) q w.length)
    (h : HolzerBlocked (HolzerUniformExecution (extendMachine M)) w t c) :
    HolzerBlocked (HolzerUniformExecution M) w t (restrictConfig c) := by
  apply (holzerBlocked_iff_no_action (restrictConfig c) M.instruction rfl).mpr
  rintro ⟨a,ha⟩
  have hv : HolzerEnabled (extendMachine M).instruction c.state
      (HolzerObserve w c) (extendAction a) :=
    (extend_enabled M _ _ _).mpr ⟨a,ha,rfl⟩
  exact ((holzerBlocked_iff_no_action c (extendMachine M).instruction rfl).mp h)
    ⟨extendAction a,hv⟩

private theorem extend_blocked {α : Type} {k q : ℕ}
    (M : HolzerMachine α k q) (w : List α) (t : ℕ)
    (c : HolzerConfig k q w.length)
    (h : HolzerBlocked (HolzerUniformExecution M) w t c) :
    HolzerBlocked (HolzerUniformExecution (extendMachine M)) w t (extendConfig c) := by
  intro d hd
  have hs := restrict_step M w t (extendConfig c) d hd
  rw [restrict_extend] at hs
  exact h _ hs

private theorem extend_language {α : Type} {k q : ℕ}
    (M : HolzerMachine α k q) :
    HolzerUniformLanguage (extendMachine M) = HolzerUniformLanguage M := by
  ext w
  constructor
  · rintro ⟨t,c,hc,hf⟩
    exact ⟨t,restrictConfig c,⟨restrict_run M w t c hc.1,
      restrict_blocked M w t c hc.2⟩,hf⟩
  · rintro ⟨t,c,hc,hf⟩
    exact ⟨t,extendConfig c,⟨extend_run M w t c hc.1,
      extend_blocked M w t c hc.2⟩,hf⟩

/-- Stationary head padding for both ordinary two-way classes (Theorem 17). -/
theorem holzerUniform_twoWay_mono {α : Type} {k l : ℕ} (det : Bool) (hkl : k ≤ l) :
    HolzerUniformClass α k det false ⊆ HolzerUniformClass α l det false := by
  induction hkl with
  | refl => exact fun _ h => h
  | @step l hkl ih =>
      intro L hL
      obtain ⟨hf,hn,hk,q,M,hd,_,hLang⟩ := ih hL
      refine ⟨hf,hn,by omega,q,extendMachine M,?_,?_,
        (extend_language M).trans hLang⟩
      · intro h
        exact extend_det M (hd h)
      · intro h
        cases h

/-- Ordinary deterministic two-way head monotonicity (Theorem 19). -/
theorem holzerUniform_det_mono {α : Type} {k l : ℕ} (hkl : k ≤ l) :
    HolzerUniformClass α k true false ⊆ HolzerUniformClass α l true false :=
  holzerUniform_twoWay_mono true hkl

/-- Theorem 19, with precisely the external suppliers of the frozen statement. -/
theorem HolzerTheoremNineteenStatement_holds : HolzerTheoremNineteenStatement := by
  intro NCone Logspace Red mode _hmode hsub hchar hcomplete hclosed heq
  obtain ⟨k,hk,hclass⟩ := heq
  obtain ⟨G,hG,_hGL,hred⟩ := hcomplete
  obtain ⟨hf,hn,hpos,q,M,hd,_hw,hLang⟩ := hG
  have htwo : G ∈ HolzerUniformClass Bool 2 true false := by
    refine ⟨hf,hn,hpos,q,M,hd,?_,hLang⟩
    intro h
    cases h
  have hg : G ∈ HolzerUniformClass Bool k true false :=
    holzerUniform_det_mono hk htwo
  have hgdi : G ∈ HolzerUniformDiClass Bool k true false mode := by
    rw [hclass]
    exact hg
  have hgNC : G ∈ NCone := by
    rw [hchar]
    exact ⟨k,by omega,hgdi⟩
  apply Set.Subset.antisymm hsub
  intro A hA
  obtain ⟨f,hf,hr⟩ := hred A hA
  exact hclosed A G f hf hr hgNC

end Agafonov.Holzer

#print axioms Agafonov.Holzer.holzerUniform_twoWay_mono
#print axioms Agafonov.Holzer.holzerUniform_det_mono
#print axioms Agafonov.Holzer.HolzerTheoremNineteenStatement_holds
