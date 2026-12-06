module
public import Agafonov.Holzer.UniformTupleCursor
public import Agafonov.Holzer.HeadsTrackCore
@[expose] public section

namespace Agafonov.Holzer

/-- A finite-control configuration whose heads are represented by unary-tuple cursors
(Holzer, Lemma 7). -/
structure UniformCursorConfig (r k q : ℕ) where
  state : Fin q
  cur : Fin k → UniformTupleCursor r

namespace UniformCursorConfig

/-- Every head cursor denotes a cell of the marked tuple word. -/
def Valid {r k q : ℕ} (b : Fin r → ℕ)
    (x : UniformCursorConfig r k q) : Prop :=
  ∀ i, (x.cur i).Valid b

/-- Equality with a tape configuration means equality of control and head positions. -/
def Corr {r k q : ℕ} (b : Fin r → ℕ)
    (x : UniformCursorConfig r k q)
    (c : HolzerConfig k q (holzerTuple b).length) : Prop :=
  x.Valid b ∧ c.state = x.state ∧
    ∀ i, (c.pos i).val = (x.cur i).pos b

/-- Convert valid cursors to positions on the marked tuple tape. -/
def toConfig {r k q : ℕ} (b : Fin r → ℕ)
    (x : UniformCursorConfig r k q) (hx : x.Valid b) :
    HolzerConfig k q (holzerTuple b).length :=
  ⟨x.state, fun i => ⟨(x.cur i).pos b, by
    have hbound := UniformTupleCursor.Valid.pos_le (hx i)
    omega⟩⟩

private theorem toConfig_corr {r k q : ℕ} (b : Fin r → ℕ)
    (x : UniformCursorConfig r k q) (hx : x.Valid b) :
    Corr b x (toConfig b x hx) := by
  refine ⟨hx, rfl, ?_⟩
  intro i
  rfl

end UniformCursorConfig

/-- The tuple of symbols currently seen by the cursor heads. -/
def uniformCursorView {r k q : ℕ} (b : Fin r → ℕ)
    (x : UniformCursorConfig r k q) : HolzerView Bool k :=
  fun i => (x.cur i).sym b

open scoped Classical in
/-- A classically selected enabled action, when one exists. -/
noncomputable def uniformCursorAction {r k q : ℕ}
    (H : HolzerMachine Bool k q) (b : Fin r → ℕ)
    (x : UniformCursorConfig r k q) : Option (HolzerAction k q) :=
  if h : ∃ a, HolzerEnabled H.instruction x.state (uniformCursorView b x) a
  then some h.choose else none

/-- Execute the chosen action by moving each cursor by its head direction. -/
noncomputable def uniformCursorStep {r k q : ℕ}
    (H : HolzerMachine Bool k q) (b : Fin r → ℕ)
    (x : UniformCursorConfig r k q) : Option (UniformCursorConfig r k q) :=
  match uniformCursorAction H b x with
  | none => none
  | some a => some ⟨a.1, fun i => (x.cur i).move b (a.2 i)⟩

/-- All heads begin at the first data cell, or at the right marker for an empty tuple. -/
def uniformCursorStart {r k q : ℕ}
    (H : HolzerMachine Bool k q) (b : Fin r → ℕ) :
    UniformCursorConfig r k q :=
  ⟨H.start, fun _ => UniformTupleCursor.start b⟩

/-- Iterate the cursor transition; none records that a previous step was blocked. -/
noncomputable def uniformCursorIter {r k q : ℕ}
    (H : HolzerMachine Bool k q) (b : Fin r → ℕ) :
    ℕ → Option (UniformCursorConfig r k q)
  | 0 => some (uniformCursorStart H b)
  | t + 1 => (uniformCursorIter H b t).bind (uniformCursorStep H b)

theorem uniformCursorAction_selected {r k q : ℕ}
    (H : HolzerMachine Bool k q) (b : Fin r → ℕ)
    (x : UniformCursorConfig r k q) {a : HolzerAction k q}
    (hact : uniformCursorAction H b x = some a) :
    HolzerEnabled H.instruction x.state (uniformCursorView b x) a := by
  classical
  unfold uniformCursorAction at hact
  by_cases h : ∃ a, HolzerEnabled H.instruction x.state (uniformCursorView b x) a
  · simp only [dite_eq_left h] at hact
    have heq : h.choose = a := Option.some.inj hact
    subst a
    exact h.choose_spec
  · simp only [dite_eq_right h] at hact
    cases hact

private theorem uniformCursorAction_none_iff {r k q : ℕ}
    (H : HolzerMachine Bool k q) (b : Fin r → ℕ)
    (x : UniformCursorConfig r k q) :
    uniformCursorAction H b x = none ↔
      ¬ ∃ a, HolzerEnabled H.instruction x.state (uniformCursorView b x) a := by
  classical
  unfold uniformCursorAction
  by_cases h : ∃ a, HolzerEnabled H.instruction x.state (uniformCursorView b x) a
  · simp [h]
  · simp [h]

/-- Determinism makes the selected action exactly the enabled action. -/
theorem uniformCursorAction_unique {r k q : ℕ}
    (H : HolzerMachine Bool k q) (b : Fin r → ℕ)
    (x : UniformCursorConfig r k q)
    (hdet : HolzerDeterministic H.instruction) (a : HolzerAction k q) :
    uniformCursorAction H b x = some a ↔
      HolzerEnabled H.instruction x.state (uniformCursorView b x) a := by
  constructor
  · exact uniformCursorAction_selected H b x
  · intro ha
    classical
    by_cases h : ∃ a, HolzerEnabled H.instruction x.state (uniformCursorView b x) a
    · have heq : h.choose = a :=
        hdet x.state (uniformCursorView b x) h.choose a h.choose_spec ha
      simp [uniformCursorAction, h, heq]
    · exact False.elim (h ⟨a, ha⟩)

/-- The initial cursor configuration represents the ordinary initial configuration. -/
theorem uniformCursorStart_corr {r k q : ℕ}
    (H : HolzerMachine Bool k q) (b : Fin r → ℕ) :
    UniformCursorConfig.Corr b (uniformCursorStart H b)
      (HolzerInitial H.start) := by
  refine ⟨?_, rfl, ?_⟩
  · intro i
    exact UniformTupleCursor.uniformTupleCursor_start_valid b
  · intro i
    change 1 = (UniformTupleCursor.start b).pos b
    exact (UniformTupleCursor.uniformTupleCursor_start_pos b).symm

private theorem uniformCursorCorr_observe {r k q : ℕ}
    (b : Fin r → ℕ) (x : UniformCursorConfig r k q)
    (c : HolzerConfig k q (holzerTuple b).length)
    (hxc : UniformCursorConfig.Corr b x c) :
    HolzerObserve (holzerTuple b) c = uniformCursorView b x :=
  uniformTupleCursor_observe b x.cur hxc.1 c hxc.2.2

/-- A successful cursor transition preserves validity. -/
theorem uniformCursorStep_valid {r k q : ℕ}
    (H : HolzerMachine Bool k q) (b : Fin r → ℕ)
    (x : UniformCursorConfig r k q) (hx : x.Valid b)
    (y : UniformCursorConfig r k q)
    (hstep : uniformCursorStep H b x = some y) :
    y.Valid b := by
  cases hact : uniformCursorAction H b x with
  | none =>
      simp [uniformCursorStep, hact] at hstep
  | some a =>
      have hy : y = ⟨a.1, fun i => (x.cur i).move b (a.2 i)⟩ := by
        have heq : some ⟨a.1, fun i => (x.cur i).move b (a.2 i)⟩ = some y := by
          simpa [uniformCursorStep, hact] using hstep
        exact (Option.some.inj heq).symm
      subst y
      intro i
      have ha := uniformCursorAction_selected H b x hact
      exact (UniformTupleCursor.move_valid (hx i) (a.2 i)
        (fun hs => (ha.2 i).1 hs)
        (fun hs => (ha.2 i).2 hs)).1

/-- A cursor step and an ordinary local step have exactly the same successor. -/
theorem uniformCursorStep_corr {r k q : ℕ}
    (H : HolzerMachine Bool k q) (b : Fin r → ℕ)
    (hdet : HolzerDeterministic H.instruction)
    (x : UniformCursorConfig r k q)
    (c : HolzerConfig k q (holzerTuple b).length)
    (hxc : UniformCursorConfig.Corr b x c)
    (y : UniformCursorConfig r k q)
    (hstep : uniformCursorStep H b x = some y) :
    y.Valid b ∧
      ∀ d : HolzerConfig k q (holzerTuple b).length,
        (∃ a, HolzerLocalStep H.instruction (holzerTuple b) c a d) ↔
          UniformCursorConfig.Corr b y d := by
  have hx := hxc.1
  have hstate := hxc.2.1
  have hview := uniformCursorCorr_observe b x c hxc
  have hyvalid := uniformCursorStep_valid H b x hx y hstep
  have hactExists : ∃ a, uniformCursorAction H b x = some a := by
    cases ha : uniformCursorAction H b x with
    | none => simp [uniformCursorStep, ha] at hstep
    | some a => exact ⟨a, rfl⟩
  obtain ⟨a, hact⟩ := hactExists
  have ha := uniformCursorAction_selected H b x hact
  have hy : y = ⟨a.1, fun i => (x.cur i).move b (a.2 i)⟩ := by
    have heq : some ⟨a.1, fun i => (x.cur i).move b (a.2 i)⟩ = some y := by
      simpa [uniformCursorStep, hact] using hstep
    exact (Option.some.inj heq).symm
  refine ⟨hyvalid, ?_⟩
  intro d
  constructor
  · rintro ⟨a', hlocal⟩
    have ha' : HolzerEnabled H.instruction x.state (uniformCursorView b x) a' := by
      simpa [hstate, hview] using hlocal.1
    have hact' : uniformCursorAction H b x = some a' :=
      (uniformCursorAction_unique H b x hdet a').2 ha'
    have haa' : a' = a := Option.some.inj (hact'.symm.trans hact)
    subst a'
    refine ⟨hyvalid, ?_, ?_⟩
    · rw [hy]
      exact hlocal.2.1
    · intro i
      rw [hy]
      have hmove := (UniformTupleCursor.move_valid (hx i) (a.2 i)
        (fun hs => (ha.2 i).1 hs)
        (fun hs => (ha.2 i).2 hs)).2
      have hlocalpos := hlocal.2.2 i
      have hpos := hxc.2.2 i
      simp only [Int.ofNat_eq_natCast] at hlocalpos
      show (d.pos i).val = UniformTupleCursor.pos b ((x.cur i).move b (a.2 i))
      omega
  · intro hcorr
    obtain ⟨_, hstateD, hposD⟩ := hcorr
    have hstateD' : d.state = a.1 := by
      rw [hstateD, hy]
    have hposD' : ∀ i,
        Int.ofNat (d.pos i).val =
          Int.ofNat (c.pos i).val + HolzerOffset (a.2 i) := by
      intro i
      have hmove := (UniformTupleCursor.move_valid (hx i) (a.2 i)
        (fun hs => (ha.2 i).1 hs)
        (fun hs => (ha.2 i).2 hs)).2
      have hpos := hxc.2.2 i
      have hposY := hposD i
      rw [hy] at hposY
      simp only [Int.ofNat_eq_natCast]
      change (d.pos i).val = UniformTupleCursor.pos b ((x.cur i).move b (a.2 i)) at hposY
      omega
    have hEnabledC : HolzerEnabled H.instruction c.state
        (HolzerObserve (holzerTuple b) c) a := by
      simpa [hstate, hview] using ha
    exact ⟨a, hEnabledC, hstateD', hposD'⟩

private theorem uniformCursorStep_none_iff_enabled {r k q : ℕ}
    (H : HolzerMachine Bool k q) (b : Fin r → ℕ)
    (x : UniformCursorConfig r k q) :
    uniformCursorStep H b x = none ↔
      ¬ ∃ a, HolzerEnabled H.instruction x.state (uniformCursorView b x) a := by
  constructor
  · intro hnone hex
    have hnot : uniformCursorAction H b x ≠ none := by
      intro hact
      exact ((uniformCursorAction_none_iff H b x).mp hact) hex
    cases hact : uniformCursorAction H b x with
    | none => exact hnot hact
    | some a =>
        have hstep : uniformCursorStep H b x =
            some ⟨a.1, fun i => (x.cur i).move b (a.2 i)⟩ := by
          simp [uniformCursorStep, hact]
        rw [hnone] at hstep
        cases hstep
  · intro hno
    have hact : uniformCursorAction H b x = none :=
      (uniformCursorAction_none_iff H b x).2 hno
    simp [uniformCursorStep, hact]

/-- No cursor successor is equivalent to having no ordinary local successor. -/
theorem uniformCursorStep_none_iff_noLocalStep {r k q : ℕ}
    (H : HolzerMachine Bool k q) (b : Fin r → ℕ)
    (hdet : HolzerDeterministic H.instruction)
    (x : UniformCursorConfig r k q)
    (c : HolzerConfig k q (holzerTuple b).length)
    (hxc : UniformCursorConfig.Corr b x c) :
    uniformCursorStep H b x = none ↔
      ¬ ∃ a d, HolzerLocalStep H.instruction (holzerTuple b) c a d := by
  have hview := uniformCursorCorr_observe b x c hxc
  have hstate := hxc.2.1
  constructor
  · intro hnone hex
    obtain ⟨a, d, hlocal⟩ := hex
    have ha : HolzerEnabled H.instruction x.state (uniformCursorView b x) a := by
      simpa [hstate, hview] using hlocal.1
    have hact := (uniformCursorAction_unique H b x hdet a).2 ha
    have hstep : uniformCursorStep H b x =
        some ⟨a.1, fun i => (x.cur i).move b (a.2 i)⟩ := by
      simp [uniformCursorStep, hact]
    rw [hnone] at hstep
    cases hstep
  · intro hno
    by_contra hnot
    obtain ⟨y, hstep⟩ : ∃ y, uniformCursorStep H b x = some y := by
      cases h : uniformCursorStep H b x with
      | none => exact False.elim (hnot h)
      | some y => exact ⟨y, rfl⟩
    have hcorrStep := uniformCursorStep_corr H b hdet x c hxc y hstep
    let d := UniformCursorConfig.toConfig b y hcorrStep.1
    have hdcorr := UniformCursorConfig.toConfig_corr b y hcorrStep.1
    obtain ⟨a, hlocal⟩ := (hcorrStep.2 d).2 hdcorr
    exact hno ⟨a, d, hlocal⟩

/-- A cursor halt is exactly a blocked ordinary configuration (Holzer, §2). -/
theorem uniformCursorBlocked_iff {r k q : ℕ}
    (H : HolzerMachine Bool k q) (b : Fin r → ℕ) (t : ℕ)
    (x : UniformCursorConfig r k q)
    (c : HolzerConfig k q (holzerTuple b).length)
    (hxc : UniformCursorConfig.Corr b x c) :
    HolzerBlocked (HolzerUniformExecution H) (holzerTuple b) t c ↔
      uniformCursorStep H b x = none := by
  rw [Logspace.heads_uniform_blocked]
  have hstate := hxc.2.1
  have hview := uniformCursorCorr_observe b x c hxc
  constructor
  · intro hblocked
    apply (uniformCursorStep_none_iff_enabled H b x).2
    intro ⟨a, ha⟩
    exact hblocked ⟨a, by simpa [hstate, hview] using ha⟩
  · intro hnone
    have hno := (uniformCursorStep_none_iff_enabled H b x).1 hnone
    intro ⟨a, ha⟩
    exact hno ⟨a, by simpa [hstate, hview] using ha⟩

/-- Every defined cursor iterate is an ordinary run of the same length. -/
theorem uniformCursorIter_run {r k q : ℕ}
    (H : HolzerMachine Bool k q) (b : Fin r → ℕ)
    (hdet : HolzerDeterministic H.instruction) :
    ∀ t x, uniformCursorIter H b t = some x →
      ∃ c, HolzerRun (HolzerUniformExecution H) (holzerTuple b) t c ∧
        UniformCursorConfig.Corr b x c := by
  intro t
  induction t with
  | zero =>
      intro x hiter
      change some (uniformCursorStart H b) = some x at hiter
      have hx : x = uniformCursorStart H b := (Option.some.inj hiter).symm
      subst x
      exact ⟨HolzerInitial H.start, rfl, uniformCursorStart_corr H b⟩
  | succ t ih =>
      intro x hiter
      change (uniformCursorIter H b t).bind (uniformCursorStep H b) = some x at hiter
      cases hi : uniformCursorIter H b t with
      | none => simp [hi] at hiter
      | some x₀ =>
          have hstep : uniformCursorStep H b x₀ = some x := by
            simpa [hi] using hiter
          obtain ⟨c₀, hr₀, hcorr₀⟩ := ih x₀ hi
          have hcorrStep := uniformCursorStep_corr H b hdet x₀ c₀ hcorr₀ x hstep
          let d := UniformCursorConfig.toConfig b x hcorrStep.1
          have hdcorr := UniformCursorConfig.toConfig_corr b x hcorrStep.1
          have hlocal := (hcorrStep.2 d).2 hdcorr
          have hholzer : HolzerStep (HolzerUniformExecution H) (holzerTuple b) t c₀ d :=
            (Logspace.heads_uniform_step H (holzerTuple b) t c₀ d).mpr hlocal
          exact ⟨d, ⟨c₀, hr₀, hholzer⟩, hdcorr⟩

/-- Every ordinary run is represented by the cursor iterate (Holzer, Lemma 7). -/
theorem uniformCursorIter_of_run {r k q : ℕ}
    (H : HolzerMachine Bool k q) (b : Fin r → ℕ)
    (hdet : HolzerDeterministic H.instruction) :
    ∀ t c, HolzerRun (HolzerUniformExecution H) (holzerTuple b) t c →
      ∃ x, uniformCursorIter H b t = some x ∧
        UniformCursorConfig.Corr b x c := by
  intro t
  induction t with
  | zero =>
      intro c hrun
      change c = HolzerInitial H.start at hrun
      subst c
      exact ⟨uniformCursorStart H b, rfl, uniformCursorStart_corr H b⟩
  | succ t ih =>
      intro c hrun
      obtain ⟨c₀, hr₀, hstep⟩ := hrun
      obtain ⟨x₀, hiter₀, hcorr₀⟩ := ih c₀ hr₀
      have hexlocal :=
        (Logspace.heads_uniform_step H (holzerTuple b) t c₀ c).mp hstep
      obtain ⟨a, hlocal⟩ := hexlocal
      have hview := uniformCursorCorr_observe b x₀ c₀ hcorr₀
      have ha : HolzerEnabled H.instruction x₀.state (uniformCursorView b x₀) a := by
        simpa [hcorr₀.2.1, hview] using hlocal.1
      have hact := (uniformCursorAction_unique H b x₀ hdet a).2 ha
      let x₁ : UniformCursorConfig r k q :=
        ⟨a.1, fun i => (x₀.cur i).move b (a.2 i)⟩
      have hstep₁ : uniformCursorStep H b x₀ = some x₁ := by
        simp [uniformCursorStep, hact, x₁]
      have hcorrStep := uniformCursorStep_corr H b hdet x₀ c₀ hcorr₀ x₁ hstep₁
      have hcorr₁ : UniformCursorConfig.Corr b x₁ c :=
        (hcorrStep.2 c).mp ⟨a, hlocal⟩
      refine ⟨x₁, ?_, hcorr₁⟩
      simp [uniformCursorIter, hiter₀, hstep₁]

/-- Blocked-final acceptance has a short cursor witness (Holzer, Lemma 7). -/
theorem uniformCursorAccept_iff {r k q : ℕ}
    (H : HolzerMachine Bool k q) (b : Fin r → ℕ)
    (hdet : HolzerDeterministic H.instruction) :
    HolzerUniformAccepts H (holzerTuple b) ↔
      ∃ t < q * ((holzerTuple b).length + 2) ^ k, ∃ x,
        uniformCursorIter H b t = some x ∧
        uniformCursorStep H b x = none ∧ x.state ∈ H.final := by
  constructor
  · intro haccept
    obtain ⟨t, ht, c, hr, hb, hf⟩ :=
      Logspace.heads_accepts_short H (holzerTuple b) haccept
    obtain ⟨x, hiter, hcorr⟩ := uniformCursorIter_of_run H b hdet t c hr
    have hnone := (uniformCursorBlocked_iff H b t x c hcorr).mp hb
    have hfinal : x.state ∈ H.final := by
      rw [← hcorr.2.1]
      exact hf
    exact ⟨t, ht, x, hiter, hnone, hfinal⟩
  · rintro ⟨t, ht, x, hiter, hnone, hf⟩
    obtain ⟨c, hr, hcorr⟩ := uniformCursorIter_run H b hdet t x hiter
    have hb := (uniformCursorBlocked_iff H b t x c hcorr).mpr hnone
    have hfinal : c.state ∈ H.final := by
      rw [hcorr.2.1]
      exact hf
    exact ⟨t, c, ⟨hr, hb⟩, hfinal⟩

/-- Any larger iteration bound gives the same blocked-final acceptance test. -/
theorem uniformCursorAccept_iff_bounded {r k q : ℕ}
    (H : HolzerMachine Bool k q) (b : Fin r → ℕ)
    (hdet : HolzerDeterministic H.instruction) (N : ℕ)
    (hN : q * ((holzerTuple b).length + 2) ^ k ≤ N) :
    HolzerUniformAccepts H (holzerTuple b) ↔
      ∃ t < N, ∃ x, uniformCursorIter H b t = some x ∧
        uniformCursorStep H b x = none ∧ x.state ∈ H.final := by
  constructor
  · intro haccept
    obtain ⟨t, ht, x, hiter, hnone, hf⟩ :=
      (uniformCursorAccept_iff H b hdet).mp haccept
    exact ⟨t, Nat.lt_of_lt_of_le ht hN, x, hiter, hnone, hf⟩
  · rintro ⟨t, _ht, x, hiter, hnone, hf⟩
    obtain ⟨c, hr, hcorr⟩ := uniformCursorIter_run H b hdet t x hiter
    have hb := (uniformCursorBlocked_iff H b t x c hcorr).mpr hnone
    have hfinal : c.state ∈ H.final := by
      rw [hcorr.2.1]
      exact hf
    exact ⟨t, c, ⟨hr, hb⟩, hfinal⟩

/-- If every iterate before the finite bound still has a successor, no
blocked-final accepting configuration can occur within the short-run bound. -/
theorem uniformCursor_active_before_bound_not_accept {r k q : ℕ}
    (H : HolzerMachine Bool k q) (b : Fin r → ℕ)
    (hdet : HolzerDeterministic H.instruction) (N : ℕ)
    (hN : q * ((holzerTuple b).length + 2) ^ k ≤ N)
    (hactive : ∀ t < N, ∃ x,
      uniformCursorIter H b t = some x ∧ uniformCursorStep H b x ≠ none) :
    ¬ HolzerUniformAccepts H (holzerTuple b) := by
  intro haccept
  obtain ⟨t, ht, x, hiter, hnone, _hf⟩ :=
    (uniformCursorAccept_iff_bounded H b hdet N hN).mp haccept
  obtain ⟨y, hyiter, hysucc⟩ := hactive t ht
  have hxy : x = y := Option.some.inj (hiter.symm.trans hyiter)
  subst y
  exact hysucc hnone


end Agafonov.Holzer
