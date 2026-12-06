module
public import Agafonov.Holzer.UnaryMachineEncoding
@[expose] public section

namespace Agafonov.Holzer.Diag

open Agafonov.Holzer
open Agafonov.Holzer.Sim

/-- The numerical configuration associated with a marked machine configuration. -/
def cfgOf {k q n : ℕ} (M : HolzerMachine (Fin 1) k q)
    (c : HolzerConfig k q n) : Sim.Cfg k :=
  ((stateRelabel M c.state).val, fun i => (c.pos i).val)

theorem read_of_zero {w : List (Fin 1)} {p : Fin (w.length + 2)} (h : p.val = 0) :
    HolzerRead w p = .left := by
  unfold HolzerRead
  rw [dite_eq_left h]

theorem read_of_last {w : List (Fin 1)} {p : Fin (w.length + 2)} (h : p.val ≠ 0)
    (h2 : p.val = w.length + 1) : HolzerRead w p = .right := by
  unfold HolzerRead
  rw [dite_eq_right h, dite_eq_left h2]

theorem read_of_mid {w : List (Fin 1)} {p : Fin (w.length + 2)} (h : p.val ≠ 0)
    (h2 : p.val ≠ w.length + 1) : HolzerRead w p = .letter 0 := by
  unfold HolzerRead
  rw [dite_eq_right h, dite_eq_right h2]
  exact congrArg HolzerTapeSym.letter (Subsingleton.elim _ _)

theorem vw_of_zero {N x : ℕ} (h : x = 0) : Sim.vw N x = 0 := by
  unfold Sim.vw
  rw [ite_eq_left h]

theorem vw_of_last {N x : ℕ} (h : x ≠ 0) (h2 : x = N) : Sim.vw N x = 2 := by
  unfold Sim.vw
  rw [ite_eq_right h, ite_eq_left h2]

theorem vw_of_mid {N x : ℕ} (h : x ≠ 0) (h2 : x ≠ N) : Sim.vw N x = 1 := by
  unfold Sim.vw
  rw [ite_eq_right h, ite_eq_right h2]

/-- The table's numerical observation decodes to the marked unary observation. -/
theorem decodeView_vw {k q : ℕ}
    (u : List (Fin 1)) (c : HolzerConfig k q u.length) :
    decodeView (fun i => Sim.vw (u.length + 1) (c.pos i).val) =
      HolzerObserve u c := by
  funext i
  unfold HolzerObserve decodeView
  beta_reduce
  by_cases h0 : (c.pos i).val = 0
  · rw [read_of_zero h0, vw_of_zero h0]
    rfl
  · by_cases h1 : (c.pos i).val = u.length + 1
    · rw [read_of_last h0 h1, vw_of_last h0 h1]
      rfl
    · rw [read_of_mid h0 h1, vw_of_mid h0 h1]
      rfl

/-- Encoding a marked unary observation gives the numerical view vector. -/
theorem encodeView_observe {k q : ℕ}
    (u : List (Fin 1)) (c : HolzerConfig k q u.length) :
    encodeView (HolzerObserve u c) =
      fun i => Sim.vw (u.length + 1) (c.pos i).val := by
  funext i
  unfold HolzerObserve encodeView
  beta_reduce
  by_cases h0 : (c.pos i).val = 0
  · rw [read_of_zero h0, vw_of_zero h0]
  · by_cases h1 : (c.pos i).val = u.length + 1
    · rw [read_of_last h0 h1, vw_of_last h0 h1]
    · rw [read_of_mid h0 h1, vw_of_mid h0 h1]

/-- Direction encoding and decoding are inverse. -/
theorem decodeDir_encodeDir (m : HolzerDir) :
    decodeDir (encodeDir m) = m := by
  cases m <;> decide

/-- Move decoding and encoding are inverse. -/
theorem encodeDir_decodeDir (x : Fin 3) :
    encodeDir (decodeDir x) = x := by
  revert x
  decide

theorem encodeDir_eq_zero (d : HolzerDir) : encodeDir d = 0 ↔ d = .left := by
  cases d <;> decide

theorem encodeDir_eq_two (d : HolzerDir) : encodeDir d = 2 ↔ d = .right := by
  cases d <;> decide

/-- The state and positions of the initial machine configuration are
the table's prescribed state zero and all-one positions. -/
theorem cfgOf_initial {k q n : ℕ}
    (M : HolzerMachine (Fin 1) k q) :
    cfgOf M (HolzerInitial (n := n) M.start) = (0, fun _ => 1) := by
  apply Prod.ext
  · simp [cfgOf, HolzerInitial, stateRelabel, zeroState]
  · funext i
    simp [cfgOf, HolzerInitial]

/-- The configuration map is injective. -/
theorem cfgOf_inj {k q n : ℕ} (M : HolzerMachine (Fin 1) k q)
    {c d : HolzerConfig k q n} (h : cfgOf M c = cfgOf M d) : c = d := by
  obtain ⟨s, p⟩ := c
  obtain ⟨s', p'⟩ := d
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  have hs : s = s' := (stateRelabel M).injective (Fin.ext h1)
  have hp : p = p' := funext fun i => Fin.ext (congrFun h2 i)
  subst hs
  subst hp
  rfl

theorem read_eq_left {α : Type} (w : List α) (p : Fin (w.length + 2)) :
    HolzerRead w p = .left ↔ p.val = 0 := by
  unfold HolzerRead
  split_ifs <;> simp_all

theorem read_eq_right {α : Type} (w : List α) (p : Fin (w.length + 2)) :
    HolzerRead w p = .right ↔ p.val = w.length + 1 := by
  unfold HolzerRead
  split_ifs <;> simp_all

/-- Legality of a move on the marked tape is legality of its numerical code. -/
theorem legal_iff {k q : ℕ} (u : List (Fin 1)) (c : HolzerConfig k q u.length)
    (m : Fin k → HolzerDir) :
    HolzerLegal (HolzerObserve u c) m ↔
      Legal (u.length + 1) (fun i => encodeDir (m i)) (fun i => (c.pos i).val) := by
  unfold HolzerLegal Legal
  refine forall_congr' fun i => and_congr ?_ ?_
  · simp only [HolzerObserve, read_eq_left, encodeDir_eq_zero]
    exact ⟨fun h h1 h2 => h h2 h1, fun h h1 h2 => h h2 h1⟩
  · simp only [HolzerObserve, read_eq_right, encodeDir_eq_two]
    exact ⟨fun h h1 h2 => h h2 h1, fun h h1 h2 => h h2 h1⟩

/-- Signed displacement is the numerical move. -/
theorem pos_iff (x y : ℕ) (d : HolzerDir) (hx : encodeDir d = 0 → x ≠ 0) :
    (Int.ofNat y = Int.ofNat x + HolzerOffset d) ↔ y = mvp (encodeDir d) x := by
  have hx' : d = .left → x ≠ 0 := fun h => hx ((encodeDir_eq_zero d).2 h)
  cases d with
  | left =>
      have := hx' rfl
      have e : (encodeDir .left).val = 0 := rfl
      unfold mvp
      rw [e]
      show (y : ℤ) = (x : ℤ) + (-1) ↔ _
      omega
  | stay =>
      have e : (encodeDir .stay).val = 1 := rfl
      unfold mvp
      rw [e]
      show (y : ℤ) = (x : ℤ) + 0 ↔ _
      omega
  | right =>
      have e : (encodeDir .right).val = 2 := rfl
      unfold mvp
      rw [e]
      show (y : ℤ) = (x : ℤ) + 1 ↔ _
      omega

theorem mvp_le (x N : ℕ) (d : HolzerDir) (hx : x ≤ N) (hr : encodeDir d = 2 → x ≠ N) :
    mvp (encodeDir d) x ≤ N := by
  have hr' : d = .right → x ≠ N := fun h => hr ((encodeDir_eq_two d).2 h)
  cases d with
  | left =>
      have e : (encodeDir .left).val = 0 := rfl
      unfold mvp
      rw [e]
      omega
  | stay =>
      have e : (encodeDir .stay).val = 1 := rfl
      unfold mvp
      rw [e]
      omega
  | right =>
      have := hr' rfl
      have e : (encodeDir .right).val = 2 := rfl
      unfold mvp
      rw [e]
      omega

theorem stepS_eq_some_iff {k : ℕ} (N : ℕ) (t : Sim.Tab k) (c c' : Sim.Cfg k) :
    stepS N t c = some c' ↔ ∃ s' m, t.act c.1 (fun i => vw N (c.2 i)) = some (s', m) ∧
      Legal N m c.2 ∧ c' = (s', fun i => mvp (m i) (c.2 i)) := by
  unfold stepS
  cases h : t.act c.1 (fun i => vw N (c.2 i)) with
  | none => simp
  | some a =>
      obtain ⟨s', m⟩ := a
      by_cases hL : Legal N m c.2
      · constructor
        · intro hh
          simp only [hL, ite_true, Option.some.injEq] at hh
          exact ⟨s', m, rfl, hL, hh.symm⟩
        · rintro ⟨s2, m2, h2, hL2, rfl⟩
          simp only [Option.some.injEq, Prod.mk.injEq] at h2
          obtain ⟨rfl, rfl⟩ := h2
          simp [hL]
      · constructor
        · intro hh
          simp [hL] at hh
        · rintro ⟨s2, m2, h2, hL2, rfl⟩
          simp only [Option.some.injEq, Prod.mk.injEq] at h2
          obtain ⟨rfl, rfl⟩ := h2
          exact absurd hL2 hL

theorem relabel_symm_val {k q : ℕ} (M : HolzerMachine (Fin 1) k q) (s : Fin q)
    (hs : (stateRelabel M s).val < q) :
    (stateRelabel M).symm ⟨(stateRelabel M s).val, hs⟩ = s := by
  have h : (⟨(stateRelabel M s).val, hs⟩ : Fin q) = stateRelabel M s := rfl
  rw [h]
  exact Equiv.symm_apply_apply _ _

theorem tab_act_some {k q : ℕ} (M : HolzerMachine (Fin 1) k q)
    (hd : HolzerDeterministic M.instruction) (u : List (Fin 1))
    (c : HolzerConfig k q u.length) {a : HolzerAction k q}
    (h : enabledAction M hd c.state (HolzerObserve u c) = some a) :
    (tabOf M hd).act (cfgOf M c).1 (fun i => vw (u.length + 1) ((cfgOf M c).2 i)) =
      some ((stateRelabel M a.1).val, fun i => encodeDir (a.2 i)) := by
  have hs : (stateRelabel M c.state).val < q := (stateRelabel M c.state).isLt
  show (tabOf M hd).act (stateRelabel M c.state).val
    (fun i => vw (u.length + 1) (c.pos i).val) = _
  have hv := decodeView_vw u c
  simp only [tabOf, dite_eq_left hs, relabel_symm_val M c.state hs, hv, h]

theorem tab_act_none {k q : ℕ} (M : HolzerMachine (Fin 1) k q)
    (hd : HolzerDeterministic M.instruction) (u : List (Fin 1))
    (c : HolzerConfig k q u.length)
    (h : enabledAction M hd c.state (HolzerObserve u c) = none) :
    (tabOf M hd).act (cfgOf M c).1 (fun i => vw (u.length + 1) ((cfgOf M c).2 i)) =
      none := by
  have hs : (stateRelabel M c.state).val < q := (stateRelabel M c.state).isLt
  show (tabOf M hd).act (stateRelabel M c.state).val
    (fun i => vw (u.length + 1) (c.pos i).val) = _
  have hv := decodeView_vw u c
  simp only [tabOf, dite_eq_left hs, relabel_symm_val M c.state hs, hv, h]

theorem tab_fin {k q : ℕ} (M : HolzerMachine (Fin 1) k q)
    (hd : HolzerDeterministic M.instruction) (s : Fin q) :
    (tabOf M hd).fin (stateRelabel M s).val = decide (s ∈ M.final) := by
  have hs : (stateRelabel M s).val < q := (stateRelabel M s).isLt
  simp only [tabOf, dite_eq_left hs, relabel_symm_val M s hs]

/-- One machine step is one table step. -/
theorem tabOf_step {k q : ℕ} (M : HolzerMachine (Fin 1) k q)
    (hd : HolzerDeterministic M.instruction) (u : List (Fin 1)) (t : ℕ)
    (c d : HolzerConfig k q u.length) :
    HolzerStep (HolzerUniformExecution M) u t c d ↔
      stepS (u.length + 1) (tabOf M hd) (cfgOf M c) = some (cfgOf M d) := by
  constructor
  · rintro ⟨a, δ, hδ, hen, hst, hpos⟩
    have hδ' : M.instruction = δ := Option.some.inj hδ
    subst hδ'
    have henab : enabledAction M hd c.state (HolzerObserve u c) = some a :=
      (enabledAction_some_iff M hd _ _ a).2 hen
    have hL := (legal_iff u c a.2).1 hen.2
    rw [stepS_eq_some_iff]
    refine ⟨_, _, tab_act_some M hd u c henab, hL, ?_⟩
    apply Prod.ext
    · show (stateRelabel M d.state).val = (stateRelabel M a.1).val
      rw [hst]
    · funext i
      exact (pos_iff _ _ _ (fun h => (hL i).1 h)).1 (hpos i)
  · intro h
    rw [stepS_eq_some_iff] at h
    obtain ⟨s', m, hact, hL, hc⟩ := h
    cases henab : enabledAction M hd c.state (HolzerObserve u c) with
    | none =>
        rw [tab_act_none M hd u c henab] at hact
        cases hact
    | some a =>
        rw [tab_act_some M hd u c henab] at hact
        simp only [Option.some.injEq, Prod.mk.injEq] at hact
        obtain ⟨rfl, rfl⟩ := hact
        have hc1 := congrArg Prod.fst hc
        have hc2 := congrArg Prod.snd hc
        refine ⟨a, M.instruction, rfl, (enabledAction_some_iff M hd _ _ a).1 henab, ?_, ?_⟩
        · exact (stateRelabel M).injective (Fin.ext hc1)
        · intro i
          exact (pos_iff _ _ _ (fun h => (hL i).1 h)).2 (congrFun hc2 i)

theorem exists_cfg_of_step {k q : ℕ} (M : HolzerMachine (Fin 1) k q)
    (hd : HolzerDeterministic M.instruction) (u : List (Fin 1))
    (c : HolzerConfig k q u.length) {c' : Sim.Cfg k}
    (h : stepS (u.length + 1) (tabOf M hd) (cfgOf M c) = some c') :
    ∃ d : HolzerConfig k q u.length, cfgOf M d = c' := by
  rw [stepS_eq_some_iff] at h
  obtain ⟨s', m, hact, hL, rfl⟩ := h
  cases henab : enabledAction M hd c.state (HolzerObserve u c) with
  | none =>
      rw [tab_act_none M hd u c henab] at hact
      cases hact
  | some a =>
      rw [tab_act_some M hd u c henab] at hact
      simp only [Option.some.injEq, Prod.mk.injEq] at hact
      obtain ⟨rfl, rfl⟩ := hact
      have hb : ∀ i, mvp (encodeDir (a.2 i)) (c.pos i).val < u.length + 2 := by
        intro i
        have h1 := (c.pos i).isLt
        have h2 := mvp_le (c.pos i).val (u.length + 1) (a.2 i) (by omega)
          (fun h => (hL i).2 h)
        omega
      exact ⟨⟨a.1, fun i => ⟨_, hb i⟩⟩, rfl⟩

/-- Blocked machine configurations are blocked table configurations. -/
theorem tabOf_blocked {k q : ℕ} (M : HolzerMachine (Fin 1) k q)
    (hd : HolzerDeterministic M.instruction) (u : List (Fin 1)) (t : ℕ)
    (c : HolzerConfig k q u.length) :
    HolzerBlocked (HolzerUniformExecution M) u t c ↔
      stepS (u.length + 1) (tabOf M hd) (cfgOf M c) = none := by
  constructor
  · intro hb
    cases h : stepS (u.length + 1) (tabOf M hd) (cfgOf M c) with
    | none => rfl
    | some c' =>
        obtain ⟨d, hd'⟩ := exists_cfg_of_step M hd u c h
        exact absurd ((tabOf_step M hd u t c d).2 (by rw [hd', h])) (hb d)
  · intro h d hs
    have := (tabOf_step M hd u t c d).1 hs
    rw [h] at this
    cases this

theorem tabOf_run_sound {k q : ℕ} (M : HolzerMachine (Fin 1) k q)
    (hd : HolzerDeterministic M.instruction) (u : List (Fin 1)) (n : ℕ) :
    ∀ c, HolzerRun (HolzerUniformExecution M) u n c →
      runS (u.length + 1) (tabOf M hd) (0, fun _ => 1) n = some (cfgOf M c) := by
  induction n with
  | zero =>
      intro c h
      have h0 : c = HolzerInitial M.start := (HolzerRun_zero _ _ _).1 h
      subst h0
      show some (0, fun _ => 1) = some (cfgOf M (HolzerInitial M.start))
      rw [cfgOf_initial]
  | succ n ih =>
      intro c ⟨d, hd1, hs⟩
      show (runS (u.length + 1) (tabOf M hd) (0, fun _ => 1) n).bind _ = _
      rw [ih d hd1]
      exact (tabOf_step M hd u n d c).1 hs

theorem tabOf_run_exists {k q : ℕ} (M : HolzerMachine (Fin 1) k q)
    (hd : HolzerDeterministic M.instruction) (u : List (Fin 1)) (n : ℕ) :
    ∀ c0, runS (u.length + 1) (tabOf M hd) (0, fun _ => 1) n = some c0 →
      ∃ d, HolzerRun (HolzerUniformExecution M) u n d ∧ cfgOf M d = c0 := by
  induction n with
  | zero =>
      intro c0 h
      refine ⟨HolzerInitial M.start, rfl, ?_⟩
      rw [cfgOf_initial]
      exact Option.some.inj h
  | succ n ih =>
      intro c0 h
      have h' : (runS (u.length + 1) (tabOf M hd) (0, fun _ => 1) n).bind
          (stepS (u.length + 1) (tabOf M hd)) = some c0 := h
      cases hr : runS (u.length + 1) (tabOf M hd) (0, fun _ => 1) n with
      | none =>
          rw [hr] at h'
          cases h'
      | some c1 =>
          rw [hr] at h'
          obtain ⟨d1, hd1, hc1⟩ := ih c1 hr
          subst hc1
          obtain ⟨d, hdd⟩ := exists_cfg_of_step M hd u d1 h'
          exact ⟨d, ⟨d1, hd1, (tabOf_step M hd u n d1 d).2 (by rw [hdd]; exact h')⟩, hdd⟩

/-- The run of the machine corresponds to the run of its table. -/
theorem tabOf_run {k q : ℕ} (M : HolzerMachine (Fin 1) k q)
    (hd : HolzerDeterministic M.instruction) (u : List (Fin 1)) (n : ℕ)
    (c : HolzerConfig k q u.length) :
    HolzerRun (HolzerUniformExecution M) u n c ↔
      runS (u.length + 1) (tabOf M hd) (0, fun _ => 1) n = some (cfgOf M c) :=
  ⟨tabOf_run_sound M hd u n c, fun h => by
    obtain ⟨d, hd1, hc⟩ := tabOf_run_exists M hd u n _ h
    have e := cfgOf_inj M hc
    subst e
    exact hd1⟩

/-- Acceptance of the machine is acceptance of the table. -/
theorem tabOf_accepts {k q : ℕ} (M : HolzerMachine (Fin 1) k q)
    (hd : HolzerDeterministic M.instruction) (u : List (Fin 1)) :
    u ∈ HolzerUniformLanguage M ↔ AccTab (u.length + 1) (tabOf M hd) := by
  show HolzerUniformAccepts M u ↔ _
  constructor
  · rintro ⟨t, c, ⟨hrun, hblk⟩, hfin⟩
    refine ⟨t, cfgOf M c, tabOf_run_sound M hd u t c hrun,
      (tabOf_blocked M hd u t c).1 hblk, ?_⟩
    show (tabOf M hd).fin (stateRelabel M c.state).val = true
    rw [tab_fin]
    simpa using hfin
  · rintro ⟨n, c0, hrun, hstop, hfin⟩
    obtain ⟨d, hd1, hc⟩ := tabOf_run_exists M hd u n c0 hrun
    subst hc
    refine ⟨n, d, ⟨hd1, (tabOf_blocked M hd u n d).2 hstop⟩, ?_⟩
    have h : (tabOf M hd).fin (stateRelabel M d.state).val = true := hfin
    rw [tab_fin] at h
    simpa using h

/-- Non-final blocking of the machine is that of the table. -/
theorem tabOf_blocks {k q : ℕ} (M : HolzerMachine (Fin 1) k q)
    (hd : HolzerDeterministic M.instruction) (u : List (Fin 1)) :
    (∃ t c, HolzerMaximalFinite (HolzerUniformExecution M) u t c ∧ c.state ∉ M.final) ↔
      BlocksNon (u.length + 1) (tabOf M hd) := by
  constructor
  · rintro ⟨t, c, ⟨hrun, hblk⟩, hfin⟩
    refine ⟨t, cfgOf M c, tabOf_run_sound M hd u t c hrun,
      (tabOf_blocked M hd u t c).1 hblk, ?_⟩
    show (tabOf M hd).fin (stateRelabel M c.state).val = false
    rw [tab_fin]
    simpa using hfin
  · rintro ⟨n, c0, hrun, hstop, hfin⟩
    obtain ⟨d, hd1, hc⟩ := tabOf_run_exists M hd u n c0 hrun
    subst hc
    refine ⟨n, d, ⟨hd1, (tabOf_blocked M hd u n d).2 hstop⟩, ?_⟩
    have h : (tabOf M hd).fin (stateRelabel M d.state).val = false := hfin
    rw [tab_fin] at h
    simpa using h

/-- A halting machine yields a table that accepts or blocks in a non-final state. -/
theorem tabOf_total {k q : ℕ} (M : HolzerMachine (Fin 1) k q)
    (hd : HolzerDeterministic M.instruction)
    (h : ∀ u : List (Fin 1), ∃ t c, HolzerMaximalFinite (HolzerUniformExecution M) u t c)
    (u : List (Fin 1)) :
    AccTab (u.length + 1) (tabOf M hd) ∨ BlocksNon (u.length + 1) (tabOf M hd) := by
  obtain ⟨t, c, hmax⟩ := h u
  by_cases hf : c.state ∈ M.final
  · exact Or.inl ((tabOf_accepts M hd u).1 (show HolzerUniformAccepts M u from ⟨t, c, hmax, hf⟩))
  · exact Or.inr ((tabOf_blocks M hd u).1 ⟨t, c, hmax, hf⟩)

end Agafonov.Holzer.Diag
