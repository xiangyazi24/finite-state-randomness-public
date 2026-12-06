module
public import Agafonov.Holzer.GenPackValidator
public import Agafonov.Holzer.HeadDigitMotion
public import Agafonov.Holzer.HeadRegisterTransfer
public import Agafonov.Holzer.SubsetKernel
public import Agafonov.Holzer.UnaryHeadProg
@[expose] public section

/-!
# Nondeterministic simulation on unary tapes

Monien, *Two-way multihead automata over a one-letter alphabet* (1980),
Lemmas 3 and 4. Structured programs can simulate a unary machine on
a virtual tape of a different length. The program for one round reads
the virtual markers, selects an enabled action, and updates the
representation. When no action is enabled it returns the final-state bit.
-/

namespace Agafonov.Closing.Holzer2

open Agafonov.Holzer

noncomputable section

variable {k q j : ℕ} {σ : Type}

/-- A round implements one virtual transition or returns the final-state
bit at a blocked configuration. The two directions allow the physical
representation of a virtual configuration to be nonunique. -/
structure UnarySimulationRound (M : HolzerMachine (Fin 1) k q) (x : List (Fin 1))
    (w : List Bool) (body : σ → HeadProg j (σ ⊕ Bool))
    (rep : HolzerConfig k q x.length → σ → HeadPos j w.length → Prop) : Prop where
  continue_sound : ∀ {c s u t v}, rep c s u →
    HeadExec w (body s) u (.inl t) v →
      ∃ a d, HolzerLocalStep M.instruction x c a d ∧ rep d t v
  continue_complete : ∀ {c s u a d}, rep c s u →
    HolzerLocalStep M.instruction x c a d →
      ∃ t v, HeadExec w (body s) u (.inl t) v ∧ rep d t v
  stop_sound : ∀ {c s u b v}, rep c s u → HeadExec w (body s) u (.inr b) v →
    (¬ ∃ a, HolzerEnabled M.instruction c.state (HolzerObserve x c) a) ∧
      b = decide (c.state ∈ M.final)
  stop_complete : ∀ {c s u}, rep c s u →
    (¬ ∃ a, HolzerEnabled M.instruction c.state (HolzerObserve x c) a) →
      ∃ v, HeadExec w (body s) u (.inr (decide (c.state ∈ M.final))) v

private def loopInvariant {ρ : Type} (w : List Bool) (P : HeadProg j ρ)
    (u v : HeadPos j w.length) : ρ → Prop :=
  match P with
  | .loop _ body s => fun b =>
      ∀ (I : _ → HeadPos j w.length → Prop)
        (J : _ → HeadPos j w.length → Prop),
        (∀ s t p p', I s p → HeadExec w (body s) p (.inl t) p' → I t p') →
        (∀ s r p p', I s p → HeadExec w (body s) p (.inr r) p' → J r p') →
        I s u → J b v
  | _ => fun _ => True

private theorem loopInvariant_of_exec {w : List Bool} {ρ : Type}
    {P : HeadProg j ρ} {u v : HeadPos j w.length} {b : ρ}
    (h : HeadExec w P u b v) : loopInvariant w P u v b := by
  induction h with
  | ret => trivial
  | act => trivial
  | read => trivial
  | pick => trivial
  | bind => trivial
  | loopDone h _ =>
      simp only [loopInvariant]
      intro I J _ hstop hi
      exact hstop _ _ _ _ hi h
  | loopAgain h _ _ ih =>
      simp only [loopInvariant] at ih ⊢
      intro I J hnext hstop hi
      exact ih I J hnext hstop (hnext _ _ _ _ hi h)

/-- Transfer a successful structured loop through an invariant and its
terminal postcondition (Monien, Lemmas 3 and 4). -/
theorem headLoop_post {w : List Bool} {ρ : Type} {F : Fintype σ}
    {body : σ → HeadProg j (σ ⊕ ρ)} {s : σ} {b : ρ} {u v : HeadPos j w.length}
    (h : HeadExec w (.loop F body s) u b v)
    (I : σ → HeadPos j w.length → Prop) (J : ρ → HeadPos j w.length → Prop)
    (hnext : ∀ a t p p', I a p → HeadExec w (body a) p (.inl t) p' → I t p')
    (hstop : ∀ a r p p', I a p → HeadExec w (body a) p (.inr r) p' → J r p')
    (hi : I s u) : J b v :=
  loopInvariant_of_exec h I J hnext hstop hi

private theorem unarySimulation_blocked {M : HolzerMachine (Fin 1) k q}
    {x : List (Fin 1)} {n : ℕ} (c : HolzerConfig k q x.length) :
    HolzerBlocked (HolzerUniformExecution M) x n c ↔
      ¬ ∃ a, HolzerEnabled M.instruction c.state (HolzerObserve x c) a :=
  holzerBlocked_iff_no_action c M.instruction rfl

private theorem unarySimulation_prefix [Fintype σ]
    {M : HolzerMachine (Fin 1) k q} {x : List (Fin 1)} {w : List Bool}
    {body : σ → HeadProg j (σ ⊕ Bool)}
    {rep : HolzerConfig k q x.length → σ → HeadPos j w.length → Prop}
    (hround : UnarySimulationRound M x w body rep) {s : σ} {u : HeadPos j w.length}
    (hinit : rep (HolzerInitial M.start) s u)
    {n : ℕ} (c : HolzerConfig k q x.length)
    (h : HolzerRun (HolzerUniformExecution M) x n c) :
    ∃ t v, rep c t v ∧
      ∀ b z, HeadExec w (.loop inferInstance body t) v b z →
        HeadExec w (.loop inferInstance body s) u b z := by
  induction n generalizing c with
  | zero =>
      change c = HolzerInitial M.start at h
      subst c
      exact ⟨s, u, hinit, fun _ _ he => he⟩
  | succ n ih =>
      obtain ⟨d, hd, hs⟩ := h
      obtain ⟨t, v, hrep, hp⟩ := ih d hd
      obtain ⟨a, ha⟩ := (holzerUStep_iff M x n d c).mp hs
      obtain ⟨t', v', he, hrep'⟩ := hround.continue_complete hrep ha
      exact ⟨t', v', hrep', fun b z hz => hp b z (HeadExec.loopAgain he hz)⟩

/-- A loop of simulated rounds returns true exactly when the virtual
machine has a finite run to a blocked final state. -/
theorem unarySimulation_loop_accepts [Fintype σ]
    {M : HolzerMachine (Fin 1) k q} {x : List (Fin 1)} {w : List Bool}
    {body : σ → HeadProg j (σ ⊕ Bool)}
    {rep : HolzerConfig k q x.length → σ → HeadPos j w.length → Prop}
    (hround : UnarySimulationRound M x w body rep) {s : σ} {u : HeadPos j w.length}
    (hinit : rep (HolzerInitial M.start) s u) :
    (∃ v, HeadExec w (.loop inferInstance body s) u true v) ↔
      HolzerUniformAccepts M x := by
  constructor
  · rintro ⟨v, he⟩
    let I (t : σ) (p : HeadPos j w.length) : Prop :=
      ∃ n c, HolzerRun (HolzerUniformExecution M) x n c ∧ rep c t p
    let J (b : Bool) (_ : HeadPos j w.length) : Prop :=
      ∃ n c, HolzerMaximalFinite (HolzerUniformExecution M) x n c ∧
        b = decide (c.state ∈ M.final)
    have hnext (t t' : σ) (p p' : HeadPos j w.length) (hi : I t p)
        (ht : HeadExec w (body t) p (.inl t') p') : I t' p' := by
      obtain ⟨n, c, hc, hrep⟩ := hi
      obtain ⟨a, d, ha, hrep'⟩ := hround.continue_sound hrep ht
      exact ⟨n + 1, d, ⟨c, hc, (holzerUStep_iff M x n c d).mpr ⟨a, ha⟩⟩, hrep'⟩
    have hstop (t : σ) (b : Bool) (p p' : HeadPos j w.length) (hi : I t p)
        (ht : HeadExec w (body t) p (.inr b) p') : J b p' := by
      obtain ⟨n, c, hc, hrep⟩ := hi
      obtain ⟨hb, hf⟩ := hround.stop_sound hrep ht
      exact ⟨n, c, ⟨hc, (unarySimulation_blocked c).mpr hb⟩, hf⟩
    have hinv := loopInvariant_of_exec he
    simp only [loopInvariant] at hinv
    have hpost : J true v := hinv I J hnext hstop ⟨0, _, rfl, hinit⟩
    obtain ⟨n, c, hmax, hf⟩ := hpost
    exact ⟨n, c, hmax, of_decide_eq_true hf.symm⟩
  · rintro ⟨n, c, ⟨hrun, hb⟩, hf⟩
    obtain ⟨t, v, hrep, hp⟩ := unarySimulation_prefix hround hinit c hrun
    obtain ⟨z, hz⟩ :=
      hround.stop_complete hrep ((unarySimulation_blocked c).mp hb)
    rw [decide_eq_true hf] at hz
    exact ⟨z, hp true z (HeadExec.loopDone hz)⟩

/-- Start the simulation at the represented boundary produced by an
initializer. The initializer can reject the input by returning none. -/
def unarySimulationProgram [Fintype σ] (init : HeadProg j (Option σ))
    (body : σ → HeadProg j (σ ⊕ Bool)) : HeadProg j Bool :=
  headBind init fun
    | none => .ret false
    | some s => .loop inferInstance body s

/-- A successful initialization enables the simulation exactly for the
specified input guard. -/
theorem unarySimulation_program_accepts [Fintype σ]
    {M : HolzerMachine (Fin 1) k q} {x : List (Fin 1)} {w : List Bool}
    {init : HeadProg j (Option σ)} {body : σ → HeadProg j (σ ⊕ Bool)}
    {rep : HolzerConfig k q x.length → σ → HeadPos j w.length → Prop}
    {valid : Prop} (hround : valid → UnarySimulationRound M x w body rep)
    (hinit : ∀ s u, HeadExec w init (headOrigin j w.length) (some s) u →
      valid ∧ rep (HolzerInitial M.start) s u)
    (hinitial : valid → ∃ s u, HeadExec w init (headOrigin j w.length) (some s) u) :
    (∃ v, HeadExec w (unarySimulationProgram init body) (headOrigin j w.length) true v) ↔
      valid ∧ HolzerUniformAccepts M x := by
  constructor
  · rintro ⟨v, he⟩
    rw [unarySimulationProgram, headExec_bind_iff] at he
    obtain ⟨s, u, hu, hv⟩ := he
    cases s with
    | none =>
        have hf := (headExec_ret_iff w false true u v).mp hv
        exact (Bool.false_ne_true hf.1.symm).elim
    | some s =>
        obtain ⟨hvalid, hrep⟩ := hinit s u hu
        exact ⟨hvalid, (unarySimulation_loop_accepts (hround hvalid) hrep).mp ⟨v, hv⟩⟩
  · rintro ⟨hvalid, ha⟩
    obtain ⟨s, u, hu⟩ := hinitial hvalid
    obtain ⟨v, hv⟩ :=
      (unarySimulation_loop_accepts (hround hvalid) (hinit s u hu).2).mpr ha
    exact ⟨v, HeadExec.bind hu hv⟩

local instance unarySimulationDirectionFintype : Fintype HolzerDir where
  elems := {.left, .stay, .right}
  complete := by
    intro d
    cases d <;> simp

local instance unarySimulationSymbolFintype : Fintype (HolzerTapeSym (Fin 1)) :=
  holzerPackTapeFintype (Fin 1)

def unaryEnabledActions (M : HolzerMachine (Fin 1) k q) (s : Fin q)
    (v : HolzerView (Fin 1) k) : Finset (HolzerAction k q) := by
  classical
  exact (M.instruction s v).filter fun a => HolzerLegal v a.2

private theorem mem_unaryEnabledActions (M : HolzerMachine (Fin 1) k q)
    (s : Fin q) (view : HolzerView (Fin 1) k) (a : HolzerAction k q) :
    a ∈ unaryEnabledActions M s view ↔ HolzerEnabled M.instruction s view a := by
  classical
  simp only [unaryEnabledActions, Finset.mem_filter, HolzerEnabled]

def unarySimulationChoice [Fintype σ] (M : HolzerMachine (Fin 1) k q)
    (move : σ → HolzerAction k q → HeadProg j σ)
    (s : σ) (state : Fin q) (view : HolzerView (Fin 1) k) : HeadProg j (σ ⊕ Bool) :=
  let S := unaryEnabledActions M state view
  if S.Nonempty then
    headBind (.pick S) (fun a => headBind (move s a) (fun t => .ret (.inl t)))
  else
    .ret (.inr (decide (state ∈ M.final)))

/-- Read the virtual view, choose one enabled action, and perform it.
When the effective table is empty, return the virtual final-state bit. -/
def unarySimulationBody [Fintype σ] (M : HolzerMachine (Fin 1) k q)
    (state : σ → Fin q) (readView : σ → HeadProg j (HolzerView (Fin 1) k))
    (move : σ → HolzerAction k q → HeadProg j σ) (s : σ) : HeadProg j (σ ⊕ Bool) :=
  headBind (readView s) (unarySimulationChoice M move s (state s))

private theorem unaryExec_pick_iff {ρ : Type} (w : List Bool) (S : Finset ρ)
    (u v : HeadPos j w.length) (r : ρ) :
    HeadExec w (.pick S) u r v ↔ r ∈ S ∧ v = u := by
  constructor
  · intro h
    cases h
    exact ⟨by assumption, rfl⟩
  · rintro ⟨hm, rfl⟩
    exact HeadExec.pick _ hm

private theorem unarySimulationChoice_iff [Fintype σ]
    {M : HolzerMachine (Fin 1) k q}
    {move : σ → HolzerAction k q → HeadProg j σ}
    {s : σ} {state : Fin q} {view : HolzerView (Fin 1) k}
    {w : List Bool} {u v : HeadPos j w.length} (r : σ ⊕ Bool) :
    HeadExec w (unarySimulationChoice M move s state view) u r v ↔
      match r with
      | .inl t => ∃ a, HolzerEnabled M.instruction state view a ∧
          HeadExec w (move s a) u t v
      | .inr b => (¬ ∃ a, HolzerEnabled M.instruction state view a) ∧
          b = decide (state ∈ M.final) ∧ v = u := by
  let S := unaryEnabledActions M state view
  have hmem (a : HolzerAction k q) :
      a ∈ S ↔ HolzerEnabled M.instruction state view a :=
    mem_unaryEnabledActions M state view a
  have hnonempty : S.Nonempty ↔ ∃ a, HolzerEnabled M.instruction state view a := by
    constructor
    · rintro ⟨a, ha⟩
      exact ⟨a, (hmem a).mp ha⟩
    · rintro ⟨a, ha⟩
      exact ⟨a, (hmem a).mpr ha⟩
  change HeadExec w
      (if S.Nonempty then
        headBind (.pick S) (fun a => headBind (move s a) (fun t => .ret (.inl t)))
      else .ret (.inr (decide (state ∈ M.final)))) u r v ↔ _
  by_cases hs : S.Nonempty
  · rw [ite_eq_left hs, headExec_bind_iff]
    cases r with
    | inl t =>
        constructor
        · rintro ⟨a, p, hp, he⟩
          obtain ⟨ha, hpos⟩ := (unaryExec_pick_iff w S u p a).mp hp
          subst p
          obtain ⟨t', p', hm, hr⟩ :=
            (headExec_bind_iff w _ _ u v (.inl t : σ ⊕ Bool)).mp he
          obtain ⟨ht, hq⟩ :=
            (headExec_ret_iff w (.inl t' : σ ⊕ Bool) (.inl t) p' v).mp hr
          subst p'
          have ht' := Sum.inl.inj ht
          subst t'
          exact ⟨a, (hmem a).mp ha, hm⟩
        · rintro ⟨a, ha, he⟩
          exact ⟨a, u, HeadExec.pick u ((hmem a).mpr ha),
            HeadExec.bind he (HeadExec.ret _ v)⟩
    | inr b =>
        constructor
        · rintro ⟨a, p, _, he⟩
          obtain ⟨t, p', _, hr⟩ :=
            (headExec_bind_iff w _ _ p v (.inr b : σ ⊕ Bool)).mp he
          have hf := (headExec_ret_iff w (.inl t : σ ⊕ Bool) (.inr b) p' v).mp hr
          cases hf.1
        · rintro ⟨hn, _, _⟩
          exact (hn (hnonempty.mp hs)).elim
  · rw [ite_eq_right hs, headExec_ret_iff]
    cases r with
    | inl t =>
        constructor
        · rintro ⟨he, _⟩
          cases he
        · rintro ⟨a, ha, _⟩
          exact (hs (hnonempty.mpr ⟨a, ha⟩)).elim
    | inr b =>
        constructor
        · rintro ⟨he, hp⟩
          exact ⟨fun hn => hs (hnonempty.mpr hn), Sum.inr.inj he, hp⟩
        · rintro ⟨_, he, hp⟩
          exact ⟨congrArg Sum.inr he, hp⟩

/-- The two physical macros preserve the encoded configuration during
observation and implement each specified legal move. The finite control
projects to the state of the virtual machine. -/
structure UnarySimulationMacros (M : HolzerMachine (Fin 1) k q) (x : List (Fin 1))
    (w : List Bool) (state : σ → Fin q)
    (readView : σ → HeadProg j (HolzerView (Fin 1) k))
    (move : σ → HolzerAction k q → HeadProg j σ)
    (rep : HolzerConfig k q x.length → σ → HeadPos j w.length → Prop) : Prop where
  state_ok : ∀ {c s u}, rep c s u → state s = c.state
  read_ok : ∀ {c s u}, rep c s u →
    TransferReturns w (readView s) u (fun v p => v = HolzerObserve x c ∧ rep c s p)
  move_ok : ∀ {c s u a d}, rep c s u → HolzerLocalStep M.instruction x c a d →
    TransferReturns w (move s a) u (rep d)

/-- The structured round realizes the virtual machine when its
observation and move macros implement the physical representation. -/
theorem unarySimulationBody_round [Fintype σ]
    {M : HolzerMachine (Fin 1) k q} {x : List (Fin 1)} {w : List Bool}
    {state : σ → Fin q} {readView : σ → HeadProg j (HolzerView (Fin 1) k)}
    {move : σ → HolzerAction k q → HeadProg j σ}
    {rep : HolzerConfig k q x.length → σ → HeadPos j w.length → Prop}
    (hmacros : UnarySimulationMacros M x w state readView move rep) :
    UnarySimulationRound M x w (unarySimulationBody M state readView move) rep := by
  constructor
  · intro c s u t v hc he
    rw [unarySimulationBody, headExec_bind_iff] at he
    obtain ⟨view, p, hread, hselect⟩ := he
    obtain ⟨rfl, hp⟩ := (hmacros.read_ok hc).2 _ _ hread
    rw [hmacros.state_ok hc] at hselect
    obtain ⟨a, ha, hmove⟩ := (unarySimulationChoice_iff (.inl t)).mp hselect
    obtain ⟨d, hd⟩ := HolzerLocalStep_exists M.instruction x c a ha
    exact ⟨a, d, hd, (hmacros.move_ok hp hd).2 _ _ hmove⟩
  · intro c s u a d hc hd
    have hread := hmacros.read_ok hc
    obtain ⟨view, p, hv⟩ := hread.1
    obtain ⟨rfl, hp⟩ := hread.2 _ _ hv
    obtain ⟨t, v, hmove⟩ := (hmacros.move_ok hp hd).1
    refine ⟨t, v, HeadExec.bind hv ?_, (hmacros.move_ok hp hd).2 _ _ hmove⟩
    rw [hmacros.state_ok hc]
    exact (unarySimulationChoice_iff (.inl t)).mpr ⟨a, hd.1, hmove⟩
  · intro c s u b v hc he
    rw [unarySimulationBody, headExec_bind_iff] at he
    obtain ⟨view, p, hread, hselect⟩ := he
    obtain ⟨rfl, _⟩ := (hmacros.read_ok hc).2 _ _ hread
    rw [hmacros.state_ok hc] at hselect
    obtain ⟨hn, hb, _⟩ := (unarySimulationChoice_iff (.inr b)).mp hselect
    exact ⟨hn, hb⟩
  · intro c s u hc hn
    have hread := hmacros.read_ok hc
    obtain ⟨view, p, hv⟩ := hread.1
    obtain ⟨rfl, _⟩ := hread.2 _ _ hv
    refine ⟨p, HeadExec.bind hv ?_⟩
    rw [hmacros.state_ok hc]
    exact (unarySimulationChoice_iff (.inr _)).mpr ⟨hn, rfl, rfl⟩

/-- Every Boolean-returning program on unary input defines a language in
the nondeterministic two-way class with its exact number of heads. -/
theorem unary_nfa_class_of_headProg (hj : 0 < j) (P : HeadProg j Bool) :
    {w : List (Fin 1) | ∃ v, HeadExec (unaryToBool w) P
        (headOrigin j (unaryToBool w).length) true v} ∈
      HolzerUniformClass (Fin 1) j false false := by
  obtain ⟨C, hC⟩ := headCompile_holds j Bool P
  refine ⟨inferInstance, ⟨0⟩, hj, C.states,
    holzerComap (fun _ => true) (headAcceptMachine C),
    fun h => (Bool.false_ne_true h).elim, fun h => (Bool.false_ne_true h).elim, ?_⟩
  apply Set.ext
  intro w
  change HolzerUniformAccepts _ w ↔ _
  rw [holzerComap_accepts]
  exact headCompiledAccept_holds j P C hC (unaryToBool w)


end

end Agafonov.Closing.Holzer2
