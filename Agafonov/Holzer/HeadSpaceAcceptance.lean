module
public import Agafonov.Holzer.HeadSpaceProgram
public import Mathlib.Data.Fintype.Prod
@[expose] public section

/-!
# Acceptance of the logarithmic-space head program

Holzer, *Multi-head finite automata: data-independent versus
data-dependent computations*, TCS 286 (2002), Theorem 6 (Hartmanis),
reverse direction.

One all-left motion initializes the input head and every register.
A continuing round simulates one genuine source step, and a returning
round certifies a terminal source configuration. Soundness is an
invariant of finite structured executions; completeness constructs a
loop prefix along each finite source run and then appends the terminal
decision. Neither proof assumes that every branch terminates.
-/

namespace Agafonov.Holzer

open scoped BigOperators

private def headSpaceZeroPos (k n : ℕ) : HeadPos k n :=
  fun _ => ⟨0, by omega⟩

private theorem headSpace_reg_zero {k d n : ℕ} (R : HeadReg k d) :
    headRegValue R (headSpaceZeroPos k n) = 0 := by
  simp [headRegValue, headSpaceZeroPos]

/-- An execution of an act certifies its motion, an execution of a bind
has an intermediate return, and an execution of a loop preserves any
invariant closed under continuation rounds and establishing the chosen
postcondition on returning rounds. Theorem 6 uses the last clause
with reachable, represented source configurations as its invariant.

The predicate is stated for arbitrary result types and arbitrary program
syntax, so induction does not generalize a dependent program index. -/
private def headSpaceExecFacts {k : ℕ} (w : List Bool) {ρ : Type}
    (P : HeadProg k ρ) (u v : HeadPos k w.length) : ρ → Prop :=
  match P with
  | .act m => fun _ => HeadMotionRel w m u v
  | .bind _ A f => fun r =>
      ∃ s p, HeadExec w A u s p ∧ HeadExec w (f s) p r v
  | .loop _ body s => fun r =>
      ∀ (I : _ → HeadPos k w.length → Prop)
        (J : _ → HeadPos k w.length → Prop),
        (∀ a b p q, I a p → HeadExec w (body a) p (.inl b) q → I b q) →
        (∀ a b p q, I a p → HeadExec w (body a) p (.inr b) q → J b q) →
        I s u → J r v
  | _ => fun _ => True

private theorem headSpace_exec_facts {k : ℕ} {w : List Bool} {ρ : Type}
    {P : HeadProg k ρ} {u v : HeadPos k w.length} {r : ρ}
    (h : HeadExec w P u r v) : headSpaceExecFacts w P u v r := by
  induction h with
  | ret => trivial
  | act hm => exact hm
  | read => trivial
  | pick => trivial
  | bind hp hq _ihp _ihq =>
      exact ⟨_, _, hp, hq⟩
  | loopDone hb _ih =>
      simp only [headSpaceExecFacts]
      intro I J _hstep hstop hu
      exact hstop _ _ _ _ hu hb
  | loopAgain hb _hr _ihb ih =>
      simp only [headSpaceExecFacts] at ih ⊢
      intro I J hstep hstop hu
      exact ih I J hstep hstop (hstep _ _ _ _ hu hb)

private theorem headSpace_init_motion (k : ℕ) (w : List Bool) :
    HeadMotionRel w (fun _ : Fin k => HolzerDir.left)
      (headOrigin k w.length) (headSpaceZeroPos k w.length) := by
  constructor
  · intro i
    change (HolzerRead w (headOrigin k w.length i) = .left →
      HolzerDir.left ≠ .left) ∧
      (HolzerRead w (headOrigin k w.length i) = .right →
        HolzerDir.left ≠ .right)
    constructor
    · intro h
      have hn : (headOrigin k w.length i).val ≠ 0 := by
        change (1 : ℕ) ≠ 0
        decide
      unfold HolzerRead at h
      rw [dite_eq_right hn] at h
      split at h <;> cases h
    · intro _
      decide
  · intro _i
    change (0 : ℤ) = 1 + (-1)
    decide

private theorem headSpace_init_exec (k : ℕ) (w : List Bool) :
    HeadExec w (headInit k) (headOrigin k w.length) ()
      (headSpaceZeroPos k w.length) :=
  HeadExec.act (headSpace_init_motion k w)

private theorem headSpace_init_unique {k : ℕ} {w : List Bool}
    {p : HeadPos k w.length}
    (h : HeadExec w (headInit k) (headOrigin k w.length) () p) :
    p = headSpaceZeroPos k w.length := by
  have hm : HeadMotionRel w (fun _ : Fin k => HolzerDir.left)
      (headOrigin k w.length) p :=
    headSpace_exec_facts h
  funext i
  apply Fin.ext
  have hi : Int.ofNat (p i).val = Int.ofNat 0 := hm.2 i
  exact Int.ofNat.inj hi

private theorem headSpace_initial_rep {k d g : ℕ}
    (M : Logspace.Machine) (C : HeadAlphabetCode M g)
    (L : HeadStackLayout k d) (c : ℕ)
    (hspace : ∀ w : List Bool, M.UsesSpace w (c*Logspace.logBound w.length))
    (w : List Bool) :
    HeadStackRep C L (c*Logspace.logBound w.length) w M.initial
      (M.start,M.blank) (headSpaceZeroPos k w.length) := by
  have hs : 0 < c*Logspace.logBound w.length :=
    hspace w 0 M.initial (.zero : M.Run w 0 M.initial)
  unfold HeadStackRep
  refine ⟨?_, hs, ?_, rfl, rfl, ?_, ?_, ?_, ?_⟩
  · change 0 < w.length+2
    omega
  · intro _ _
    rfl
  · exact headSpace_reg_zero (L.reg .work)
  · rw [headSpace_reg_zero]
    simp [headLeftValue, Logspace.Machine.initial]
  · rw [headSpace_reg_zero]
    simp [headRightValue, Logspace.Machine.initial, C.blank_zero]
  · exact headSpace_reg_zero (L.reg .temp)

private theorem headSpace_loop_sound {k d g : ℕ}
    (M : Logspace.Machine) (C : HeadAlphabetCode M g)
    (L : HeadStackLayout k d) (c : ℕ)
    (F : Fintype (HeadReady M))
    (P : HeadReady M → HeadProg k (HeadRoundResult M))
    (hP : HeadRoundSpec C L c P)
    (w : List Bool) {t : ℕ} {z : M.Config} {r : HeadReady M}
    {u v : HeadPos k w.length} {b : Bool}
    (hr : M.Run w t z)
    (hrep : HeadStackRep C L (c*Logspace.logBound w.length) w z r u)
    (he : HeadExec w (.loop F P r) u b v) :
    ∃ T y, M.Run w T y ∧ M.Terminal w y ∧ b = M.accept y.state := by
  let I : HeadReady M → HeadPos k w.length → Prop :=
    fun a p => ∃ T y, M.Run w T y ∧
      HeadStackRep C L (c*Logspace.logBound w.length) w y a p
  let J : Bool → HeadPos k w.length → Prop :=
    fun a _ => ∃ T y, M.Run w T y ∧ M.Terminal w y ∧ a = M.accept y.state
  have hstep (a a' : HeadReady M) (p q : HeadPos k w.length)
      (hi : I a p) (hx : HeadExec w (P a) p (.inl a') q) : I a' q := by
    obtain ⟨T,y,hy,hrel⟩ := hi
    obtain ⟨act,ha,hrel'⟩ := (hP.2 w T y a p hy hrel (.inl a') q).mp hx
    exact ⟨T+1,M.execute w y act,
      Logspace.Machine.Run.succ hy ⟨act,ha,rfl⟩,hrel'⟩
  have hstop (a : HeadReady M) (ans : Bool) (p q : HeadPos k w.length)
      (hi : I a p) (hx : HeadExec w (P a) p (.inr ans) q) : J ans q := by
    obtain ⟨T,y,hy,hrel⟩ := hi
    obtain ⟨ht,ha,_⟩ := (hP.2 w T y a p hy hrel (.inr ans) q).mp hx
    exact ⟨T,y,hy,ht,ha⟩
  have H : ∀ (I' : HeadReady M → HeadPos k w.length → Prop)
      (J' : Bool → HeadPos k w.length → Prop),
      (∀ a a' p q, I' a p → HeadExec w (P a) p (.inl a') q → I' a' q) →
      (∀ a ans p q, I' a p → HeadExec w (P a) p (.inr ans) q → J' ans q) →
      I' r u → J' b v := headSpace_exec_facts he
  exact H I J hstep hstop ⟨t,z,hr,hrep⟩

/-- A finite source prefix yields a represented boundary and a way to
prepend its executed rounds to any successful continuation from that
boundary. This formulation needs no separate concatenation semantics
for incomplete structured loops. -/
private theorem headSpace_run_prefix {k d g : ℕ}
    (M : Logspace.Machine) (C : HeadAlphabetCode M g)
    (L : HeadStackLayout k d) (c : ℕ)
    (F : Fintype (HeadReady M))
    (P : HeadReady M → HeadProg k (HeadRoundResult M))
    (hP : HeadRoundSpec C L c P) (w : List Bool)
    (hinit : HeadStackRep C L (c*Logspace.logBound w.length) w M.initial
      (M.start,M.blank) (headSpaceZeroPos k w.length))
    (hRep : ∀ T y, M.Run w T y → ∃ p : HeadPos k w.length,
      HeadStackRep C L (c*Logspace.logBound w.length) w y
        (y.state,y.tape y.workHead) p)
    {t : ℕ} {z : M.Config} (hr : M.Run w t z) :
    ∃ p : HeadPos k w.length,
      HeadStackRep C L (c*Logspace.logBound w.length) w z
        (z.state,z.tape z.workHead) p ∧
      ∀ (b : Bool) (v : HeadPos k w.length),
        HeadExec w (.loop F P (z.state,z.tape z.workHead)) p b v →
        HeadExec w (.loop F P (M.start,M.blank))
          (headSpaceZeroPos k w.length) b v := by
  induction hr with
  | zero =>
      refine ⟨headSpaceZeroPos k w.length,hinit,?_⟩
      intro b v h
      exact h
  | @succ T y z hy hs ih =>
      obtain ⟨p,hp,hprefix⟩ := ih
      obtain ⟨q,hq⟩ := hRep (T+1) z (Logspace.Machine.Run.succ hy hs)
      obtain ⟨act,ha,he⟩ := hs
      have hb : HeadExec w (P (y.state,y.tape y.workHead)) p
          (.inl (z.state,z.tape z.workHead)) q := by
        apply (hP.2 w T y (y.state,y.tape y.workHead) p hy hp
          (.inl (z.state,z.tape z.workHead)) q).mpr
        refine ⟨act,ha,?_⟩
        rw [← he]
        exact hq
      refine ⟨q,hq,?_⟩
      intro b v hv
      exact hprefix b v (HeadExec.loopAgain hb hv)

private theorem headSpace_loop_complete {k d g : ℕ}
    (M : Logspace.Machine) (C : HeadAlphabetCode M g)
    (L : HeadStackLayout k d) (c : ℕ)
    (F : Fintype (HeadReady M))
    (P : HeadReady M → HeadProg k (HeadRoundResult M))
    (hP : HeadRoundSpec C L c P) (w : List Bool)
    (hinit : HeadStackRep C L (c*Logspace.logBound w.length) w M.initial
      (M.start,M.blank) (headSpaceZeroPos k w.length))
    (hRep : ∀ T y, M.Run w T y → ∃ p : HeadPos k w.length,
      HeadStackRep C L (c*Logspace.logBound w.length) w y
        (y.state,y.tape y.workHead) p)
    (h : M.Accepts w) :
    ∃ v, HeadExec w (.loop F P (M.start,M.blank))
      (headSpaceZeroPos k w.length) true v := by
  obtain ⟨T,z,hr,ht,ha⟩ := h
  obtain ⟨p,hp,hprefix⟩ := headSpace_run_prefix M C L c F P hP w hinit hRep hr
  have hstop : HeadExec w (P (z.state,z.tape z.workHead)) p (.inr true) p :=
    (hP.2 w T z (z.state,z.tape z.workHead) p hr hp (.inr true) p).mpr
      ⟨ht,ha.symm,rfl⟩
  exact ⟨p,hprefix true p (HeadExec.loopDone hstop)⟩

private theorem headSpace_program_accepts {k d g : ℕ}
    (M : Logspace.Machine) (C : HeadAlphabetCode M g)
    (L : HeadStackLayout k d) (c : ℕ)
    (F : Fintype (HeadReady M))
    (P : HeadReady M → HeadProg k (HeadRoundResult M))
    (hP : HeadRoundSpec C L c P)
    (hspace : ∀ w : List Bool, M.UsesSpace w (c*Logspace.logBound w.length))
    (w : List Bool)
    (hRep : ∀ T y, M.Run w T y → ∃ p : HeadPos k w.length,
      HeadStackRep C L (c*Logspace.logBound w.length) w y
        (y.state,y.tape y.workHead) p) :
    (∃ v, HeadExec w (headSimProgram F P) (headOrigin k w.length) true v) ↔
      M.Accepts w := by
  have hinit := headSpace_initial_rep M C L c hspace w
  constructor
  · rintro ⟨v,he⟩
    have hb : ∃ (s : Unit) (p : HeadPos k w.length),
        HeadExec w (headInit k) (headOrigin k w.length) s p ∧
        HeadExec w (.loop F P (M.start,M.blank)) p true v :=
      headSpace_exec_facts he
    obtain ⟨s,p,hi,hl⟩ := hb
    cases s
    have hp := headSpace_init_unique hi
    subst p
    obtain ⟨T,z,hr,ht,ha⟩ :=
      headSpace_loop_sound M C L c F P hP w
        (.zero : M.Run w 0 M.initial) hinit hl
    exact ⟨T,z,hr,ht,ha.symm⟩
  · intro ha
    obtain ⟨v,hl⟩ := headSpace_loop_complete M C L c F P hP w hinit hRep ha
    exact ⟨v,HeadExec.bind (headSpace_init_exec k w) hl⟩

/-- Holzer, Theorem 6 (Hartmanis), reverse direction at the structured
program level. The head count depends only on the machine alphabet
and its logarithmic-space coefficient. All successful loops correspond
to accepting terminal source computations, and conversely every such
source computation has a successful loop. Deterministic source tables
give a syntactically deterministic program. -/
theorem headSpaceProgram_of_round :
    HeadRoundStatement → HeadAlphabetStatement → HeadLayoutStatement →
    HeadRepresentableStatement → HeadSpaceProgramStatement := by
  intro hRound hAlphabet hLayout hRepresent M c hc hspace
  let g := max 2 (Fintype.card M.Γ)
  let d := c*g+1
  let k := 1+4*d
  obtain ⟨C⟩ := hAlphabet M
  obtain ⟨L⟩ := hLayout d
  obtain ⟨P,hP⟩ := hRound M c g k hc C L hspace
  let F : Fintype (HeadReady M) := inferInstance
  refine ⟨k,by dsimp [k]; omega,headSimProgram F P,?_,?_⟩
  · intro hM
    exact HeadDet.bind (HeadDet.act _) (fun _ => HeadDet.loop _ (hP.1 hM))
  · intro w
    exact headSpace_program_accepts M C L c F P hP hspace w
      (hRepresent M c g k hc C L hspace w)

end Agafonov.Holzer
