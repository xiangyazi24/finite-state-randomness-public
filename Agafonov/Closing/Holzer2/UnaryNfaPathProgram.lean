module
public import Agafonov.Closing.Holzer2.BoundedRegisterChoice
public import Agafonov.Closing.Holzer2.ReachabilityCounting
@[expose] public section

/-!
# A bounded path witness in head registers

The program guesses one successive configuration at a time. It stores
only the current vertex, the next guess, and the step counter. The
caller's edge test checks a transition or a stationary padding step.
-/

namespace Agafonov.Closing.Holzer2

open Agafonov.Holzer

/-- Distinct user registers for the source, target, path length, vertex
bound, elapsed steps, current vertex, and next candidate. -/
abbrev UnaryNfaPathRegisters (m : ℕ) := Fin 7 ↪ Fin m

namespace UnaryNfaPathRegisters

variable {m : ℕ}

/-- The start vertex for the path witness. -/
abbrev source (R : UnaryNfaPathRegisters m) : Fin m := R 0
/-- The vertex that the witness must reach. -/
abbrev target (R : UnaryNfaPathRegisters m) : Fin m := R 1
/-- The number of steps to guess, including stationary steps. -/
abbrev length (R : UnaryNfaPathRegisters m) : Fin m := R 2
/-- The exclusive upper bound on a vertex index. -/
abbrev limit (R : UnaryNfaPathRegisters m) : Fin m := R 3
/-- The number of steps completed so far. -/
abbrev elapsed (R : UnaryNfaPathRegisters m) : Fin m := R 4
/-- The last vertex reached by the witness. -/
abbrev current (R : UnaryNfaPathRegisters m) : Fin m := R 5
/-- The next vertex guessed for validation. -/
abbrev candidate (R : UnaryNfaPathRegisters m) : Fin m := R 6

end UnaryNfaPathRegisters

private theorem unaryNfaPathReg_ne {m : ℕ} (R : UnaryNfaPathRegisters m) {i j : Fin 7}
    (h : i ≠ j) : R i ≠ R j := fun e => h (R.injective e)

/-- The subroutine preserves every numerical register except its three
working registers. -/
def UnaryNfaPathFrame {m : ℕ} (R : UnaryNfaPathRegisters m) (a b : Fin m → ℕ) : Prop :=
  ∀ i, i ≠ R.elapsed → i ≠ R.current → i ≠ R.candidate → b i = a i

private theorem unaryNfaPathFrame_trans {m : ℕ} (R : UnaryNfaPathRegisters m)
    {a b c : Fin m → ℕ} (hab : UnaryNfaPathFrame R a b) (hbc : UnaryNfaPathFrame R b c) :
    UnaryNfaPathFrame R a c :=
  fun i h₁ h₂ h₃ => (hbc i h₁ h₂ h₃).trans (hab i h₁ h₂ h₃)

private theorem unaryNfaPathFrame_length {m : ℕ} {R : UnaryNfaPathRegisters m}
    {a b : Fin m → ℕ} (h : UnaryNfaPathFrame R a b) : b R.length = a R.length :=
  h _ (unaryNfaPathReg_ne R (by decide : (2 : Fin 7) ≠ 4))
    (unaryNfaPathReg_ne R (by decide : (2 : Fin 7) ≠ 5))
    (unaryNfaPathReg_ne R (by decide : (2 : Fin 7) ≠ 6))

private theorem unaryNfaPathFrame_limit {m : ℕ} {R : UnaryNfaPathRegisters m}
    {a b : Fin m → ℕ} (h : UnaryNfaPathFrame R a b) : b R.limit = a R.limit :=
  h _ (unaryNfaPathReg_ne R (by decide : (3 : Fin 7) ≠ 4))
    (unaryNfaPathReg_ne R (by decide : (3 : Fin 7) ≠ 5))
    (unaryNfaPathReg_ne R (by decide : (3 : Fin 7) ≠ 6))

private theorem unaryNfaPathFrame_target {m : ℕ} {R : UnaryNfaPathRegisters m}
    {a b : Fin m → ℕ} (h : UnaryNfaPathFrame R a b) : b R.target = a R.target :=
  h _ (unaryNfaPathReg_ne R (by decide : (1 : Fin 7) ≠ 4))
    (unaryNfaPathReg_ne R (by decide : (1 : Fin 7) ≠ 5))
    (unaryNfaPathReg_ne R (by decide : (1 : Fin 7) ≠ 6))

/-- On the caller's allowed numerical states, the test preserves the
represented state and accepts an edge or stutter. -/
def UnaryNfaPathEdgeSpecAt {K m d N : ℕ} (L : UniformRegLayout K d (m + 2))
    (R : UnaryNfaPathRegisters m) (w : List Bool) (edge : Fin N → Fin N → Bool)
    (test : HeadProg K Bool) (Allowed : (Fin m → ℕ) → Prop) : Prop :=
  ∀ (a : Fin m → ℕ) (p : HeadPos K w.length) (x y : Fin N),
    RInv L p a → Allowed a → a R.limit = N → a R.current = x.val → a R.candidate = y.val →
    TransferReturns w test p (fun ok q => RInv L q a ∧ (ok = true ↔ x = y ∨ edge x y = true))

/-- An unguarded edge test can be used on every represented numerical state. -/
def UnaryNfaPathEdgeSpec {K m d N : ℕ} (L : UniformRegLayout K d (m + 2))
    (R : UnaryNfaPathRegisters m) (w : List Bool) (edge : Fin N → Fin N → Bool)
    (test : HeadProg K Bool) : Prop :=
  ∀ (a : Fin m → ℕ) (p : HeadPos K w.length) (x y : Fin N),
    RInv L p a → a R.limit = N → a R.current = x.val → a R.candidate = y.val →
    TransferReturns w test p (fun ok q => RInv L q a ∧ (ok = true ↔ x = y ∨ edge x y = true))

private theorem unaryNfaPathEdgeSpec_trivial {K m d N : ℕ} {L : UniformRegLayout K d (m + 2)}
    {R : UnaryNfaPathRegisters m} {w : List Bool} {edge : Fin N → Fin N → Bool} {test : HeadProg K Bool}
    (h : UnaryNfaPathEdgeSpec L R w edge test) :
    UnaryNfaPathEdgeSpecAt L R w edge test (fun _ => True) :=
  fun a p x y hp _ => h a p x y hp

private theorem unaryNfaPathCandidate_frame {m : ℕ} (R : UnaryNfaPathRegisters m)
    (a : Fin m → ℕ) (e : ℕ) : UnaryNfaPathFrame R a (uniformRegWrite a R.candidate e) :=
  fun _ _ _ hc => uniformRegWrite_ne _ _ hc

def unaryNfaPathInitCmd {m : ℕ} (R : UnaryNfaPathRegisters m) : RCmd m :=
  .seq (.clear R.elapsed) (.copy R.current R.source)

private def unaryNfaPathInitState {m : ℕ} (R : UnaryNfaPathRegisters m)
    (a : Fin m → ℕ) : Fin m → ℕ :=
  uniformRegWrite (uniformRegWrite a R.elapsed 0) R.current (a R.source)

private theorem unaryNfaPathInit_frame {m : ℕ} (R : UnaryNfaPathRegisters m)
    (a : Fin m → ℕ) : UnaryNfaPathFrame R a (unaryNfaPathInitState R a) := by
  intro i hi hj _
  rw [unaryNfaPathInitState, uniformRegWrite_ne _ _ hj, uniformRegWrite_ne _ _ hi]

private theorem unaryNfaPathInit_elapsed {m : ℕ} (R : UnaryNfaPathRegisters m)
    (a : Fin m → ℕ) : unaryNfaPathInitState R a R.elapsed = 0 := by
  rw [unaryNfaPathInitState, uniformRegWrite_ne _ _ (unaryNfaPathReg_ne R (by decide : (4 : Fin 7) ≠ 5)),
    uniformRegWrite_self]

private theorem unaryNfaPathInit_current {m : ℕ} (R : UnaryNfaPathRegisters m)
    (a : Fin m → ℕ) : unaryNfaPathInitState R a R.current = a R.source := by
  rw [unaryNfaPathInitState, uniformRegWrite_self]

private theorem unaryNfaPathInit_returns {K m d : ℕ} (L : UniformRegLayout K d (m + 2))
    (R : UnaryNfaPathRegisters m) {w : List Bool} {a : Fin m → ℕ} {p : HeadPos K w.length}
    (hp : RInv L p a) :
    TransferReturns w ((unaryNfaPathInitCmd R).compile L) p
      (fun _ q => RInv L q (unaryNfaPathInitState R a)) := by
  have hr := RRun.seq (C := headCap w.length d) (RRun.clear R.elapsed a)
    (RRun.copy R.current R.source (uniformRegWrite a R.elapsed 0)
      (unaryNfaPathReg_ne R (by decide : (5 : Fin 7) ≠ 0)))
  rw [uniformRegWrite_ne _ _ (unaryNfaPathReg_ne R (by decide : (0 : Fin 7) ≠ 4))] at hr
  exact transfer_of_sound L w _ p hp (RRun.sound L w hr)

def unaryNfaPathAdvanceCmd {m : ℕ} (R : UnaryNfaPathRegisters m) : RCmd m :=
  .seq (.copy R.current R.candidate) (.inc R.elapsed)

private def unaryNfaPathAdvanceState {m : ℕ} (R : UnaryNfaPathRegisters m)
    (a : Fin m → ℕ) : Fin m → ℕ :=
  uniformRegWrite (uniformRegWrite a R.current (a R.candidate)) R.elapsed (a R.elapsed + 1)

private def unaryNfaPathNextState {m : ℕ} (R : UnaryNfaPathRegisters m)
    (a : Fin m → ℕ) (value : ℕ) : Fin m → ℕ :=
  unaryNfaPathAdvanceState R (uniformRegWrite a R.candidate value)

private theorem unaryNfaPathNext_frame {m : ℕ} (R : UnaryNfaPathRegisters m)
    (a : Fin m → ℕ) (e : ℕ) : UnaryNfaPathFrame R a (unaryNfaPathNextState R a e) := by
  intro i h₁ h₂ h₃
  rw [unaryNfaPathNextState, unaryNfaPathAdvanceState, uniformRegWrite_ne _ _ h₁,
    uniformRegWrite_ne _ _ h₂, uniformRegWrite_ne _ _ h₃]

private theorem unaryNfaPathNext_elapsed {m : ℕ} (R : UnaryNfaPathRegisters m)
    (a : Fin m → ℕ) (e : ℕ) : unaryNfaPathNextState R a e R.elapsed = a R.elapsed + 1 := by
  rw [unaryNfaPathNextState, unaryNfaPathAdvanceState, uniformRegWrite_self,
    uniformRegWrite_ne _ _ (unaryNfaPathReg_ne R (by decide : (4 : Fin 7) ≠ 6))]

private theorem unaryNfaPathNext_current {m : ℕ} (R : UnaryNfaPathRegisters m)
    (a : Fin m → ℕ) (e : ℕ) : unaryNfaPathNextState R a e R.current = e := by
  rw [unaryNfaPathNextState, unaryNfaPathAdvanceState,
    uniformRegWrite_ne _ _ (unaryNfaPathReg_ne R (by decide : (5 : Fin 7) ≠ 4)),
    uniformRegWrite_self, uniformRegWrite_self]

private theorem unaryNfaPathAdvance_returns {K m d : ℕ} (L : UniformRegLayout K d (m + 2))
    (R : UnaryNfaPathRegisters m) {w : List Bool} {a : Fin m → ℕ} {p : HeadPos K w.length}
    (hp : RInv L p a) (hstep : a R.elapsed < a R.length) :
    TransferReturns w ((unaryNfaPathAdvanceCmd R).compile L) p
      (fun _ q => RInv L q (unaryNfaPathAdvanceState R a)) := by
  have hb := headRegValue_bound (L.reg (rI R.length)) p
  rw [hp.1 R.length] at hb
  have he : R.elapsed ≠ R.current := unaryNfaPathReg_ne R (by decide : (4 : Fin 7) ≠ 5)
  have hcap : uniformRegWrite a R.current (a R.candidate) R.elapsed + 1 < headCap w.length d := by
    rw [uniformRegWrite_ne _ _ he]
    omega
  have hr := RRun.seq
    (RRun.copy R.current R.candidate a (unaryNfaPathReg_ne R (by decide : (5 : Fin 7) ≠ 6)))
    (RRun.inc R.elapsed (uniformRegWrite a R.current (a R.candidate)) hcap)
  rw [uniformRegWrite_ne _ _ he] at hr
  exact transfer_of_sound L w _ p hp (RRun.sound L w hr)

private theorem unaryNfaPathChosen_returns {K m d N : ℕ} (L : UniformRegLayout K d (m + 2))
    (R : UnaryNfaPathRegisters m) {w : List Bool} {edge : Fin N → Fin N → Bool} {test : HeadProg K Bool}
    {Allowed : (Fin m → ℕ) → Prop} (htest : UnaryNfaPathEdgeSpecAt L R w edge test Allowed)
    {a : Fin m → ℕ} {p : HeadPos K w.length}
    (x y : Fin N) (hp : RInv L p (uniformRegWrite a R.candidate y.val))
    (ha : Allowed (uniformRegWrite a R.candidate y.val))
    (hlimit : a R.limit = N) (hx : a R.current = x.val) :
    TransferReturns w test p (fun ok q =>
      RInv L q (uniformRegWrite a R.candidate y.val) ∧ (ok = true ↔ x = y ∨ edge x y = true)) := by
  refine htest _ p x y hp ha ?_ ?_ ?_
  · rwa [uniformRegWrite_ne _ _ (unaryNfaPathReg_ne R (by decide : (3 : Fin 7) ≠ 6))]
  · rwa [uniformRegWrite_ne _ _ (unaryNfaPathReg_ne R (by decide : (5 : Fin 7) ≠ 6))]
  · rw [uniformRegWrite_self]

def unaryNfaPathBody {K m d : ℕ} (L : UniformRegLayout K d (m + 2))
    (R : UnaryNfaPathRegisters m) (test : HeadProg K Bool) (_ : Unit) :
    HeadProg K (Unit ⊕ Unit) :=
  headBind ((RCond.lt R.elapsed R.length).compile L) fun more =>
    if more then
      headBind (boundedRegisterChoice L R.candidate R.limit) fun _ =>
        headBind test fun ok =>
          if ok then headSeq ((unaryNfaPathAdvanceCmd R).compile L) (.ret (.inl ()))
          else .fail
    else .ret (.inr ())

/-- Guess a bounded path and check the last vertex against the target. -/
def unaryNfaPathProgram {K m d : ℕ} (L : UniformRegLayout K d (m + 2))
    (R : UnaryNfaPathRegisters m) (test : HeadProg K Bool) : HeadProg K Bool :=
  headSeq ((unaryNfaPathInitCmd R).compile L) <|
    headSeq (.loop inferInstance (unaryNfaPathBody L R test) ()) <|
      (RCond.eq R.current R.target).compile L

private theorem unaryNfaPathBody_sound {K m d N : ℕ} (L : UniformRegLayout K d (m + 2))
    (R : UnaryNfaPathRegisters m) {w : List Bool} {edge : Fin N → Fin N → Bool} {test : HeadProg K Bool}
    {Allowed : (Fin m → ℕ) → Prop} (htest : UnaryNfaPathEdgeSpecAt L R w edge test Allowed)
    (hstable : ∀ {a b}, UnaryNfaPathFrame R a b → Allowed a → Allowed b)
    {a : Fin m → ℕ} {p q : HeadPos K w.length} (ha : Allowed a)
    (x : Fin N) (hp : RInv L p a) (hlimit : a R.limit = N) (hx : a R.current = x.val)
    {out : Unit ⊕ Unit} (h : HeadExec w (unaryNfaPathBody L R test ()) p out q) :
    match out with
    | .inl _ => a R.elapsed < a R.length ∧
        ∃ y : Fin N, (x = y ∨ edge x y = true) ∧ RInv L q (unaryNfaPathNextState R a y.val)
    | .inr _ => a R.length ≤ a R.elapsed ∧ q = p := by
  unfold unaryNfaPathBody at h
  obtain ⟨more, u, hc, h⟩ := (headExec_bind_iff w _ _ _ _ _).mp h
  obtain ⟨rfl, hcmp⟩ := (transfer_cond L w (.lt R.elapsed R.length) hp).2 more u hc
  cases more with
  | false =>
    simp only [Bool.false_eq_true, ite_false] at h
    obtain ⟨rfl, rfl⟩ := (HeadRoundProof.execRet w _ _ _ _).mp h
    exact ⟨Nat.le_of_not_gt (fun he => Bool.false_ne_true (hcmp.mpr he)), rfl⟩
  | true =>
    simp only [ite_true] at h
    have hlt : a R.elapsed < a R.length := hcmp.mp rfl
    obtain ⟨returned, u, hchoice, h⟩ := (headExec_bind_iff w _ _ _ _ _).mp h
    cases returned
    obtain ⟨e, he, hu⟩ := boundedRegisterChoice_sound L R.candidate R.limit
      (unaryNfaPathReg_ne R (by decide : (6 : Fin 7) ≠ 3)) hp hchoice
    let y : Fin N := ⟨e, hlimit ▸ he⟩
    obtain ⟨ok, v, hedge, h⟩ := (headExec_bind_iff w _ _ _ _ _).mp h
    have hallowed := hstable (unaryNfaPathCandidate_frame R a y.val) ha
    obtain ⟨hv, hspec⟩ := (unaryNfaPathChosen_returns L R htest x y hu hallowed hlimit hx).2 ok v hedge
    cases ok with
    | false =>
      simp only [Bool.false_eq_true, ite_false] at h
      exact (headExec_fail_false h).elim
    | true =>
      simp only [ite_true] at h
      obtain ⟨z, hadv, hret⟩ := (headExec_seq_iff w _ _ _ _ _).mp h
      obtain ⟨rfl, rfl⟩ := (HeadRoundProof.execRet w _ _ _ _).mp hret
      have hlt' : uniformRegWrite a R.candidate y.val R.elapsed <
          uniformRegWrite a R.candidate y.val R.length := by
        rwa [uniformRegWrite_ne _ _ (unaryNfaPathReg_ne R (by decide : (4 : Fin 7) ≠ 6)),
          uniformRegWrite_ne _ _ (unaryNfaPathReg_ne R (by decide : (2 : Fin 7) ≠ 6))]
      exact ⟨hlt, y, hspec.mp rfl,
        (unaryNfaPathAdvance_returns L R hv hlt').2 () _ hadv⟩

private theorem unaryNfaPathBody_done {K m d : ℕ} (L : UniformRegLayout K d (m + 2))
    (R : UnaryNfaPathRegisters m) {w : List Bool} (test : HeadProg K Bool)
    {a : Fin m → ℕ} {p : HeadPos K w.length} (hp : RInv L p a)
    (hstop : a R.length ≤ a R.elapsed) :
    HeadExec w (unaryNfaPathBody L R test ()) p (.inr ()) p := by
  have ht := transfer_cond L w (.lt R.elapsed R.length) hp
  obtain ⟨more, u, hc⟩ := ht.1
  obtain ⟨hu, hmore⟩ := ht.2 more u hc
  subst u
  cases more with
  | false => exact .bind hc (.ret _ p)
  | true =>
    have hlt : a R.elapsed < a R.length := hmore.mp rfl
    exact ((Nat.not_lt_of_ge hstop) hlt).elim

private theorem unaryNfaPathBody_more {K m d N : ℕ} (L : UniformRegLayout K d (m + 2))
    (R : UnaryNfaPathRegisters m) {w : List Bool} {edge : Fin N → Fin N → Bool} {test : HeadProg K Bool}
    {Allowed : (Fin m → ℕ) → Prop} (htest : UnaryNfaPathEdgeSpecAt L R w edge test Allowed)
    (hstable : ∀ {a b}, UnaryNfaPathFrame R a b → Allowed a → Allowed b)
    {a : Fin m → ℕ} {p : HeadPos K w.length} (ha : Allowed a)
    (x y : Fin N) (hp : RInv L p a) (hlimit : a R.limit = N) (hx : a R.current = x.val)
    (hlt : a R.elapsed < a R.length) (hm : x = y ∨ edge x y = true) :
    ∃ q, HeadExec w (unaryNfaPathBody L R test ()) p (.inl ()) q ∧
      RInv L q (unaryNfaPathNextState R a y.val) := by
  have ht := transfer_cond L w (.lt R.elapsed R.length) hp
  obtain ⟨more, u, hc⟩ := ht.1
  obtain ⟨rfl, hmore⟩ := ht.2 more u hc
  have he : more = true := hmore.mpr hlt
  subst more
  obtain ⟨v, hchoice, hv⟩ := boundedRegisterChoice_complete L R.candidate R.limit
    (unaryNfaPathReg_ne R (by decide : (6 : Fin 7) ≠ 3)) hp y.val (hlimit.symm ▸ y.isLt)
  have hallowed := hstable (unaryNfaPathCandidate_frame R a y.val) ha
  have hr := unaryNfaPathChosen_returns L R htest x y hv hallowed hlimit hx
  obtain ⟨ok, a', he⟩ := hr.1
  obtain ⟨ha', hcheck⟩ := hr.2 ok a' he
  have hok : ok = true := hcheck.mpr hm
  subst ok
  have hlt' : uniformRegWrite a R.candidate y.val R.elapsed <
      uniformRegWrite a R.candidate y.val R.length := by
    rwa [uniformRegWrite_ne _ _ (unaryNfaPathReg_ne R (by decide : (4 : Fin 7) ≠ 6)),
      uniformRegWrite_ne _ _ (unaryNfaPathReg_ne R (by decide : (2 : Fin 7) ≠ 6))]
  have ha := unaryNfaPathAdvance_returns L R ha' hlt'
  obtain ⟨returned, q, hq⟩ := ha.1
  cases returned
  exact ⟨q, .bind hc (.bind hchoice (.bind he (.bind hq (.ret _ q)))), ha.2 () q hq⟩

private theorem unaryNfaPathLoop_sound {K m d N : ℕ} (L : UniformRegLayout K d (m + 2))
    (R : UnaryNfaPathRegisters m) {w : List Bool} {edge : Fin N → Fin N → Bool} {test : HeadProg K Bool}
    {Allowed : (Fin m → ℕ) → Prop} (htest : UnaryNfaPathEdgeSpecAt L R w edge test Allowed)
    (hstable : ∀ {a b}, UnaryNfaPathFrame R a b → Allowed a → Allowed b)
    {a : Fin m → ℕ} {p q : HeadPos K w.length} (ha : Allowed a)
    (start : Fin N) (hp : RInv L p (unaryNfaPathInitState R a))
    (hlimit : a R.limit = N) (hsource : a R.source = start.val)
    (h : HeadExec w (.loop inferInstance (unaryNfaPathBody L R test) ()) p () q) :
    ∃ (b : Fin m → ℕ) (y : Fin N), RInv L q b ∧ UnaryNfaPathFrame R a b ∧
      b R.current = y.val ∧ b R.elapsed = a R.length ∧ CountReach edge start (b R.elapsed) y := by
  let I (_ : Unit) (v : HeadPos K w.length) : Prop :=
    ∃ (b : Fin m → ℕ) (y : Fin N), RInv L v b ∧ UnaryNfaPathFrame R a b ∧
      b R.current = y.val ∧ b R.elapsed ≤ a R.length ∧ CountReach edge start (b R.elapsed) y
  let J (_ : Unit) (v : HeadPos K w.length) : Prop :=
    ∃ (b : Fin m → ℕ) (y : Fin N), RInv L v b ∧ UnaryNfaPathFrame R a b ∧
      b R.current = y.val ∧ b R.elapsed = a R.length ∧ CountReach edge start (b R.elapsed) y
  refine headLoop_post h I J ?_ ?_ ?_
  · rintro ⟨⟩ ⟨⟩ u v ⟨b, x, hb, hf, hx, _, hr⟩ he
    have hblimit := (unaryNfaPathFrame_limit hf).trans hlimit
    obtain ⟨hlt, y, hmov, hv⟩ := unaryNfaPathBody_sound L R htest hstable (hstable hf ha)
      x hb hblimit hx he
    refine ⟨unaryNfaPathNextState R b y.val, y, hv,
      unaryNfaPathFrame_trans R hf (unaryNfaPathNext_frame R b y.val),
      unaryNfaPathNext_current R b y.val, ?_, ?_⟩
    · rw [unaryNfaPathNext_elapsed, ← unaryNfaPathFrame_length hf]
      exact Nat.succ_le_of_lt hlt
    · rw [unaryNfaPathNext_elapsed]
      exact .step hr hmov
  · rintro ⟨⟩ ⟨⟩ u v ⟨b, x, hb, hf, hx, hle, hr⟩ he
    have hblimit := (unaryNfaPathFrame_limit hf).trans hlimit
    obtain ⟨hge, rfl⟩ := unaryNfaPathBody_sound L R htest hstable (hstable hf ha)
      x hb hblimit hx he
    rw [unaryNfaPathFrame_length hf] at hge
    exact ⟨b, x, hb, hf, hx, Nat.le_antisymm hle hge, hr⟩
  · refine ⟨unaryNfaPathInitState R a, start, hp, unaryNfaPathInit_frame R a,
      (unaryNfaPathInit_current R a).trans hsource, ?_, ?_⟩
    · rw [unaryNfaPathInit_elapsed]
      exact Nat.zero_le _
    · rw [unaryNfaPathInit_elapsed]
      exact .zero

private theorem unaryNfaPathLoop_prefix {K m d N : ℕ} (L : UniformRegLayout K d (m + 2))
    (R : UnaryNfaPathRegisters m) {w : List Bool} {edge : Fin N → Fin N → Bool} {test : HeadProg K Bool}
    {Allowed : (Fin m → ℕ) → Prop} (htest : UnaryNfaPathEdgeSpecAt L R w edge test Allowed)
    (hstable : ∀ {a b}, UnaryNfaPathFrame R a b → Allowed a → Allowed b)
    {a : Fin m → ℕ} {p : HeadPos K w.length} (ha : Allowed a)
    (start : Fin N) (hp : RInv L p (unaryNfaPathInitState R a))
    (hlimit : a R.limit = N) (hsource : a R.source = start.val)
    {t : ℕ} {y : Fin N} (hr : CountReach edge start t y) (ht : t ≤ a R.length) :
    ∃ (b : Fin m → ℕ) (q : HeadPos K w.length), RInv L q b ∧ UnaryNfaPathFrame R a b ∧
      b R.current = y.val ∧ b R.elapsed = t ∧
      ∀ z, HeadExec w (.loop inferInstance (unaryNfaPathBody L R test) ()) q () z →
        HeadExec w (.loop inferInstance (unaryNfaPathBody L R test) ()) p () z := by
  induction hr with
  | zero =>
    exact ⟨unaryNfaPathInitState R a, p, hp, unaryNfaPathInit_frame R a,
      (unaryNfaPathInit_current R a).trans hsource, unaryNfaPathInit_elapsed R a, fun _ he => he⟩
  | @step i x y _ hmov ih =>
    obtain ⟨b, u, hb, hf, hx, he, hu⟩ := ih (by omega)
    have hblimit := (unaryNfaPathFrame_limit hf).trans hlimit
    have hlt : b R.elapsed < b R.length := by
      rw [he, unaryNfaPathFrame_length hf]
      omega
    obtain ⟨v, hv, hvrep⟩ := unaryNfaPathBody_more L R htest hstable (hstable hf ha)
      x y hb hblimit hx hlt hmov
    refine ⟨unaryNfaPathNextState R b y.val, v, hvrep,
      unaryNfaPathFrame_trans R hf (unaryNfaPathNext_frame R b y.val),
      unaryNfaPathNext_current R b y.val, ?_, fun z hz => hu z (.loopAgain hv hz)⟩
    rw [unaryNfaPathNext_elapsed, he]

/-- A true return certifies the path and preserves the other user
registers under the caller's stable numerical guard. -/
theorem unaryNfaPathProgram_soundAt {K m d N : ℕ} (L : UniformRegLayout K d (m + 2))
    (R : UnaryNfaPathRegisters m) {w : List Bool} {edge : Fin N → Fin N → Bool} {test : HeadProg K Bool}
    {Allowed : (Fin m → ℕ) → Prop} (htest : UnaryNfaPathEdgeSpecAt L R w edge test Allowed)
    (hstable : ∀ {a b}, UnaryNfaPathFrame R a b → Allowed a → Allowed b)
    {a : Fin m → ℕ} {p q : HeadPos K w.length} (ha : Allowed a)
    (start target : Fin N) (hp : RInv L p a) (hlimit : a R.limit = N)
    (hsource : a R.source = start.val) (htarget : a R.target = target.val)
    (h : HeadExec w (unaryNfaPathProgram L R test) p true q) :
    CountReach edge start (a R.length) target ∧
      ∃ b, RInv L q b ∧ UnaryNfaPathFrame R a b ∧ b R.elapsed = a R.length ∧
        b R.current = target.val := by
  unfold unaryNfaPathProgram at h
  obtain ⟨u, hi, h⟩ := (headExec_seq_iff w _ _ _ _ _).mp h
  obtain ⟨v, hloop, hfinal⟩ := (headExec_seq_iff w _ _ _ _ _).mp h
  have hu := (unaryNfaPathInit_returns L R hp).2 () u hi
  obtain ⟨b, y, hb, hf, hy, he, hr⟩ :=
    unaryNfaPathLoop_sound L R htest hstable ha start hu hlimit hsource hloop
  obtain ⟨rfl, hcmp⟩ := (transfer_cond L w (.eq R.current R.target) hb).2 true q hfinal
  have hmatch : b R.current = b R.target := hcmp.mp rfl
  have hy' : y = target := Fin.ext
    (hy.symm.trans (hmatch.trans ((unaryNfaPathFrame_target hf).trans htarget)))
  subst y
  rw [he] at hr
  exact ⟨hr, b, hb, hf, he, hy⟩

/-- Every bounded path admits a true return under the caller's stable
numerical guard. -/
theorem unaryNfaPathProgram_completeAt {K m d N : ℕ} (L : UniformRegLayout K d (m + 2))
    (R : UnaryNfaPathRegisters m) {w : List Bool} {edge : Fin N → Fin N → Bool} {test : HeadProg K Bool}
    {Allowed : (Fin m → ℕ) → Prop} (htest : UnaryNfaPathEdgeSpecAt L R w edge test Allowed)
    (hstable : ∀ {a b}, UnaryNfaPathFrame R a b → Allowed a → Allowed b)
    {a : Fin m → ℕ} {p : HeadPos K w.length} (ha : Allowed a)
    (start target : Fin N) (hp : RInv L p a) (hlimit : a R.limit = N)
    (hsource : a R.source = start.val) (htarget : a R.target = target.val)
    (hr : CountReach edge start (a R.length) target) :
    ∃ q, HeadExec w (unaryNfaPathProgram L R test) p true q ∧
      ∃ b, RInv L q b ∧ UnaryNfaPathFrame R a b ∧ b R.elapsed = a R.length ∧
        b R.current = target.val := by
  have hi := unaryNfaPathInit_returns L R hp
  obtain ⟨returned, u, hu⟩ := hi.1
  cases returned
  obtain ⟨b, v, hb, hf, hx, he, hprefix⟩ :=
    unaryNfaPathLoop_prefix L R htest hstable ha start (hi.2 () u hu) hlimit hsource hr le_rfl
  have hdone : b R.length ≤ b R.elapsed := by
    simpa only [unaryNfaPathFrame_length hf, he] using (Nat.le_refl (a R.length))
  have hloop := hprefix v (.loopDone (unaryNfaPathBody_done L R test hb hdone))
  have hc := transfer_cond L w (.eq R.current R.target) hb
  obtain ⟨bit, q, hq⟩ := hc.1
  obtain ⟨hqv, hcmp⟩ := hc.2 bit q hq
  subst q
  have hbit : bit = true := hcmp.mpr (hx.trans ((unaryNfaPathFrame_target hf).trans htarget).symm)
  subst bit
  exact ⟨v, .bind hu (.bind hloop hq), b, hb, hf, he, hx⟩

/-- A true return certifies the bounded path and preserves the other
user registers. -/
theorem unaryNfaPathProgram_sound {K m d N : ℕ} (L : UniformRegLayout K d (m + 2))
    (R : UnaryNfaPathRegisters m) {w : List Bool} {edge : Fin N → Fin N → Bool} {test : HeadProg K Bool}
    (htest : UnaryNfaPathEdgeSpec L R w edge test) {a : Fin m → ℕ} {p q : HeadPos K w.length}
    (start target : Fin N) (hp : RInv L p a) (hlimit : a R.limit = N)
    (hsource : a R.source = start.val) (htarget : a R.target = target.val)
    (h : HeadExec w (unaryNfaPathProgram L R test) p true q) :
    CountReach edge start (a R.length) target ∧
      ∃ b, RInv L q b ∧ UnaryNfaPathFrame R a b ∧ b R.elapsed = a R.length ∧
        b R.current = target.val :=
  unaryNfaPathProgram_soundAt L R (unaryNfaPathEdgeSpec_trivial htest)
    (fun _ h => h) trivial start target hp hlimit hsource htarget h

/-- Each bounded path can supply one true-returning branch, with the
same frame guarantee as in the soundness direction. -/
theorem unaryNfaPathProgram_complete {K m d N : ℕ} (L : UniformRegLayout K d (m + 2))
    (R : UnaryNfaPathRegisters m) {w : List Bool} {edge : Fin N → Fin N → Bool} {test : HeadProg K Bool}
    (htest : UnaryNfaPathEdgeSpec L R w edge test) {a : Fin m → ℕ} {p : HeadPos K w.length}
    (start target : Fin N) (hp : RInv L p a) (hlimit : a R.limit = N)
    (hsource : a R.source = start.val) (htarget : a R.target = target.val)
    (hr : CountReach edge start (a R.length) target) :
    ∃ q, HeadExec w (unaryNfaPathProgram L R test) p true q ∧
      ∃ b, RInv L q b ∧ UnaryNfaPathFrame R a b ∧ b R.elapsed = a R.length ∧
        b R.current = target.val :=
  unaryNfaPathProgram_completeAt L R (unaryNfaPathEdgeSpec_trivial htest)
    (fun _ h => h) trivial start target hp hlimit hsource htarget hr

/-- A branch succeeds exactly when there is a path bounded by the
stored length. -/
theorem unaryNfaPathProgram_iff {K m d N : ℕ} (L : UniformRegLayout K d (m + 2))
    (R : UnaryNfaPathRegisters m) {w : List Bool} {edge : Fin N → Fin N → Bool} {test : HeadProg K Bool}
    (htest : UnaryNfaPathEdgeSpec L R w edge test) {a : Fin m → ℕ} {p : HeadPos K w.length}
    (start target : Fin N) (hp : RInv L p a) (hlimit : a R.limit = N)
    (hsource : a R.source = start.val) (htarget : a R.target = target.val) :
    (∃ q, HeadExec w (unaryNfaPathProgram L R test) p true q) ↔
      CountReach edge start (a R.length) target := by
  constructor
  · rintro ⟨q, hq⟩
    exact (unaryNfaPathProgram_sound L R htest start target hp hlimit hsource htarget hq).1
  · intro hr
    obtain ⟨q, hq, _⟩ := unaryNfaPathProgram_complete L R htest start target hp hlimit hsource htarget hr
    exact ⟨q, hq⟩


end Agafonov.Closing.Holzer2
