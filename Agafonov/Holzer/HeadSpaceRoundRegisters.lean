module
public import Agafonov.Holzer.HeadSpaceProgram
public import Agafonov.Holzer.HeadExecShape
public import Mathlib.Algebra.BigOperators.Fin
@[expose] public section

/-!
# Register composition for a simulation round

Holzer, TCS 286 (2002), Theorem 6 (Hartmanis), reverse half.
Mixed-radix numbering is injective. The structured evaluation
rules compose a stack exchange with a bounded counter move.
-/

namespace Agafonov.Holzer.HeadRoundProof

open Agafonov.Holzer

/-- Successful binds decompose at a finite intermediate return. -/
theorem execBind {k : ℕ} {σ ρ : Type} (F : Fintype σ)
    (P : HeadProg k σ) (K : σ → HeadProg k ρ)
    (w : List Bool) (p q : HeadPos k w.length) (o : ρ) :
    HeadExec w (.bind F P K) p o q ↔
      ∃ a u, HeadExec w P p a u ∧ HeadExec w (K a) u o q := by
  constructor
  · intro h
    cases h with
    | bind hp hk => exact ⟨_, _, hp, hk⟩
  · rintro ⟨a, u, hp, hk⟩
    exact HeadExec.bind hp hk

/-- Constant continuation after a Unit-returning program. -/
theorem execSeq {k : ℕ} {ρ : Type} (P : HeadProg k Unit)
    (Q : HeadProg k ρ) (w : List Bool) (p q : HeadPos k w.length) (o : ρ) :
    HeadExec w (headSeq P Q) p o q ↔
      ∃ u, HeadExec w P p () u ∧ HeadExec w Q u o q := by
  change HeadExec w (.bind _ P (fun _ => Q)) p o q ↔ _
  rw [execBind]
  constructor
  · rintro ⟨a, u, hp, hq⟩
    cases a
    exact ⟨u, hp, hq⟩
  · rintro ⟨u, hp, hq⟩
    exact ⟨(), u, hp, hq⟩

/-- A read consumes no movement and returns the actual observation. -/
theorem execReadBind {k : ℕ} {ρ : Type} (i : Fin k)
    (K : Logspace.InputSymbol → HeadProg k ρ)
    (w : List Bool) (p q : HeadPos k w.length) (o : ρ) :
    HeadExec w (headBind (.read i) K) p o q ↔
      HeadExec w (K (headMarkInput (HolzerRead w (p i)))) p o q := by
  change HeadExec w (.bind _ (.read i) K) p o q ↔ _
  rw [execBind]
  constructor
  · rintro ⟨a, u, hr, hk⟩
    obtain ⟨h1, h2⟩ := headExec_read_inv hr
    subst h1
    subst h2
    exact hk
  · intro h
    exact ⟨_, _, HeadExec.read i p, h⟩

/-- Return values and positions at a return instruction are exact. -/
theorem execRet {k : ℕ} {ρ : Type} (w : List Bool)
    (p q : HeadPos k w.length) (a o : ρ) :
    HeadExec w (.ret a) p o q ↔ o = a ∧ q = p := by
  constructor
  · intro h
    cases h
    exact ⟨rfl, rfl⟩
  · rintro ⟨h1, h2⟩
    rw [h1, h2]
    exact HeadExec.ret a p

/-- Choice returns exactly one member of the specified finite table. -/
theorem execPick {k : ℕ} {ρ : Type} (w : List Bool)
    (S : Finset ρ) (p q : HeadPos k w.length) (a : ρ) :
    HeadExec w (.pick S) p a q ↔ a ∈ S ∧ q = p := by
  constructor
  · intro h
    cases h
    exact ⟨by assumption, rfl⟩
  · rintro ⟨ha, h2⟩
    rw [h2]
    exact HeadExec.pick p ha

/-- A register value lies below its exponential capacity. -/
theorem regBound {k d n : ℕ} (R : HeadReg k d) (p : HeadPos k n) :
    headRegValue R p < headCap n d := by
  have h := (finFunctionFinEquiv (fun j : Fin d => p (R j))).isLt
  rw [finFunctionFinEquiv_apply] at h
  exact h

/-- Equal register values give equal physical digits. -/
theorem regInject {k d n : ℕ} (R : HeadReg k d) (p q : HeadPos k n)
    (h : headRegValue R p = headRegValue R q) :
    ∀ j, p (R j) = q (R j) := by
  have he : finFunctionFinEquiv (fun j : Fin d => p (R j)) =
      finFunctionFinEquiv (fun j : Fin d => q (R j)) := by
    apply Fin.ext
    rw [finFunctionFinEquiv_apply, finFunctionFinEquiv_apply]
    exact h
  have hf := finFunctionFinEquiv.injective he
  intro j
  exact congrFun hf j

/-- A frame outside a register preserves its numerical value. -/
theorem regFrame {k d n : ℕ} (R : HeadReg k d) {U : Set (Fin k)}
    {p q : HeadPos k n} (hf : HeadFrame U p q)
    (hR : ∀ j, R j ∉ U) : headRegValue R q = headRegValue R p := by
  unfold headRegValue
  apply Finset.sum_congr rfl
  intro j _
  rw [hf (R j) (hR j)]

private theorem apartMem {k d : ℕ} (L : HeadStackLayout k d)
    {A B : HeadStackRegister} (h : A ≠ B) (j : Fin d) :
    L.reg A j ∉ headRegHeads (L.reg B) := by
  rintro ⟨i, hi⟩
  exact L.apart A B h j i hi.symm

private theorem inputMem {k d : ℕ} (L : HeadStackLayout k d)
    (A : HeadStackRegister) : L.input ∉ headRegHeads (L.reg A) := by
  rintro ⟨i, hi⟩
  exact L.input_apart A i hi.symm

private theorem pairRegFrame {k d n : ℕ} (L : HeadStackLayout k d)
    {A B S : HeadStackRegister} {p q : HeadPos k n}
    (hf : HeadFrame (headRegHeads (L.reg A) ∪ headRegHeads (L.reg B)) p q)
    (ha : S ≠ A) (hb : S ≠ B) :
    headRegValue (L.reg S) q = headRegValue (L.reg S) p :=
  regFrame (L.reg S) hf (fun j hj =>
    hj.elim (apartMem L ha j) (apartMem L hb j))

private theorem pairInputFrame {k d n : ℕ} (L : HeadStackLayout k d)
    {A B : HeadStackRegister} {p q : HeadPos k n}
    (hf : HeadFrame (headRegHeads (L.reg A) ∪ headRegHeads (L.reg B)) p q) :
    q L.input = p L.input :=
  hf L.input (fun h => h.elim (inputMem L A) (inputMem L B))

/-- Coverage and uniqueness of radix digits determine the entire
physical head tuple from the represented configuration. -/
theorem repUnique {M : Logspace.Machine} {k d g s : ℕ}
    (C : HeadAlphabetCode M g) (L : HeadStackLayout k d)
    (w : List Bool) (z : M.Config) {r v : HeadReady M}
    {p q : HeadPos k w.length}
    (hp : HeadStackRep C L s w z r p) (hq : HeadStackRep C L s w z v q) :
    r = v ∧ p = q := by
  obtain ⟨_, _, _, hr, hi, hw, hl, hh, ht⟩ := hp
  obtain ⟨_, _, _, hv, ji, jw, jl, jh, jt⟩ := hq
  refine ⟨hr.trans hv.symm, ?_⟩
  have he (A : HeadStackRegister) :
      headRegValue (L.reg A) p = headRegValue (L.reg A) q := by
    cases A with
    | work => exact hw.trans jw.symm
    | leftStack => exact hl.trans jl.symm
    | rightStack => exact hh.trans jh.symm
    | temp => exact ht.trans jt.symm
  funext i
  rcases L.covers i with hi' | ⟨A, j, hj⟩
  · subst i
    exact Fin.ext (hi.trans ji.symm)
  · rw [← hj]
    exact regInject (L.reg A) p q (he A) j

/-- Extract the seven arithmetic routines using the layout's
separation proofs. -/
theorem routines {k d g : ℕ} (L : HeadStackLayout k d) (hg : 2 ≤ g)
    (hd : HeadDigitOpsStatement) (hs : HeadStackOpsStatement) :
    ∃ O : HeadStackOps k g, HeadStackRoutineSpec L O := by
  obtain ⟨inc, dec, zero, _, _, hi, hj, hz, _, _⟩ := hd k d (L.reg .work)
  obtain ⟨pl, ql, hpl, hql⟩ :=
    hs k d g (L.reg .leftStack) (L.reg .temp) hg
      (L.apart .leftStack .temp (by decide))
  obtain ⟨pr, qr, hpr, hqr⟩ :=
    hs k d g (L.reg .rightStack) (L.reg .temp) hg
      (L.apart .rightStack .temp (by decide))
  exact ⟨⟨inc, dec, zero, pl, pr, ql, qr⟩, hi, hj, hz, hpl, hpr, hql, hqr⟩

/-- Numerical effect of pushing on A and popping on B. -/
structure Exchange {k d n g : ℕ} (L : HeadStackLayout k d)
    (A B : HeadStackRegister) (a b : Fin g) (p q : HeadPos k n) : Prop where
  pushed : headRegValue (L.reg A) q = g * headRegValue (L.reg A) p + a.val
  popped : headRegValue (L.reg B) q = headRegValue (L.reg B) p / g
  digit : b.val = headRegValue (L.reg B) p % g
  emptyTemp : headRegValue (L.reg .temp) q = 0
  work : headRegValue (L.reg .work) q = headRegValue (L.reg .work) p
  input : q L.input = p L.input

private theorem exchangeContract {k d g : ℕ} (L : HeadStackLayout k d)
    (A B : HeadStackRegister) (hab : A ≠ B)
    (hat : A ≠ .temp) (hbt : B ≠ .temp)
    (haw : A ≠ .work) (hbw : B ≠ .work)
    (a : Fin g) (P : HeadProg k Unit) (Q : HeadProg k (Fin g))
    (hp : HeadPushSpec (L.reg A) (L.reg .temp) a P)
    (hq : HeadPopSpec (L.reg B) (L.reg .temp) Q)
    (w : List Bool) (p : HeadPos k w.length)
    (ht : headRegValue (L.reg .temp) p = 0)
    (hc : g * headRegValue (L.reg A) p + a.val < headCap w.length d) :
    (∃ u b v, HeadExec w P p () u ∧ HeadExec w Q u b v) ∧
      ∀ u b v, HeadExec w P p () u → HeadExec w Q u b v →
        Exchange L A B a b p v := by
  have hP := hp.2.2.2 w p ⟨ht, hc⟩
  constructor
  · obtain ⟨r, u, hu⟩ := hP.1
    cases r
    have h := (hP.2 () u).mp hu
    obtain ⟨b, v, hv⟩ := (hq.2.2.2 w u h.2.2).1
    exact ⟨u, b, v, hu, hv⟩
  · intro u b v hu hv
    obtain ⟨huf, hua, hut⟩ := (hP.2 () u).mp hu
    obtain ⟨hvf, hvb, hbd, hvt⟩ := ((hq.2.2.2 w u hut).2 b v).mp hv
    have hbu := pairRegFrame L huf hab.symm hbt
    have hav := pairRegFrame L hvf hab hat
    have hwu := pairRegFrame L huf haw.symm (by decide : .work ≠ HeadStackRegister.temp)
    have hwv := pairRegFrame L hvf hbw.symm (by decide : .work ≠ HeadStackRegister.temp)
    refine ⟨hav.trans hua, ?_, ?_, hvt, hwv.trans hwu,
      (pairInputFrame L hvf).trans (pairInputFrame L huf)⟩
    · exact hvb.trans (congrArg (fun x : ℕ => x / g) hbu)
    · exact hbd.trans (congrArg (fun x : ℕ => x % g) hbu)

def counterProg {k g : ℕ} (O : HeadStackOps k g) (up : Bool) : HeadProg k Bool :=
  if up then O.incWork else O.decWork

def counterValue (up : Bool) (x : ℕ) : ℕ :=
  if up then x + 1 else x - 1

def CounterGuard (up : Bool) (x A : ℕ) : Prop :=
  if up then x + 1 < A else 0 < x

private theorem counterContract {k d g : ℕ} (L : HeadStackLayout k d)
    (O : HeadStackOps k g) (hO : HeadStackRoutineSpec L O) (up : Bool)
    (w : List Bool) (p : HeadPos k w.length)
    (hg : CounterGuard up (headRegValue (L.reg .work) p) (headCap w.length d)) :
    (∃ q, HeadExec w (counterProg O up) p false q) ∧
      ∀ f q, HeadExec w (counterProg O up) p f q →
        f = false ∧ HeadFrame (headRegHeads (L.reg .work)) p q ∧
        headRegValue (L.reg .work) q =
          counterValue up (headRegValue (L.reg .work) p) := by
  cases up with
  | false =>
      change 0 < headRegValue (L.reg .work) p at hg
      have hb := regBound (L.reg .work) p
      have hm : (headRegValue (L.reg .work) p + (headCap w.length d - 1)) %
          headCap w.length d = headRegValue (L.reg .work) p - 1 := by
        have he : headRegValue (L.reg .work) p + (headCap w.length d - 1) =
            (headRegValue (L.reg .work) p - 1) + headCap w.length d := by omega
        rw [he, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      have hD := hO.2.1.2 w p trivial
      have hpost : ∀ f q, HeadExec w O.decWork p f q →
          f = false ∧ HeadFrame (headRegHeads (L.reg .work)) p q ∧
          headRegValue (L.reg .work) q = headRegValue (L.reg .work) p - 1 := by
        intro f q h
        obtain ⟨hf, he, hv⟩ := (hD.2 f q).mp h
        have hn : headRegValue (L.reg .work) p ≠ 0 := by omega
        have hflag : decide (headRegValue (L.reg .work) p = 0) = false := by
          simp [hn]
        exact ⟨he.trans hflag, hf, hv.trans hm⟩
      obtain ⟨f, q, h⟩ := hD.1
      have he := (hpost f q h).1
      subst f
      exact ⟨⟨q, h⟩, hpost⟩
  | true =>
      change headRegValue (L.reg .work) p + 1 < headCap w.length d at hg
      have hI := hO.1.2 w p trivial
      have hpost : ∀ f q, HeadExec w O.incWork p f q →
          f = false ∧ HeadFrame (headRegHeads (L.reg .work)) p q ∧
          headRegValue (L.reg .work) q = headRegValue (L.reg .work) p + 1 := by
        intro f q h
        obtain ⟨hf, he, hv⟩ := (hI.2 f q).mp h
        have hflag : decide (headRegValue (L.reg .work) p + 1 =
            headCap w.length d) = false := by simp [ne_of_lt hg]
        exact ⟨he.trans hflag, hf, hv.trans (Nat.mod_eq_of_lt hg)⟩
      obtain ⟨f, q, h⟩ := hI.1
      have he := (hpost f q h).1
      subst f
      exact ⟨⟨q, h⟩, hpost⟩

/-- Syntax of either moving branch of headWorkRound. -/
def turnProg {M : Logspace.Machine} {k g : ℕ}
    (C : HeadAlphabetCode M g) (P : HeadProg k Unit) (Q : HeadProg k (Fin g))
    (V : HeadProg k Bool) (q : M.Q) : HeadProg k (HeadRoundResult M) :=
  headSeq P (headBind Q (fun b =>
    headBind V (fun f =>
      if f then .fail else .ret (.inl (q, C.decode b)))))

/-- Stack and counter values after a moving branch. -/
def TurnPost {M : Logspace.Machine} {k d g n : ℕ}
    (C : HeadAlphabetCode M g) (L : HeadStackLayout k d)
    (A B : HeadStackRegister) (a : Fin g) (up : Bool) (state : M.Q)
    (p : HeadPos k n) (o : HeadRoundResult M) (q : HeadPos k n) : Prop :=
  ∃ b : Fin g, o = .inl (state, C.decode b) ∧
    headRegValue (L.reg A) q = g * headRegValue (L.reg A) p + a.val ∧
    headRegValue (L.reg B) q = headRegValue (L.reg B) p / g ∧
    b.val = headRegValue (L.reg B) p % g ∧
    headRegValue (L.reg .temp) q = 0 ∧
    headRegValue (L.reg .work) q = counterValue up (headRegValue (L.reg .work) p) ∧
    q L.input = p L.input

/-- The moving branch succeeds on its arithmetic preconditions;
every successful evaluation has the required numerical effect. -/
theorem turnContract {M : Logspace.Machine} {k d g : ℕ}
    (C : HeadAlphabetCode M g) (L : HeadStackLayout k d)
    (O : HeadStackOps k g) (hO : HeadStackRoutineSpec L O)
    (A B : HeadStackRegister) (hab : A ≠ B)
    (hat : A ≠ .temp) (hbt : B ≠ .temp)
    (haw : A ≠ .work) (hbw : B ≠ .work)
    (a : Fin g) (P : HeadProg k Unit) (Q : HeadProg k (Fin g))
    (hp : HeadPushSpec (L.reg A) (L.reg .temp) a P)
    (hq : HeadPopSpec (L.reg B) (L.reg .temp) Q)
    (up : Bool) (state : M.Q) (w : List Bool) (p : HeadPos k w.length)
    (ht : headRegValue (L.reg .temp) p = 0)
    (hc : g * headRegValue (L.reg A) p + a.val < headCap w.length d)
    (hg : CounterGuard up (headRegValue (L.reg .work) p) (headCap w.length d)) :
    (∃ o q, HeadExec w (turnProg C P Q (counterProg O up) state) p o q) ∧
      ∀ o q, HeadExec w (turnProg C P Q (counterProg O up) state) p o q →
        TurnPost C L A B a up state p o q := by
  have hE := exchangeContract L A B hab hat hbt haw hbw a P Q hp hq w p ht hc
  constructor
  · obtain ⟨u, b, v, hu, hv⟩ := hE.1
    have he := hE.2 u b v hu hv
    have hg' : CounterGuard up (headRegValue (L.reg .work) v) (headCap w.length d) := by
      rw [he.work]
      exact hg
    obtain ⟨q, hq'⟩ := (counterContract L O hO up w v hg').1
    refine ⟨.inl (state, C.decode b), q, ?_⟩
    unfold turnProg
    apply (execSeq _ _ w p q _).mpr
    refine ⟨u, hu, ?_⟩
    change HeadExec w (.bind _ Q _) u _ q
    apply (execBind _ _ _ w u q _).mpr
    refine ⟨b, v, hv, ?_⟩
    change HeadExec w (.bind _ (counterProg O up) _) v _ q
    apply (execBind _ _ _ w v q _).mpr
    exact ⟨false, q, hq', HeadExec.ret _ _⟩
  · intro o q h
    unfold turnProg at h
    obtain ⟨u, hu, hr⟩ := (execSeq _ _ w p q o).mp h
    obtain ⟨b, v, hv, hr⟩ := (execBind _ _ _ w u q o).mp hr
    obtain ⟨f, y, hy, hr⟩ := (execBind _ _ _ w v q o).mp hr
    have he := hE.2 u b v hu hv
    have hg' : CounterGuard up (headRegValue (L.reg .work) v) (headCap w.length d) := by
      rw [he.work]
      exact hg
    obtain ⟨hf, hframe, hval⟩ := (counterContract L O hO up w v hg').2 f y hy
    subst f
    change HeadExec w (.ret (.inl (state, C.decode b))) y o q at hr
    obtain ⟨ho, hqy⟩ := (execRet w y q _ o).mp hr
    subst q
    refine ⟨b, ho, ?_, ?_, he.digit, ?_, ?_, ?_⟩
    · exact (regFrame (L.reg A) hframe (apartMem L haw)).trans he.pushed
    · exact (regFrame (L.reg B) hframe (apartMem L hbw)).trans he.popped
    · exact (regFrame (L.reg .temp) hframe
        (apartMem L (by decide : .temp ≠ HeadStackRegister.work))).trans he.emptyTemp
    · rw [hval, he.work]
    · exact (hframe L.input (inputMem L .work)).trans he.input

/-- The zero test is stationary, also when guarding a continuation. -/
theorem zeroBind {k d g : ℕ} {ρ : Type} (L : HeadStackLayout k d)
    (O : HeadStackOps k g) (hO : HeadStackRoutineSpec L O)
    (K : Bool → HeadProg k ρ) (w : List Bool) (p q : HeadPos k w.length) (o : ρ) :
    HeadExec w (headBind O.zeroWork K) p o q ↔
      HeadExec w (K (decide (headRegValue (L.reg .work) p = 0))) p o q := by
  have hZ := hO.2.2.1.2 w p trivial
  change HeadExec w (.bind _ O.zeroWork K) p o q ↔ _
  rw [execBind]
  constructor
  · rintro ⟨f, u, hu, hr⟩
    obtain ⟨he, hf⟩ := (hZ.2 f u).mp hu
    subst u
    subst f
    exact hr
  · intro h
    exact ⟨_, p, (hZ.2 _ p).mpr ⟨rfl, rfl⟩, h⟩

/-- Execute the input movement directly after the stationary read
already present in headRound. -/
theorem inputAct {k : ℕ} (i : Fin k) (m : Logspace.Move)
    (h : HeadInputMoveSpec i m (headInputMove i m))
    (w : List Bool) (p q : HeadPos k w.length) :
    HeadExec w (.act (headMoveAt i (headClippedDir m
      (headMarkInput (HolzerRead w (p i)))))) p () q ↔
      HeadFrame ({i} : Set (Fin k)) p q ∧
        (q i).val = min (m.apply (p i).val) (w.length + 1) := by
  have he := execReadBind i (fun a => .act (headMoveAt i (headClippedDir m a))) w p q ()
  change HeadExec w (headInputMove i m) p () q ↔ _ at he
  exact he.symm.trans ((h.2 w p trivial).2 () q)


end Agafonov.Holzer.HeadRoundProof
