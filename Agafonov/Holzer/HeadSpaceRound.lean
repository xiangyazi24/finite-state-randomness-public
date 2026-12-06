module
public import Agafonov.Holzer.HeadSpaceRoundRegisters
public import Mathlib.Data.Fintype.Prod
@[expose] public section

/-!
# One round of the reverse space simulation

Holzer, TCS 286 (2002), Theorem 6 (Hartmanis), reverse half.
The only choice is an action of the source table. A successful
moving branch consists of a push, a pop and a bounded counter
increment or decrement. The zero boundary uses a stationary write.
-/

namespace Agafonov.Holzer

open HeadRoundProof

/-- Pure work-tape identities for a legal reachable source action.
The caller supplies the source and successor support bounds.
The digit exposed by a pop is the code of the successor work symbol. -/
def HeadStackActionStatement : Prop :=
  ∀ (M : Logspace.Machine) (g s : ℕ) (C : HeadAlphabetCode M g)
    (w : List Bool) (t : ℕ) (z : M.Config) (a : Logspace.Action M.Γ M.Q),
    M.Run w t z → z.workHead < s →
    (∀ i : ℕ, s ≤ i → z.tape i = M.blank) →
    (M.execute w z a).workHead < s →
    a ∈ M.transition z.state (Logspace.readInput w z.inputHead) (z.tape z.workHead) →
    let y := M.execute w z a
    match a.workMove with
    | .stay =>
        headLeftValue C y = headLeftValue C z ∧
        headRightValue C s y = headRightValue C s z ∧
        y.tape y.workHead = a.write
    | .right =>
        headLeftValue C y = g * headLeftValue C z + (C.encode a.write).val ∧
        headRightValue C s y = headRightValue C s z / g ∧
        (C.encode (y.tape y.workHead)).val = headRightValue C s z % g
    | .left =>
        if z.workHead = 0 then
          headLeftValue C y = headLeftValue C z ∧
          headRightValue C s y = headRightValue C s z ∧
          y.tape y.workHead = a.write
        else
          headRightValue C s y = g * headRightValue C s z + (C.encode a.write).val ∧
          headLeftValue C y = headLeftValue C z / g ∧
          (C.encode (y.tape y.workHead)).val = headLeftValue C z % g

/-- The marked input conventions agree at every bounded position. -/
def HeadInputReadStatement : Prop :=
  ∀ (w : List Bool) (p : Fin (w.length + 2)),
    headMarkInput (HolzerRead w p) = Logspace.readInput w p.val

@[reducible] private def roundActionType (M : Logspace.Machine) :
    Fintype (Logspace.Action M.Γ M.Q) :=
  Fintype.ofEquiv (M.Q × M.Γ × Logspace.Move × Logspace.Move)
    { toFun := fun p => ⟨p.1, p.2.1, p.2.2.1, p.2.2.2⟩
      invFun := fun a => (a.state, a.write, a.inputMove, a.workMove)
      left_inv := by rintro ⟨q, a, i, m⟩; rfl
      right_inv := by intro a; cases a; rfl }

private theorem turnDet {M : Logspace.Machine} {k g : ℕ}
    (C : HeadAlphabetCode M g) (P : HeadProg k Unit) (Q : HeadProg k (Fin g))
    (V : HeadProg k Bool) (q : M.Q)
    (hp : HeadDet P) (hq : HeadDet Q) (hv : HeadDet V) :
    HeadDet (turnProg C P Q V q) := by
  unfold turnProg headSeq headBind
  apply HeadDet.bind hp
  intro _
  apply HeadDet.bind hq
  intro b
  apply HeadDet.bind hv
  intro f
  cases f with
  | false => exact HeadDet.ret (Sum.inl (q, C.decode b))
  | true => exact HeadDet.fail

private theorem workDet {M : Logspace.Machine} {k d g : ℕ}
    (C : HeadAlphabetCode M g) (L : HeadStackLayout k d)
    (O : HeadStackOps k g) (hO : HeadStackRoutineSpec L O)
    (a : Logspace.Action M.Γ M.Q) : HeadDet (headWorkRound C O a) := by
  obtain ⟨hi, hd, hz, hpl, hpr, hql, hqr⟩ := hO
  cases hm : a.workMove with
  | stay =>
      simp only [headWorkRound, hm]
      exact HeadDet.ret _
  | right =>
      simp only [headWorkRound, hm]
      exact turnDet C _ _ _ a.state (hpl _).2.2.1 hqr.2.2.1 hi.1
  | left =>
      simp only [headWorkRound, hm]
      apply HeadDet.bind hz.1
      intro b
      cases b with
      | true => exact HeadDet.ret _
      | false => exact turnDet C _ _ _ a.state (hpr _).2.2.1 hql.2.2.1 hd.1

private theorem roundDet {M : Logspace.Machine} {k d g : ℕ}
    (C : HeadAlphabetCode M g) (L : HeadStackLayout k d)
    (O : HeadStackOps k g) (hO : HeadStackRoutineSpec L O)
    (F : Fintype (Logspace.Action M.Γ M.Q)) (hd : M.Deterministic)
    (r : HeadReady M) : HeadDet (headRound C L O F r) := by
  classical
  unfold headRound
  apply HeadDet.bind (HeadDet.read L.input)
  intro a
  dsimp only
  split
  · exact HeadDet.ret _
  · apply HeadDet.bind (HeadDet.pick _ (hd r.1 a r.2))
    intro u
    apply HeadDet.bind (HeadDet.act _)
    intro _
    exact workDet C L O hO u

private theorem terminalTable (M : Logspace.Machine) (w : List Bool)
    (z : M.Config) :
    M.Terminal w z ↔
      M.transition z.state (Logspace.readInput w z.inputHead) (z.tape z.workHead) = ∅ := by
  constructor
  · intro ht
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro a ha
    exact ht (M.execute w z a) ⟨a, ha, rfl⟩
  · intro ht y hy
    obtain ⟨a, ha, _⟩ := hy
    rw [ht] at ha
    exact Finset.notMem_empty a ha

private theorem roundDispatch {M : Logspace.Machine} {k d g : ℕ}
    (C : HeadAlphabetCode M g) (L : HeadStackLayout k d)
    (O : HeadStackOps k g) (F : Fintype (Logspace.Action M.Γ M.Q))
    (r : HeadReady M) (w : List Bool) (p q : HeadPos k w.length)
    (o : HeadRoundResult M) (a : Logspace.InputSymbol)
    (ha : headMarkInput (HolzerRead w (p L.input)) = a) :
    HeadExec w (headRound C L O F r) p o q ↔
      (M.transition r.1 a r.2 = ∅ ∧ o = .inr (M.accept r.1) ∧ q = p) ∨
      (∃ u ∈ M.transition r.1 a r.2, ∃ v,
        HeadExec w (.act (headMoveAt L.input (headClippedDir u.inputMove a))) p () v ∧
        HeadExec w (headWorkRound C O u) v o q) := by
  classical
  unfold headRound
  rw [execReadBind, ha]
  by_cases hs : M.transition r.1 a r.2 = ∅
  · rw [ite_eq_left hs, execRet]
    constructor
    · intro h
      exact Or.inl ⟨hs, h.1, h.2⟩
    · rintro (⟨_, ho, hq⟩ | ⟨u, hu, _, _, _⟩)
      · exact ⟨ho, hq⟩
      · rw [hs] at hu
        exact (Finset.notMem_empty u hu).elim
  · rw [ite_eq_right hs, execBind]
    constructor
    · rintro ⟨u, v, hp, hr⟩
      obtain ⟨hu, he⟩ := (execPick w _ p v u).mp hp
      subst v
      obtain ⟨y, hy, hwork⟩ := (execSeq _ _ w p q o).mp hr
      exact Or.inr ⟨u, hu, y, hy, hwork⟩
    · rintro (⟨he, _, _⟩ | ⟨u, hu, v, hv, hwork⟩)
      · exact (hs he).elim
      · exact ⟨u, p, HeadExec.pick p hu, (execSeq _ _ w p q o).mpr ⟨v, hv, hwork⟩⟩

private def RoundRegs {M : Logspace.Machine} {k d g s n : ℕ}
    (C : HeadAlphabetCode M g) (L : HeadStackLayout k d)
    (z : M.Config) (p : HeadPos k n) : Prop :=
  headRegValue (L.reg .work) p = z.workHead ∧
  headRegValue (L.reg .leftStack) p = headLeftValue C z ∧
  headRegValue (L.reg .rightStack) p = headRightValue C s z ∧
  headRegValue (L.reg .temp) p = 0

private def RoundSupport (M : Logspace.Machine) (s : ℕ) (w : List Bool)
    (z : M.Config) : Prop :=
  z.inputHead < w.length + 2 ∧ z.workHead < s ∧
    ∀ i : ℕ, s ≤ i → z.tape i = M.blank

private theorem inputRegs {M : Logspace.Machine} {k d g s : ℕ}
    (C : HeadAlphabetCode M g) (L : HeadStackLayout k d)
    (w : List Bool) (z : M.Config) (r : HeadReady M)
    (p q : HeadPos k w.length) (hp : HeadStackRep C L s w z r p)
    (hf : HeadFrame ({L.input} : Set (Fin k)) p q) :
    RoundRegs (s := s) C L z q := by
  obtain ⟨_, _, _, _, _, hw, hl, hr, ht⟩ := hp
  have he (A : HeadStackRegister) :
      headRegValue (L.reg A) q = headRegValue (L.reg A) p := by
    apply regFrame (L.reg A) hf
    intro j h
    change L.reg A j = L.input at h
    exact L.input_apart A j h.symm
  exact ⟨(he .work).trans hw, (he .leftStack).trans hl,
    (he .rightStack).trans hr, (he .temp).trans ht⟩

private theorem stationaryResult {M : Logspace.Machine} {k d g s : ℕ}
    (C : HeadAlphabetCode M g) (L : HeadStackLayout k d)
    (w : List Bool) (z : M.Config) (a : Logspace.Action M.Γ M.Q)
    (p : HeadPos k w.length)
    (hp : RoundRegs (s := s) C L z p)
    (hi : (p L.input).val = (M.execute w z a).inputHead)
    (hs : RoundSupport M s w (M.execute w z a))
    (hw : (M.execute w z a).workHead = z.workHead)
    (hl : headLeftValue C (M.execute w z a) = headLeftValue C z)
    (hr : headRightValue C s (M.execute w z a) = headRightValue C s z)
    (hb : (M.execute w z a).tape (M.execute w z a).workHead = a.write) :
    HeadStackRep C L s w (M.execute w z a) (a.state, a.write) p :=
  ⟨hs.1, hs.2.1, hs.2.2, congrArg (fun b => (a.state, b)) hb.symm,
    hi, hp.1.trans hw.symm, hp.2.1.trans hl.symm,
    hp.2.2.1.trans hr.symm, hp.2.2.2⟩

private theorem retWorkResult {M : Logspace.Machine} {k d g s : ℕ}
    (C : HeadAlphabetCode M g) (L : HeadStackLayout k d)
    (w : List Bool) (y : M.Config) (p : HeadPos k w.length) (r : HeadReady M)
    (hr : HeadStackRep C L s w y r p) :
    (∃ (o : HeadRoundResult M) (q : HeadPos k w.length),
      HeadExec w (.ret (.inl r)) p o q) ∧
    ∀ (o : HeadRoundResult M) q, HeadExec w (.ret (.inl r)) p o q →
      ∃ r', o = .inl r' ∧ HeadStackRep C L s w y r' q := by
  refine ⟨⟨.inl r, p, HeadExec.ret _ _⟩, ?_⟩
  intro o q h
  obtain ⟨he, hq⟩ := (execRet w p q _ o).mp h
  subst o
  subst q
  exact ⟨r, rfl, hr⟩

private theorem decodeDigit {M : Logspace.Machine} {g : ℕ}
    (C : HeadAlphabetCode M g) (b : Fin g) (a : M.Γ)
    (h : b.val = (C.encode a).val) : C.decode b = a := by
  have he : b = C.encode a := Fin.ext h
  rw [he, C.decode_encode]

private theorem rightWork {M : Logspace.Machine} {k d g s : ℕ}
    (C : HeadAlphabetCode M g) (L : HeadStackLayout k d)
    (O : HeadStackOps k g) (hO : HeadStackRoutineSpec L O)
    (w : List Bool) (z : M.Config) (a : Logspace.Action M.Γ M.Q)
    (p : HeadPos k w.length)
    (hp : RoundRegs (s := s) C L z p)
    (hi : (p L.input).val = (M.execute w z a).inputHead)
    (hs : RoundSupport M s w (M.execute w z a))
    (hw : (M.execute w z a).workHead = z.workHead + 1)
    (hcw : (M.execute w z a).workHead < headCap w.length d)
    (hcl : headLeftValue C (M.execute w z a) < headCap w.length d)
    (hl : headLeftValue C (M.execute w z a) =
      g * headLeftValue C z + (C.encode a.write).val)
    (hr : headRightValue C s (M.execute w z a) = headRightValue C s z / g)
    (hb : (C.encode ((M.execute w z a).tape (M.execute w z a).workHead)).val =
      headRightValue C s z % g) :
    let P := turnProg C (O.pushLeft (C.encode a.write)) O.popRight O.incWork a.state
    (∃ o q, HeadExec w P p o q) ∧
    ∀ o q, HeadExec w P p o q →
      ∃ r', o = .inl r' ∧ HeadStackRep C L s w (M.execute w z a) r' q := by
  have hpush : g * headRegValue (L.reg .leftStack) p + (C.encode a.write).val <
      headCap w.length d := by
    rw [hp.2.1, ← hl]
    exact hcl
  have hguard : CounterGuard true (headRegValue (L.reg .work) p) (headCap w.length d) := by
    change headRegValue (L.reg .work) p + 1 < headCap w.length d
    rw [hp.1, ← hw]
    exact hcw
  have hT := turnContract C L O hO .leftStack .rightStack
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (C.encode a.write) (O.pushLeft (C.encode a.write)) O.popRight
    (hO.2.2.2.1 _) hO.2.2.2.2.2.2 true a.state w p hp.2.2.2 hpush hguard
  refine ⟨hT.1, ?_⟩
  intro o q h
  obtain ⟨b, ho, hleft, hright, hbit, htemp, hwork, hin⟩ := hT.2 o q h
  have hdecode : C.decode b = (M.execute w z a).tape (M.execute w z a).workHead :=
    decodeDigit C b _ (hbit.trans ((congrArg (fun x : ℕ => x % g) hp.2.2.1).trans hb.symm))
  have hwork' : headRegValue (L.reg .work) q = (M.execute w z a).workHead := by
    change headRegValue (L.reg .work) q = headRegValue (L.reg .work) p + 1 at hwork
    rw [hwork, hp.1, hw]
  refine ⟨(a.state, C.decode b), ho, hs.1, hs.2.1, hs.2.2,
    congrArg (fun x => (a.state, x)) hdecode, ?_, hwork', ?_, ?_, htemp⟩
  · exact (congrArg Fin.val hin).trans hi
  · rw [hleft, hp.2.1, hl]
  · rw [hright, hp.2.2.1, hr]

private theorem leftWork {M : Logspace.Machine} {k d g s : ℕ}
    (C : HeadAlphabetCode M g) (L : HeadStackLayout k d)
    (O : HeadStackOps k g) (hO : HeadStackRoutineSpec L O)
    (w : List Bool) (z : M.Config) (a : Logspace.Action M.Γ M.Q)
    (p : HeadPos k w.length)
    (hp : RoundRegs (s := s) C L z p)
    (hi : (p L.input).val = (M.execute w z a).inputHead)
    (hs : RoundSupport M s w (M.execute w z a))
    (hz : 0 < z.workHead)
    (hw : (M.execute w z a).workHead = z.workHead - 1)
    (hcr : headRightValue C s (M.execute w z a) < headCap w.length d)
    (hr : headRightValue C s (M.execute w z a) =
      g * headRightValue C s z + (C.encode a.write).val)
    (hl : headLeftValue C (M.execute w z a) = headLeftValue C z / g)
    (hb : (C.encode ((M.execute w z a).tape (M.execute w z a).workHead)).val =
      headLeftValue C z % g) :
    let P := turnProg C (O.pushRight (C.encode a.write)) O.popLeft O.decWork a.state
    (∃ o q, HeadExec w P p o q) ∧
    ∀ o q, HeadExec w P p o q →
      ∃ r', o = .inl r' ∧ HeadStackRep C L s w (M.execute w z a) r' q := by
  have hpush : g * headRegValue (L.reg .rightStack) p + (C.encode a.write).val <
      headCap w.length d := by
    rw [hp.2.2.1, ← hr]
    exact hcr
  have hguard : CounterGuard false (headRegValue (L.reg .work) p) (headCap w.length d) := by
    change 0 < headRegValue (L.reg .work) p
    rw [hp.1]
    exact hz
  have hT := turnContract C L O hO .rightStack .leftStack
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (C.encode a.write) (O.pushRight (C.encode a.write)) O.popLeft
    (hO.2.2.2.2.1 _) hO.2.2.2.2.2.1 false a.state w p hp.2.2.2 hpush hguard
  refine ⟨hT.1, ?_⟩
  intro o q h
  obtain ⟨b, ho, hright, hleft, hbit, htemp, hwork, hin⟩ := hT.2 o q h
  have hdecode : C.decode b = (M.execute w z a).tape (M.execute w z a).workHead :=
    decodeDigit C b _ (hbit.trans ((congrArg (fun x : ℕ => x % g) hp.2.1).trans hb.symm))
  have hwork' : headRegValue (L.reg .work) q = (M.execute w z a).workHead := by
    change headRegValue (L.reg .work) q = headRegValue (L.reg .work) p - 1 at hwork
    rw [hwork, hp.1, hw]
  refine ⟨(a.state, C.decode b), ho, hs.1, hs.2.1, hs.2.2,
    congrArg (fun x => (a.state, x)) hdecode, ?_, hwork', ?_, ?_, htemp⟩
  · exact (congrArg Fin.val hin).trans hi
  · rw [hleft, hp.2.1, hl]
  · rw [hright, hp.2.2.1, hr]

private theorem workCorrect {M : Logspace.Machine} {k d g s : ℕ}
    (C : HeadAlphabetCode M g) (L : HeadStackLayout k d)
    (O : HeadStackOps k g) (hO : HeadStackRoutineSpec L O)
    (hact : HeadStackActionStatement)
    (w : List Bool) (t : ℕ) (z : M.Config) (a : Logspace.Action M.Γ M.Q)
    (p : HeadPos k w.length) (hp : RoundRegs (s := s) C L z p)
    (hrun : M.Run w t z) (ha : a ∈ M.transition z.state
      (Logspace.readInput w z.inputHead) (z.tape z.workHead))
    (hz : z.workHead < s) (hblank : ∀ i : ℕ, s ≤ i → z.tape i = M.blank)
    (hi : (p L.input).val = (M.execute w z a).inputHead)
    (hs : RoundSupport M s w (M.execute w z a))
    (hy : ∃ q : HeadPos k w.length, HeadStackRep C L s w (M.execute w z a)
      ((M.execute w z a).state, (M.execute w z a).tape (M.execute w z a).workHead) q) :
    (∃ o q, HeadExec w (headWorkRound C O a) p o q) ∧
    ∀ o q, HeadExec w (headWorkRound C O a) p o q →
      ∃ r', o = .inl r' ∧ HeadStackRep C L s w (M.execute w z a) r' q := by
  obtain ⟨q, _, _, _, _, _, hqw, hql, hqr, _⟩ := hy
  have hcw := regBound (L.reg .work) q
  have hcl := regBound (L.reg .leftStack) q
  have hcr := regBound (L.reg .rightStack) q
  rw [hqw] at hcw
  rw [hql] at hcl
  rw [hqr] at hcr
  have h := hact M g s C w t z a hrun hz hblank hs.2.1 ha
  have hw : (M.execute w z a).workHead = a.workMove.apply z.workHead := rfl
  cases hm : a.workMove with
  | stay =>
      simp only [hm] at h
      simp only [hm, Logspace.Move.apply] at hw
      simp only [headWorkRound, hm]
      exact retWorkResult C L w _ p _
        (stationaryResult C L w z a p hp hi hs hw h.1 h.2.1 h.2.2)
  | right =>
      simp only [hm] at h
      simp only [hm, Logspace.Move.apply] at hw
      simp only [headWorkRound, hm]
      exact rightWork C L O hO w z a p hp hi hs hw hcw hcl h.1 h.2.1 h.2.2
  | left =>
      simp only [hm] at h
      simp only [hm, Logspace.Move.apply] at hw
      have he (o : HeadRoundResult M) (v : HeadPos k w.length) :
          HeadExec w (headWorkRound C O a) p o v ↔
            HeadExec w
              (if z.workHead = 0 then .ret (.inl (a.state, a.write))
               else turnProg C (O.pushRight (C.encode a.write)) O.popLeft O.decWork a.state)
              p o v := by
        simp only [headWorkRound, hm]
        rw [zeroBind L O hO, hp.1]
        by_cases hb : z.workHead = 0
        · simp [hb]
        · simp [hb, turnProg]
      by_cases hb : z.workHead = 0
      · rw [ite_eq_left hb] at h
        have hw' : (M.execute w z a).workHead = z.workHead := by omega
        have hret := retWorkResult C L w _ p _
          (stationaryResult C L w z a p hp hi hs hw' h.1 h.2.1 h.2.2)
        obtain ⟨o, v, hv⟩ := hret.1
        refine ⟨⟨o, v, (he o v).mpr ?_⟩, ?_⟩
        · rw [ite_eq_left hb]
          exact hv
        · intro r u hu
          have hh := (he r u).mp hu
          rw [ite_eq_left hb] at hh
          exact hret.2 r u hh
      · rw [ite_eq_right hb] at h
        have hturn := leftWork C L O hO w z a p hp hi hs (Nat.pos_of_ne_zero hb)
          hw hcr h.1 h.2.1 h.2.2
        obtain ⟨o, v, hv⟩ := hturn.1
        refine ⟨⟨o, v, (he o v).mpr ?_⟩, ?_⟩
        · rw [ite_eq_right hb]
          exact hv
        · intro r u hu
          have hh := (he r u).mp hu
          rw [ite_eq_right hb] at hh
          exact hturn.2 r u hh

private theorem actionCorrect {M : Logspace.Machine} {k g c : ℕ}
    (hc : 0 < c) (C : HeadAlphabetCode M g) (L : HeadStackLayout k (c*g+1))
    (O : HeadStackOps k g) (hO : HeadStackRoutineSpec L O)
    (hmove : ∀ (k : ℕ) (i : Fin k) (m : Logspace.Move),
      HeadInputMoveSpec i m (headInputMove i m))
    (hact : HeadStackActionStatement) (hsupp : HeadReachableSupportStatement)
    (hrep : HeadRepresentableStatement)
    (hspace : ∀ w : List Bool, M.UsesSpace w (c*Logspace.logBound w.length))
    (w : List Bool) (t : ℕ) (z : M.Config) (p : HeadPos k w.length)
    (hrun : M.Run w t z)
    (hp : HeadStackRep C L (c*Logspace.logBound w.length) w z
      (z.state, z.tape z.workHead) p)
    (hread : headMarkInput (HolzerRead w (p L.input)) = Logspace.readInput w z.inputHead)
    (a : Logspace.Action M.Γ M.Q)
    (ha : a ∈ M.transition z.state (Logspace.readInput w z.inputHead) (z.tape z.workHead)) :
    let A := (.act (headMoveAt L.input
      (headClippedDir a.inputMove (Logspace.readInput w z.inputHead))) : HeadProg k Unit)
    let W := headWorkRound C O a
    (∃ v o q, HeadExec w A p () v ∧ HeadExec w W v o q ∧
      ∃ r', o = .inl r' ∧ HeadStackRep C L (c*Logspace.logBound w.length)
        w (M.execute w z a) r' q) ∧
    ∀ v o q, HeadExec w A p () v → HeadExec w W v o q →
      ∃ r', o = .inl r' ∧ HeadStackRep C L (c*Logspace.logBound w.length)
        w (M.execute w z a) r' q := by
  have hy : M.Run w (t+1) (M.execute w z a) := .succ hrun ⟨a, ha, rfl⟩
  have hs := hsupp M c hspace w (t+1) (M.execute w z a) hy
  have hrepr := hrep M c g k hc C L hspace w (t+1) (M.execute w z a) hy
  have hI := hmove k L.input a.inputMove
  have hinput (v : HeadPos k w.length) :
      HeadExec w (.act (headMoveAt L.input
        (headClippedDir a.inputMove (Logspace.readInput w z.inputHead)))) p () v ↔
      HeadFrame ({L.input} : Set (Fin k)) p v ∧
        (v L.input).val = (M.execute w z a).inputHead := by
    have he := inputAct L.input a.inputMove hI w p v
    rw [hread, hp.2.2.2.2.1] at he
    exact he
  have hW (v : HeadPos k w.length)
      (hv : HeadExec w (.act (headMoveAt L.input
        (headClippedDir a.inputMove (Logspace.readInput w z.inputHead)))) p () v) :=
    workCorrect C L O hO hact w t z a v
      (inputRegs C L w z _ p v hp ((hinput v).mp hv).1)
      hrun ha hp.2.1 hp.2.2.1 ((hinput v).mp hv).2 hs hrepr
  constructor
  · obtain ⟨b, v, hv⟩ := (hI.2 w p trivial).1
    cases b
    have hpost := ((hI.2 w p trivial).2 () v).mp hv
    have hval : (v L.input).val = (M.execute w z a).inputHead := by
      have h := hpost.2
      rw [hp.2.2.2.2.1] at h
      exact h
    have hstep := (hinput v).mpr ⟨hpost.1, hval⟩
    obtain ⟨o, q, hq⟩ := (hW v hstep).1
    exact ⟨v, o, q, hstep, hq, (hW v hstep).2 o q hq⟩
  · intro v o q hv hq
    exact (hW v hv).2 o q hq

/-- Holzer, Theorem 6, reverse half: conditional on the independently
specified arithmetic, tape, support and representation suppliers,
the literal headRound satisfies the frozen pointwise round contract. -/
theorem headRound_of_ops :
    HeadDigitOpsStatement → HeadStackOpsStatement →
    (∀ (k : ℕ) (i : Fin k) (m : Logspace.Move),
      HeadInputMoveSpec i m (headInputMove i m)) →
    HeadStackActionStatement → HeadInputReadStatement →
    HeadReachableSupportStatement → HeadRepresentableStatement →
    HeadRoundStatement := by
  intro hd hstack hmove hact hread hsupp hrepr M c g k hc C L hspace
  obtain ⟨O, hO⟩ := routines L C.two_le hd hstack
  let F := roundActionType M
  refine ⟨headRound C L O F, ?_, ?_⟩
  · intro hdet r
    exact roundDet C L O hO F hdet r
  · intro w t z r p hrun hp o q
    have hr : r = (z.state, z.tape z.workHead) := hp.2.2.2.1
    subst r
    have hobs : headMarkInput (HolzerRead w (p L.input)) =
        Logspace.readInput w z.inputHead :=
      (hread w (p L.input)).trans (congrArg (Logspace.readInput w) hp.2.2.2.2.1)
    have hD := roundDispatch C L O F (z.state, z.tape z.workHead) w p q o
      (Logspace.readInput w z.inputHead) hobs
    have hA (a : Logspace.Action M.Γ M.Q) (ha : a ∈ M.transition z.state
        (Logspace.readInput w z.inputHead) (z.tape z.workHead)) :=
      actionCorrect hc C L O hO hmove hact hsupp hrepr hspace w t z p hrun hp hobs a ha
    cases o with
    | inl r =>
        constructor
        · intro he
          rcases hD.mp he with ⟨_, he, _⟩ | ⟨a, ha, v, hv, hwork⟩
          · cases he
          · obtain ⟨u, he, hu⟩ := (hA a ha).2 v (.inl r) q hv hwork
            have hru : r = u := Sum.inl.inj he
            subst u
            exact ⟨a, ha, hu⟩
        · rintro ⟨a, ha, hq⟩
          obtain ⟨v, o, y, hv, hy, u, ho, hu⟩ := (hA a ha).1
          obtain ⟨hur, hyq⟩ := repUnique C L w _ hu hq
          subst u
          subst y
          subst o
          exact hD.mpr (Or.inr ⟨a, ha, v, hv, hy⟩)
    | inr b =>
        constructor
        · intro he
          rcases hD.mp he with ⟨hs, hb, hq⟩ | ⟨a, ha, v, hv, hwork⟩
          · exact ⟨(terminalTable M w z).mpr hs, Sum.inr.inj hb, hq⟩
          · obtain ⟨u, hu, _⟩ := (hA a ha).2 v (.inr b) q hv hwork
            cases hu
        · rintro ⟨ht, hb, hq⟩
          exact hD.mpr (Or.inl ⟨(terminalTable M w z).mp ht, congrArg Sum.inr hb, hq⟩)


end Agafonov.Holzer
