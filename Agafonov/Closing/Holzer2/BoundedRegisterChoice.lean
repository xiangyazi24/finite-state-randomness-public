module
public import Agafonov.Holzer.UniformRegToIndexed
public import Agafonov.Holzer.UniformRegSearch
public import Agafonov.Holzer.HeadSpaceRoundRegisters
public import Agafonov.Closing.Holzer2.UnarySimulation
@[expose] public section

/-!
# Nondeterministic register choice below a stored bound

Immerman, *Nondeterministic Space Is Closed Under Complementation*,
Theorem 1. Choose a configuration index by making a stop-or-continue
decision at each value below a stored bound.
-/

namespace Agafonov.Closing.Holzer2

open Agafonov.Holzer

def registerChoiceStep {K m d : ℕ} (L : UniformRegLayout K d (m + 2))
    (dst limit : Fin m) (_ : Unit) : HeadProg K (Unit ⊕ Unit) :=
  headBind ((RCond.lt dst limit).compile L) fun ok =>
    if ok then headBind (.pick (Finset.univ : Finset Bool)) fun stop =>
      if stop then .ret (.inr ())
      else headSeq ((RCmd.inc dst).compile L) (.ret (.inl ()))
    else .fail

private theorem registerChoice_increment {K m d : ℕ} (L : UniformRegLayout K d (m + 2))
    {w : List Bool} (dst limit : Fin m) {a : Fin m → ℕ} {p : HeadPos K w.length}
    (hp : RInv L p a) (hlt : a dst < a limit) :
    TransferReturns w ((RCmd.inc dst).compile L) p
      (fun _ q => RInv L q (uniformRegWrite a dst (a dst + 1))) := by
  have hb := headRegValue_bound (L.reg (rI limit)) p
  rw [hp.1 limit] at hb
  exact transfer_of_sound L w (.inc dst) p hp
    (RRun.sound L w (.inc dst a (by omega)))

/-- A failed nondeterministic branch has no successful result. -/
theorem headExec_fail_false {K : ℕ} {ρ : Type} {w : List Bool} {p q : HeadPos K w.length}
    {r : ρ} (h : HeadExec w (.fail : HeadProg K ρ) p r q) : False := by
  cases h

private theorem registerChoiceStep_sound {K m d : ℕ} (L : UniformRegLayout K d (m + 2))
    {w : List Bool} (dst limit : Fin m) {a : Fin m → ℕ} {p q : HeadPos K w.length}
    (hp : RInv L p a) {out : Unit ⊕ Unit}
    (h : HeadExec w (registerChoiceStep L dst limit ()) p out q) :
    a dst < a limit ∧ match out with
      | .inr _ => q = p
      | .inl _ => RInv L q (uniformRegWrite a dst (a dst + 1)) := by
  unfold registerChoiceStep at h
  obtain ⟨ok, u, ht, h⟩ := (headExec_bind_iff _ _ _ _ _ _).mp h
  obtain ⟨hu, hok⟩ := (transfer_cond L w (.lt dst limit) hp).2 ok u ht
  subst u
  cases ok with
  | false =>
    simp only [Bool.false_eq_true, ite_false] at h
    exact (headExec_fail_false h).elim
  | true =>
    have hlt : a dst < a limit := hok.mp rfl
    refine ⟨hlt, ?_⟩
    simp only [ite_true] at h
    obtain ⟨b, v, hr, h⟩ := (headExec_bind_iff _ _ _ _ _ _).mp h
    have hv := ((HeadRoundProof.execPick w _ _ _ _).mp hr).2
    subst v
    cases b with
    | true =>
      simp only [ite_true] at h
      obtain ⟨rfl, rfl⟩ := (HeadRoundProof.execRet w _ _ _ _).mp h
      rfl
    | false =>
      simp only [Bool.false_eq_true, ite_false] at h
      obtain ⟨v, hx, hy⟩ := (headExec_seq_iff _ _ _ _ _ _).mp h
      obtain ⟨rfl, rfl⟩ := (HeadRoundProof.execRet w _ _ _ _).mp hy
      exact (registerChoice_increment L dst limit hp hlt).2 () _ hx

private theorem registerChoiceStep_done {K m d : ℕ} (L : UniformRegLayout K d (m + 2))
    {w : List Bool} (dst limit : Fin m) {a : Fin m → ℕ} {p : HeadPos K w.length}
    (hp : RInv L p a) (hlt : a dst < a limit) :
    HeadExec w (registerChoiceStep L dst limit ()) p (.inr ()) p := by
  have hb := transfer_cond L w (.lt dst limit) hp
  obtain ⟨ok, u, hu⟩ := hb.1
  obtain ⟨huEq, ho⟩ := hb.2 ok u hu
  subst u
  have he : ok = true := ho.mpr hlt
  subst ok
  unfold registerChoiceStep
  rw [headExec_bind_iff]
  refine ⟨true, p, hu, ?_⟩
  rw [ite_eq_left rfl, headExec_bind_iff]
  refine ⟨true, p, .pick p (Finset.mem_univ true), ?_⟩
  rw [ite_eq_left rfl]
  exact .ret (Sum.inr () : Unit ⊕ Unit) p

private theorem registerChoiceStep_more {K m d : ℕ} (L : UniformRegLayout K d (m + 2))
    {w : List Bool} (dst limit : Fin m) {a : Fin m → ℕ} {p : HeadPos K w.length}
    (hp : RInv L p a) (hlt : a dst < a limit) :
    ∃ q, HeadExec w (registerChoiceStep L dst limit ()) p (.inl ()) q ∧
      RInv L q (uniformRegWrite a dst (a dst + 1)) := by
  have hb := transfer_cond L w (.lt dst limit) hp
  obtain ⟨ok, u, hu⟩ := hb.1
  obtain ⟨huEq, ho⟩ := hb.2 ok u hu
  subst u
  have he : ok = true := ho.mpr hlt
  subst ok
  have hr := registerChoice_increment L dst limit hp hlt
  obtain ⟨out, q, hq⟩ := hr.1
  cases out
  refine ⟨q, ?_, hr.2 () q hq⟩
  unfold registerChoiceStep
  rw [headExec_bind_iff]
  refine ⟨true, p, hu, ?_⟩
  rw [ite_eq_left rfl, headExec_bind_iff]
  refine ⟨false, p, .pick p (Finset.mem_univ false), ?_⟩
  rw [ite_eq_right Bool.false_ne_true, headExec_seq_iff]
  exact ⟨q, hq, .ret (Sum.inl () : Unit ⊕ Unit) q⟩

/-- Clear the destination and guess a value below the limit register
(Immerman, Theorem 1). -/
def boundedRegisterChoice {K m d : ℕ} (L : UniformRegLayout K d (m + 2))
    (dst limit : Fin m) : HeadProg K Unit :=
  headSeq ((RCmd.clear dst).compile L) (.loop inferInstance (registerChoiceStep L dst limit) ())

private theorem regWrite_twice {m : ℕ} (a : Fin m → ℕ) (i : Fin m) (x y : ℕ) :
    uniformRegWrite (uniformRegWrite a i x) i y = uniformRegWrite a i y := by
  funext j
  by_cases hj : j = i <;> simp [uniformRegWrite, hj]

private theorem regWrite_current {m : ℕ} (a : Fin m → ℕ) (i : Fin m) :
    uniformRegWrite a i (a i) = a := by
  funext j
  by_cases hj : j = i <;> simp [uniformRegWrite, hj]

private theorem registerChoice_complete_from {K m d : ℕ} (L : UniformRegLayout K d (m + 2))
    {w : List Bool} (dst limit : Fin m) (hne : dst ≠ limit) (value : ℕ) :
    ∀ diff (a : Fin m → ℕ) (p : HeadPos K w.length), RInv L p a →
      value = a dst + diff → value < a limit →
      ∃ q, HeadExec w (.loop inferInstance (registerChoiceStep L dst limit) ()) p () q ∧
        RInv L q (uniformRegWrite a dst value) := by
  intro diff
  induction diff with
  | zero =>
    intro a p hp he hlt
    have he' : value = a dst := by omega
    exact ⟨p, .loopDone (registerChoiceStep_done L dst limit hp (by omega)),
      by rwa [he', regWrite_current]⟩
  | succ diff ih =>
    intro a p hp he hlt
    obtain ⟨q, hq, hqrep⟩ := registerChoiceStep_more L dst limit hp (by omega)
    have hvalue : value = uniformRegWrite a dst (a dst + 1) dst + diff := by
      rw [uniformRegWrite_self]
      omega
    have hless : value < uniformRegWrite a dst (a dst + 1) limit := by
      rwa [uniformRegWrite_ne _ _ hne.symm]
    obtain ⟨z, hz, hrep⟩ := ih _ q hqrep hvalue hless
    exact ⟨z, .loopAgain hq hz, by simpa only [regWrite_twice] using hrep⟩

/-- Each value below the limit is returned by a branch
(Immerman, Theorem 1). -/
theorem boundedRegisterChoice_complete {K m d : ℕ} (L : UniformRegLayout K d (m + 2))
    {w : List Bool} (dst limit : Fin m) (hne : dst ≠ limit)
    {a : Fin m → ℕ} {p : HeadPos K w.length} (hp : RInv L p a) (value : ℕ)
    (hlt : value < a limit) :
    ∃ q, HeadExec w (boundedRegisterChoice L dst limit) p () q ∧
      RInv L q (uniformRegWrite a dst value) := by
  have hc := transfer_of_sound L w (.clear dst) p hp (RRun.sound L w (.clear dst a))
  obtain ⟨result, u, hu⟩ := hc.1
  cases result
  have hp' := hc.2 () u hu
  obtain ⟨z, hz, hr⟩ := registerChoice_complete_from L dst limit hne value value _ u hp'
    (by rw [uniformRegWrite_self, Nat.zero_add]) (by rwa [uniformRegWrite_ne _ _ hne.symm])
  exact ⟨z, .bind hu hz, by simpa only [regWrite_twice] using hr⟩

/-- Every successful branch preserves the other registers and returns
a value below the limit (Immerman, Theorem 1). -/
theorem boundedRegisterChoice_sound {K m d : ℕ} (L : UniformRegLayout K d (m + 2))
    {w : List Bool} (dst limit : Fin m) (hne : dst ≠ limit)
    {a : Fin m → ℕ} {p q : HeadPos K w.length} (hp : RInv L p a)
    (h : HeadExec w (boundedRegisterChoice L dst limit) p () q) :
    ∃ e < a limit, RInv L q (uniformRegWrite a dst e) := by
  let I (_ : Unit) (v : HeadPos K w.length) := ∃ e, RInv L v (uniformRegWrite a dst e)
  let J (_ : Unit) (v : HeadPos K w.length) := ∃ e < a limit, RInv L v (uniformRegWrite a dst e)
  obtain ⟨v, hv, hr⟩ := (headExec_seq_iff _ _ _ _ _ _).mp h
  have hc := transfer_of_sound L w (.clear dst) p hp (RRun.sound L w (.clear dst a))
  refine headLoop_post hr I J ?_ ?_ ⟨0, hc.2 () v hv⟩
  · rintro ⟨⟩ ⟨⟩ x y ⟨e, hx⟩ he
    have hs := (registerChoiceStep_sound L dst limit hx he).2
    rw [regWrite_twice] at hs
    exact ⟨_, hs⟩
  · rintro ⟨⟩ ⟨⟩ x y ⟨e, hx⟩ he
    obtain ⟨hl, hpos⟩ := registerChoiceStep_sound L dst limit hx he
    rw [uniformRegWrite_self, uniformRegWrite_ne _ _ hne.symm] at hl
    exact ⟨e, hl, hpos.symm ▸ hx⟩


end Agafonov.Closing.Holzer2
