module
public import Agafonov.Closing.Holzer3.TagSignal
public import Agafonov.Holzer.UniformDescentRegStep
@[expose] public section

/-!
# Separating accepted length projections with an indexed live schedule

Holzer (2002), Theorem 8. The signal machine satisfies agreement at
defined times if a synchronized verifier accepts at most one tag per
length. An indexed schedule of that particular machine reveals the
accepted tag at a length-only, logspace-indexable time.
-/

namespace Agafonov.Closing.Holzer3

open Agafonov.Holzer

noncomputable section

variable {k q : ℕ}

/-- The original live prefix induces a live prefix of the augmented
machine before the verifier reaches its blocking time. -/
theorem signalRun_unblocked_before (M : HolzerMachine Bool k q)
    (w : List Bool) (T : ℕ) (hn : ∀ t<T, ¬ RefBlocked M w.length w t) :
    ∀ t<T, ¬ RefBlocked (signalMachine M) w.length w t := by
  intro t ht hb
  have ho := hn t ht
  unfold RefBlocked at ho hb
  obtain ⟨a,ha⟩ : ∃ a, act0 M (refRun M w.length w t).1
      (refView w.length w (refRun M w.length w t).2)=some a := by
    cases h : act0 M (refRun M w.length w t).1
        (refView w.length w (refRun M w.length w t).2) with
    | none => exact absurd h ho
    | some a => exact ⟨a,rfl⟩
  rw [signalRun_lift M w T hn t ht.le,signalMachine_act] at hb
  simp [signalAction,signalLift,(refRun M w.length w t).1.isLt,signalView_init,ha] at hb

/-- On an accepting original run the augmented machine has a real
signal prefix before its configuration-count cutoff, including the
signal's terminal configuration. -/
theorem signalRun_real_endpoint (M : HolzerMachine Bool k q)
    (w : List Bool) (T : ℕ) (hn : ∀ t<T, ¬ RefBlocked M w.length w t)
    (hb : RefBlocked M w.length w T) (hf : (refRun M w.length w T).1 ∈ M.final) :
    T+1 < (q+1)*(w.length+2)^(k+1) ∧
      ∃ d : HolzerConfig (k+1) (q+1) w.length,
        HolzerRun (HolzerUniformExecution (signalMachine M)) w (T+1) d ∧
        HolzerPositions d (Fin.last k) = (if signalWordTag w then 2 else 1) := by
  have hnb : ∀ s<T+1, ¬ RefBlocked (signalMachine M) w.length w s := by
    intro s hs
    by_cases hst : s<T
    · exact signalRun_unblocked_before M w T hn s hst
    · have hEq : s=T := by omega
      subst s
      intro h
      unfold RefBlocked at h
      rw [signalRun_lift M w T hn T le_rfl,
        signalAction_at_block M _ _ _ hb,ite_eq_left hf] at h
      cases h
  have hblocked := signalRun_blocked_after M w T hn hb
  obtain ⟨u,hu,hbu⟩ := blocked_small (signalMachine M) w.length w ⟨T+1,hblocked⟩
  have hle : T+1 ≤ u := Nat.le_of_not_gt (fun hs => hnb u hs hbu)
  obtain ⟨d,hd,_,hpos⟩ := run_of_ref (signalMachine M) w (T+1) hnb
  refine ⟨lt_of_le_of_lt hle hu,d,hd,?_⟩
  rw [hpos,signalRun_emit M w T hn hb hf]
  simp [signalNumerical]

/-- A synchronized verifier with a unique accepted tag at each
length supplies an augmented machine satisfying P, even though its
halting time and its signal behavior need not be synchronized. -/
theorem signalMachine_P (M : HolzerMachine Bool k q)
    (hd : HolzerDeterministic M.instruction) (hU : HolzerU (HolzerUniformExecution M))
    (huniq : SignalTagUnique M) :
    HolzerP (HolzerUniformExecution (signalMachine M)) := by
  intro w v hlen t c d hc hD
  obtain ⟨T,hT⟩ := hU.2 w.length
  obtain ⟨cw,hrw⟩ := (hT w rfl).1
  obtain ⟨cv,hrv⟩ := (hT v hlen.symm).1
  have hrw' := ref_of_run M hd w T cw hrw
  have hrv' := ref_of_run M hd v T cv hrv
  have hbw : HolzerBlocked (HolzerUniformExecution M) w T cw :=
    ((hT w rfl).2 T cw hrw).2.mpr rfl
  have hbv : HolzerBlocked (HolzerUniformExecution M) v T cv :=
    ((hT v hlen.symm).2 T cv hrv).2.mpr rfl
  have hbW := (blocked_iff_ref M hd w hrw).mp hbw
  have hbV := (blocked_iff_ref M hd v hrv).mp hbv
  have hc' := ref_of_run (signalMachine M) (signalMachine_det M) w t c hc
  have hd' := ref_of_run (signalMachine M) (signalMachine_det M) v t d hD
  rw [hc'.2.1,hd'.2.1]
  by_cases ht : t≤T
  · rw [signalRun_lift M w T hrw'.2.2 t ht,
      signalRun_lift M v T hrv'.2.2 t ht]
    unfold signalLift
    rw [ref_positions_eq M hd (HolzerU_implies_F hU) hlen t]
  · have hle : t ≤ T+1 := Nat.le_of_not_gt (fun hh =>
      hc'.2.2 (T+1) hh (signalRun_blocked_after M w T hrw'.2.2 hbW))
    have ht' : t=T+1 := by omega
    subst t
    have hfw : (refRun M w.length w T).1 ∈ M.final := by
      by_cases hf : (refRun M w.length w T).1 ∈ M.final
      · exact hf
      · exact (hc'.2.2 T (Nat.lt_succ_self _) (signalRun_nonfinal_blocked M w T hrw'.2.2 hbW hf)).elim
    have hfv : (refRun M v.length v T).1 ∈ M.final := by
      by_cases hf : (refRun M v.length v T).1 ∈ M.final
      · exact hf
      · exact (hd'.2.2 T (Nat.lt_succ_self _) (signalRun_nonfinal_blocked M v T hrv'.2.2 hbV hf)).elim
    have haw : HolzerUniformAccepts M w := ⟨T,cw,⟨hrw,hbw⟩,hrw'.1.symm ▸ hfw⟩
    have hav : HolzerUniformAccepts M v := ⟨T,cv,⟨hrv,hbv⟩,hrv'.1.symm ▸ hfv⟩
    rw [signalRun_emit M w T hrw'.2.2 hbW hfw,
      signalRun_emit M v T hrv'.2.2 hbV hfv]
    unfold signalNumerical
    rw [ref_positions_eq M hd (HolzerU_implies_F hU) hlen T,huniq w v hlen haw hav]

/-- The signal machine recognizes exactly the synchronized validator's
language. In particular, exposing a complicated length-only signal
does not make the validator's language harder. -/
theorem signalMachine_language (M : HolzerMachine Bool k q)
    (hd : HolzerDeterministic M.instruction)
    (hU : HolzerU (HolzerUniformExecution M)) :
    HolzerUniformLanguage (signalMachine M) = HolzerUniformLanguage M := by
  ext w
  change HolzerUniformAccepts (signalMachine M) w ↔ HolzerUniformAccepts M w
  obtain ⟨T,hT⟩ := hU.2 w.length
  obtain ⟨c,hc⟩ := (hT w rfl).1
  have hbl : HolzerBlocked (HolzerUniformExecution M) w T c :=
    ((hT w rfl).2 T c hc).2.mpr rfl
  have hr := ref_of_run M hd w T c hc
  have hb := (blocked_iff_ref M hd w hc).mp hbl
  constructor
  · rintro ⟨t,d,⟨hdRun,_⟩,hfin⟩
    have hrd := ref_of_run (signalMachine M) (signalMachine_det M) w t d hdRun
    have hle : t ≤ T+1 := Nat.le_of_not_gt (fun h =>
      hrd.2.2 (T+1) h (signalRun_blocked_after M w T hr.2.2 hb))
    have ht : T < t := by
      apply Nat.lt_of_not_ge
      intro h
      have hstate : d.state = (refRun M w.length w t).1.castSucc :=
        hrd.1.trans (congrArg Prod.fst (signalRun_lift M w T hr.2.2 t h))
      have hz : d.state = Fin.last q := by simpa [signalMachine] using hfin
      rw [hstate] at hz
      have he := congrArg Fin.val hz
      change (refRun M w.length w t).1.val = q at he
      have hbound := (refRun M w.length w t).1.isLt
      omega
    have he : t=T+1 := by omega
    subst t
    have hf : (refRun M w.length w T).1 ∈ M.final := by
      by_cases h : (refRun M w.length w T).1 ∈ M.final
      · exact h
      · exact (hrd.2.2 T (Nat.lt_succ_self _) (signalRun_nonfinal_blocked M w T hr.2.2 hb h)).elim
    exact ⟨T,c,⟨hc,hbl⟩,hr.1.symm ▸ hf⟩
  · rintro ⟨t,d,⟨hdRun,hdBlock⟩,hfin⟩
    have ht : t=T := ((hT w rfl).2 t d hdRun).2.mp hdBlock
    subst t
    have hrd := ref_of_run M hd w T d hdRun
    have hf : (refRun M w.length w T).1 ∈ M.final := hrd.1 ▸ hfin
    obtain ⟨_,z,hz,_⟩ := signalRun_real_endpoint M w T hr.2.2 hb hf
    have hzState : z.state = Fin.last q :=
      (ref_of_run (signalMachine M) (signalMachine_det M) w (T+1) z hz).1.trans
        (congrArg Prod.fst (signalRun_emit M w T hr.2.2 hb hf))
    exact ⟨T+1,z,⟨hz,(blocked_iff_ref (signalMachine M) (signalMachine_det M) w hz).mpr
      (signalRun_blocked_after M w T hr.2.2 hb)⟩,by simp [signalMachine,hzState]⟩

/-- A signal on a synchronized positive-head validator has an
L-uniform NC¹ language regardless of the complexity of its schedule. -/
theorem signalMachine_uniformNC (M : HolzerMachine Bool k q) (hk : 0 < k)
    (hd : HolzerDeterministic M.instruction)
    (hU : HolzerU (HolzerUniformExecution M)) :
    HolzerUniformLanguage (signalMachine M) ∈ HolzerUniformNCClass := by
  rw [signalMachine_language M hd hU,
    (holzerTheoremEight_holds .synchronized (Or.inr rfl)).2]
  exact ⟨k,hk,inferInstance,⟨true⟩,hk,q,M,fun _ => hd,
    fun h => absurd h (by decide),hU,rfl⟩

/-- The fixed local table indicates absence of an enabled action. -/
def signalBlockedCode (M : HolzerMachine Bool k q) (u : ℕ) : ℕ :=
  if actN M (u%q) (viewOfCode q u) = none then 1 else 0

/-- Numerical blocking test on the all-zero reference input. -/
def signalReferenceBlockTest (M : HolzerMachine Bool k q) (n t : ℕ) : ℕ :=
  signalBlockedCode M (uN q k n (iterN M n t))

/-- The arithmetic test detects exactly a blocked reference
configuration. -/
theorem signalReferenceBlockTest_spec (M : HolzerMachine Bool k q) (n t : ℕ) :
    signalReferenceBlockTest M n t ≠ 0 ↔ RefBlocked M n (List.replicate n false) t := by
  unfold signalReferenceBlockTest
  rw [iterN_eq,uN_codeN n _ (refRun_pos_le M n _ t)]
  simp [signalBlockedCode,uCode_mod,uCode_view,actN_eq,RefBlocked]

/-- The blocking indicator is register-computable using a bounded
table index. -/
theorem regComp_signalReferenceBlockTest (M : HolzerMachine Bool k q) :
    RegComp 2 (fun a => signalReferenceBlockTest M (a 0) (a 1)) :=
  RegComp.table_of_lt (regComp_uN (RegComp.coord 2 0) (regComp_iterN M))
    (signalBlockedCode M) (q*4^k) (fun _ => uN_lt (fin_pos' M.start) _ _)

/-- Search a finite configuration bound for the first blocked
reference time, returning zero if no such time exists. -/
def signalBlockingTime (M : HolzerMachine Bool k q) (n : ℕ) : ℕ :=
  holzerIndexSearch (r := 1) (fun a => q*(a 0+2)^k)
    (fun a => signalReferenceBlockTest M (a 0) (a 1)) (fun _ => n)

/-- Bounded reference blocking-time search is indexable in the actual
unary graph convention. -/
theorem regComp_signalBlockingTime (M : HolzerMachine Bool k q) :
    RegComp 1 (fun a => signalBlockingTime M (a 0)) := by
  have hb : RegComp 1 (fun a => q*(a 0+2)^k) :=
    RegComp.mul (RegComp.const 1 q)
      (RegComp.powc (RegComp.add (RegComp.coord 1 0) (RegComp.const 1 2)) k)
  refine RegComp.of_eq (fun a => ?_) (RegComp.search hb (regComp_signalReferenceBlockTest M))
  unfold signalBlockingTime
  congr 1
  funext i
  fin_cases i
  rfl

/-- On a synchronized verifier the reference search returns its common
halting time. -/
theorem signalBlockingTime_eq (M : HolzerMachine Bool k q)
    (hd : HolzerDeterministic M.instruction) (n T : ℕ)
    (hT : ∀ w : List Bool, w.length=n →
      (∃ c, HolzerRun (HolzerUniformExecution M) w T c) ∧
      ∀ t c, HolzerRun (HolzerUniformExecution M) w t c →
        t≤T ∧ (HolzerBlocked (HolzerUniformExecution M) w t c ↔ t=T)) :
    signalBlockingTime M n=T := by
  classical
  let z := List.replicate n false
  have hlen : z.length=n := List.length_replicate ..
  obtain ⟨c,hc⟩ := (hT z hlen).1
  have hn := (ref_of_run M hd z T c hc).2.2
  have hb := (blocked_iff_ref M hd z hc).mp (((hT z hlen).2 T c hc).2.mpr rfl)
  simp only [hlen] at hn hb
  obtain ⟨u,hu,hbu⟩ := blocked_small M n z ⟨T,hb⟩
  have hsmall : T < q*(n+2)^k := lt_of_le_of_lt
    (Nat.le_of_not_gt (fun h => hn u h hbu)) hu
  let a : Fin 1 → ℕ := fun _ => n
  let U (b : Fin 1 → ℕ) := q*(b 0+2)^k
  let V (b : Fin 2 → ℕ) := signalReferenceBlockTest M (b 0) (b 1)
  have htest (s : ℕ) : V (Fin.snoc a s) ≠ 0 ↔ RefBlocked M n z s := by
    change signalReferenceBlockTest M n s ≠ 0 ↔ _
    exact signalReferenceBlockTest_spec M n s
  have hgood : T ≤ U a ∧ V (Fin.snoc a T) ≠ 0 :=
    ⟨hsmall.le,(htest T).mpr hb⟩
  have hex : ∃ j, j≤U a ∧ V (Fin.snoc a j)≠0 := ⟨T,hgood⟩
  change holzerIndexSearch U V a = T
  unfold holzerIndexSearch
  rw [dite_eq_left hex]
  apply le_antisymm (Nat.find_min' hex hgood)
  apply Nat.le_of_not_gt
  intro hh
  exact hn (Nat.find hex) hh ((htest _).mp (Nat.find_spec hex).2)

/-- For an indexed live schedule of the signal machine, a Boolean
numerical length separator is obtained by reading the spare position
one step after the common verifier time. -/
def signalLengthSeparator (M : HolzerMachine Bool k q)
    (p : Fin (k+1) → ℕ → ℕ → ℕ) (n : ℕ) : ℕ :=
  if p (Fin.last k) n (signalBlockingTime M n+1)=2 then 1 else 0

/-- The numerical separator is logspace-indexed on unary lengths. -/
theorem signalLengthSeparator_indexed (M : HolzerMachine Bool k q)
    (p : Fin (k+1) → ℕ → ℕ → ℕ) (hi : ∀ j, HolzerIndexedBinary (p j)) :
    HolzerIndexedUnary (signalLengthSeparator M p) := by
  have ht := RegComp.add (regComp_signalBlockingTime M) (RegComp.const 1 1)
  have hp := RegComp.comp2 (regComp_of_lindexed (hi (Fin.last k))) (RegComp.coord 1 0) ht
  exact lindexed_of_regComp (RegComp.indEq hp (RegComp.const 1 2))

/-- Correctness of the live schedule on the actual emitted terminal
position separates both accepted-tag length projections, without
making any assertion about lengths outside their union. -/
theorem signalLengthSeparator_correct (M : HolzerMachine Bool k q)
    (hd : HolzerDeterministic M.instruction) (hU : HolzerU (HolzerUniformExecution M))
    (p : Fin (k+1) → ℕ → ℕ → ℕ) (hp : LiveScheduleCorrect (signalMachine M) p)
    (w : List Bool) (hw : HolzerUniformAccepts M w) :
    signalLengthSeparator M p w.length = (if signalWordTag w then 1 else 0) := by
  obtain ⟨T,hT⟩ := hU.2 w.length
  obtain ⟨s,c,hc,hfin⟩ := hw
  have hs : s=T := ((hT w rfl).2 s c hc.1).2.mp hc.2
  subst s
  have hr := ref_of_run M hd w T c hc.1
  have hb := (blocked_iff_ref M hd w hc.1).mp hc.2
  have hf : (refRun M w.length w T).1 ∈ M.final := hr.1 ▸ hfin
  obtain ⟨hlt,d,hrun,hpos⟩ := signalRun_real_endpoint M w T hr.2.2 hb hf
  have he := hp w (T+1) d hlt hrun (Fin.last k)
  unfold signalLengthSeparator
  rw [signalBlockingTime_eq M hd w.length T hT,he,hpos]
  cases signalWordTag w <;> rfl

/-- Any indexed live schedule of the constructed P-machine yields an
indexed separator of the two length projections of an arbitrary
synchronized verifier whose accepted tags are disjoint at each length. -/
theorem indexedSeparator_of_signalSchedule (M : HolzerMachine Bool k q)
    (hd : HolzerDeterministic M.instruction) (hU : HolzerU (HolzerUniformExecution M))
    (huniq : SignalTagUnique M)
    (hs : ∃ p : Fin (k+1) → ℕ → ℕ → ℕ,
      LiveScheduleCorrect (signalMachine M) p ∧ ∀ j, HolzerIndexedBinary (p j)) :
    HolzerP (HolzerUniformExecution (signalMachine M)) ∧
      ∃ f : ℕ → ℕ, HolzerIndexedUnary f ∧
        (∀ w, HolzerUniformAccepts M w → signalWordTag w=true → f w.length=1) ∧
        (∀ w, HolzerUniformAccepts M w → signalWordTag w=false → f w.length=0) := by
  obtain ⟨p,hp,hi⟩ := hs
  refine ⟨signalMachine_P M hd hU huniq,signalLengthSeparator M p,
    signalLengthSeparator_indexed M p hi,?_,?_⟩
  · intro w hw ht
    simp [signalLengthSeparator_correct M hd hU p hp w hw,ht]
  · intro w hw ht
    simp [signalLengthSeparator_correct M hd hU p hp w hw,ht]

end

end Agafonov.Closing.Holzer3
