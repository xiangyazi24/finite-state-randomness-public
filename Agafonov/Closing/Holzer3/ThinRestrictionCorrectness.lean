module
public import Agafonov.Closing.Holzer3.ThinRestriction
public import Agafonov.Holzer.UniformDefinedTime
public import Agafonov.Closing.Holzer2.DefinedTimeComparisons
@[expose] public section

/-!
# Thin synchronized restrictions of logspace languages

Holzer (2002), Theorem 8. The union of defined-time independent
machines contains the intersection of a thin uniform NC¹ language
with an arbitrary deterministic logspace language. Its only
unoblivious phase begins after a synchronized thin-language verifier
accepts, at which point each input length has at most one survivor.
-/

namespace Agafonov.Closing.Holzer3

open Agafonov.Holzer
open Agafonov.Holzer.Logspace

noncomputable section

variable {k l q r : ℕ}

/-- Thin means that two accepted words of the same length are equal. -/
def ThinLanguage (S : Set (List Bool)) : Prop :=
  ∀ w∈S, ∀ v∈S, w.length=v.length → w=v

/-- Before the verifier's block, the numerical run is the lifted
verifier run, with the second head group stationary. -/
theorem thinRun_left (V : HolzerMachine Bool k q) (A : HolzerMachine Bool l r)
    (w : List Bool) (T : ℕ) (hn : ∀ u<T, ¬ RefBlocked V w.length w u) :
    ∀ t≤T, refRun (thinMachine V A) w.length w t =
      thinLiftLeft (refRun V w.length w t) := by
  intro t
  induction t with
  | zero =>
      intro _
      rw [refRun_zero,refRun_zero]
      unfold refInit thinLiftLeft thinMachine
      congr 1
      funext i
      unfold thinAppend
      split <;> rfl
  | succ t ih =>
      intro ht
      have hb := hn t (by omega)
      unfold RefBlocked at hb
      obtain ⟨a,ha⟩ : ∃ a, act0 V (refRun V w.length w t).1
          (refView w.length w (refRun V w.length w t).2)=some a := by
        cases h : act0 V (refRun V w.length w t).1
            (refView w.length w (refRun V w.length w t).2) with
        | none => exact absurd h hb
        | some a => exact ⟨a,rfl⟩
      rw [refRun_succ,refRun_succ,ih (by omega),thinStep_left V A _ _ _ a ha]

/-- A successful handoff leaves the verifier positions fixed and
runs the ordinary second machine, including its padded endpoint. -/
theorem thinRun_right (V : HolzerMachine Bool k q) (A : HolzerMachine Bool l r)
    (w : List Bool) (T : ℕ) (hn : ∀ u<T, ¬ RefBlocked V w.length w u)
    (hb : RefBlocked V w.length w T) (hf : (refRun V w.length w T).1 ∈ V.final) :
    ∀ u, refRun (thinMachine V A) w.length w (T+1+u) =
      thinLiftRight (refRun V w.length w T).2 (refRun A w.length w u) := by
  intro u
  induction u with
  | zero =>
      rw [Nat.add_zero,refRun_succ,thinRun_left V A w T hn T le_rfl,refRun_zero]
      exact thinStep_handoff V A _ _ _ hb hf
  | succ u ih =>
      rw [Nat.add_succ (T+1) u,refRun_succ,refRun_succ,ih]
      exact thinStep_right V A _ _ _ _

/-- A blocked nonfinal verifier state stops the entire machine. -/
theorem thinRun_nonfinal_blocked (V : HolzerMachine Bool k q) (A : HolzerMachine Bool l r)
    (w : List Bool) (T : ℕ) (hn : ∀ u<T, ¬ RefBlocked V w.length w u)
    (hb : RefBlocked V w.length w T) (hf : (refRun V w.length w T).1 ∉ V.final) :
    RefBlocked (thinMachine V A) w.length w T := by
  unfold RefBlocked
  rw [thinRun_left V A w T hn T le_rfl,thinAction_left_block V A _ _ _ hb,ite_eq_right hf]

/-- After a successful transfer the numerical blocked tests coincide. -/
theorem thinRun_right_blocked (V : HolzerMachine Bool k q) (A : HolzerMachine Bool l r)
    (w : List Bool) (T : ℕ) (hn : ∀ u<T, ¬ RefBlocked V w.length w u)
    (hb : RefBlocked V w.length w T) (hf : (refRun V w.length w T).1 ∈ V.final) (u : ℕ) :
    RefBlocked (thinMachine V A) w.length w (T+1+u) ↔ RefBlocked A w.length w u := by
  unfold RefBlocked
  rw [thinRun_right V A w T hn hb hf u,thinAction_right V A]
  cases act0 A (refRun A w.length w u).1 (refView w.length w (refRun A w.length w u).2) <;> simp

/-- The reached verifier configuration at its common finite time
has no earlier block and is blocked at that time. -/
theorem thinCommon_evidence (V : HolzerMachine Bool k q)
    (hd : HolzerDeterministic V.instruction) (w : List Bool) (T : ℕ)
    (hT : (∃ c, HolzerRun (HolzerUniformExecution V) w T c) ∧
      ∀ t c, HolzerRun (HolzerUniformExecution V) w t c →
        t≤T ∧ (HolzerBlocked (HolzerUniformExecution V) w t c ↔ t=T)) :
    (∀ u<T, ¬ RefBlocked V w.length w u) ∧ RefBlocked V w.length w T ∧
      (HolzerUniformAccepts V w ↔ (refRun V w.length w T).1 ∈ V.final) := by
  obtain ⟨c,hc⟩ := hT.1
  have hr := ref_of_run V hd w T c hc
  have hbl := (hT.2 T c hc).2.mpr rfl
  refine ⟨hr.2.2,(blocked_iff_ref V hd w hc).mp hbl,?_⟩
  constructor
  · rintro ⟨u,d,⟨hRun,hBlock⟩,hf⟩
    have ht : u=T := (hT.2 u d hRun).2.mp hBlock
    subst u
    exact (ref_of_run V hd w T d hRun).1 ▸ hf
  · intro hf
    exact ⟨T,c,⟨hc,hbl⟩,hr.1.symm ▸ hf⟩

/-- If a live prefix is defined after the synchronized verifier's
blocking time, then the verifier has accepted that word. -/
theorem thinRun_after_requires_accept (V : HolzerMachine Bool k q) (A : HolzerMachine Bool l r)
    (hd : HolzerDeterministic V.instruction) (w : List Bool) (T : ℕ)
    (hT : (∃ c, HolzerRun (HolzerUniformExecution V) w T c) ∧
      ∀ t c, HolzerRun (HolzerUniformExecution V) w t c →
        t≤T ∧ (HolzerBlocked (HolzerUniformExecution V) w t c ↔ t=T))
    (t : ℕ) (ht : T<t) (c : HolzerConfig (k+l) (q+r) w.length)
    (hc : HolzerRun (HolzerUniformExecution (thinMachine V A)) w t c) :
    HolzerUniformAccepts V w := by
  obtain ⟨hn,hb,he⟩ := thinCommon_evidence V hd w T hT
  apply he.mpr
  by_cases hf : (refRun V w.length w T).1 ∈ V.final
  · exact hf
  · exact ((ref_of_run (thinMachine V A) (thinMachine_det V A) w t c hc).2.2 T ht
      (thinRun_nonfinal_blocked V A w T hn hb hf)).elim

/-- Sequential execution satisfies the defined-time property for
a synchronized verifier that accepts at most one word per length.
The second phase may otherwise be arbitrary and data-dependent. -/
theorem thinMachine_P (V : HolzerMachine Bool k q) (A : HolzerMachine Bool l r)
    (hd : HolzerDeterministic V.instruction)
    (hU : HolzerU (HolzerUniformExecution V))
    (hthin : ThinLanguage (HolzerUniformLanguage V)) :
    HolzerP (HolzerUniformExecution (thinMachine V A)) := by
  intro w v hlen t c d hc hD
  obtain ⟨T,hT⟩ := hU.2 w.length
  have hrw := ref_of_run (thinMachine V A) (thinMachine_det V A) w t c hc
  have hrv := ref_of_run (thinMachine V A) (thinMachine_det V A) v t d hD
  by_cases ht : t≤T
  · have hw := (thinCommon_evidence V hd w T (hT w rfl)).1
    have hv := (thinCommon_evidence V hd v T (hT v hlen.symm)).1
    rw [hrw.2.1,hrv.2.1,thinRun_left V A w T hw t ht,
      thinRun_left V A v T hv t ht]
    unfold thinLiftLeft
    rw [ref_positions_eq V hd (HolzerU_implies_F hU) hlen t]
  · have haw := thinRun_after_requires_accept V A hd w T (hT w rfl) t (by omega) c hc
    have hav := thinRun_after_requires_accept V A hd v T (hT v hlen.symm) t (by omega) d hD
    have he : w=v := hthin w haw v hav hlen
    subst v
    exact hrw.2.1.trans hrv.2.1.symm

/-- A numerical blocked final state always certifies a real accepting
computation, even if the numerical run has padded earlier blocking. -/
theorem thin_accepts_padded (M : HolzerMachine Bool k q)
    (hd : HolzerDeterministic M.instruction) (w : List Bool) (t : ℕ)
    (hb : RefBlocked M w.length w t) (hf : (refRun M w.length w t).1 ∈ M.final) :
    HolzerUniformAccepts M w := by
  obtain ⟨c,hc,hs,_⟩ := padded_of_ref M hd w t
  rcases hc with hrun | ⟨u,_,hrun,hblocked⟩
  · exact ⟨t,c,⟨hrun,(blocked_iff_ref M hd w hrun).mpr hb⟩,hs.symm ▸ hf⟩
  · exact ⟨u,c,⟨hrun,hblocked⟩,hs.symm ▸ hf⟩

/-- Membership of a second-phase state in the physical final set
is exactly membership of its decoded state in the second final set. -/
theorem thinAccepting_right (V : HolzerMachine Bool k q) (A : HolzerMachine Bool l r)
    (s : Fin r) :
    thinRightIndex q s ∈ (thinMachine V A).final ↔ s∈A.final := by
  constructor
  · intro h
    obtain ⟨u,hu,he⟩ := (Finset.mem_filter.mp h).2
    have he' := congrArg Fin.val he
    change q+s.val=q+u.val at he'
    have hsu : s=u := Fin.ext (by omega)
    exact hsu.symm ▸ hu
  · intro h
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,s,h,rfl⟩

/-- No verifier-phase state belongs to the physical final set. -/
theorem thinAccepting_not_left (V : HolzerMachine Bool k q) (A : HolzerMachine Bool l r)
    (s : Fin q) : thinLeftIndex r s ∉ (thinMachine V A).final := by
  intro h
  obtain ⟨u,_,he⟩ := (Finset.mem_filter.mp h).2
  have he' := congrArg Fin.val he
  change s.val=q+u.val at he'
  have hs := s.isLt
  omega

/-- Sequential execution recognizes the intersection. Synchronization
is only required for the verifier, not the second machine. -/
theorem thinMachine_language (V : HolzerMachine Bool k q) (A : HolzerMachine Bool l r)
    (hdV : HolzerDeterministic V.instruction) (hdA : HolzerDeterministic A.instruction)
    (hU : HolzerU (HolzerUniformExecution V)) :
    HolzerUniformLanguage (thinMachine V A) =
      HolzerUniformLanguage V ∩ HolzerUniformLanguage A := by
  ext w
  change HolzerUniformAccepts (thinMachine V A) w ↔
    HolzerUniformAccepts V w ∧ HolzerUniformAccepts A w
  obtain ⟨T,hT⟩ := hU.2 w.length
  obtain ⟨hn,hb,he⟩ := thinCommon_evidence V hdV w T (hT w rfl)
  constructor
  · rintro ⟨t,c,⟨hc,hBlock⟩,hfin⟩
    have hr := ref_of_run (thinMachine V A) (thinMachine_det V A) w t c hc
    have ht : T<t := by
      apply Nat.lt_of_not_ge
      intro h
      have hstate : c.state = thinLeftIndex r (refRun V w.length w t).1 :=
        hr.1.trans (congrArg Prod.fst (thinRun_left V A w T hn t h))
      rw [hstate] at hfin
      exact thinAccepting_not_left V A _ hfin
    have hv := thinRun_after_requires_accept V A hdV w T (hT w rfl) t ht c hc
    have hVF := he.mp hv
    let u := t-(T+1)
    have hu : T+1+u=t := Nat.add_sub_cancel' ht
    have hstate : c.state = thinRightIndex q (refRun A w.length w u).1 := by
      calc
        _ = (refRun (thinMachine V A) w.length w t).1 := hr.1
        _ = (refRun (thinMachine V A) w.length w (T+1+u)).1 := by rw [hu]
        _ = _ := congrArg Prod.fst (thinRun_right V A w T hn hb hVF u)
    have hBA := (blocked_iff_ref (thinMachine V A) (thinMachine_det V A) w hc).mp hBlock
    rw [← hu] at hBA
    rw [hstate] at hfin
    exact ⟨hv,thin_accepts_padded A hdA w u
      ((thinRun_right_blocked V A w T hn hb hVF u).mp hBA)
      ((thinAccepting_right V A _).mp hfin)⟩
  · rintro ⟨hv,u,c,⟨hc,hbc⟩,hf⟩
    have hVF := he.mp hv
    have hBA := (blocked_iff_ref A hdA w hc).mp hbc
    have hAF := (ref_of_run A hdA w u c hc).1 ▸ hf
    apply thin_accepts_padded (thinMachine V A) (thinMachine_det V A) w (T+1+u)
      ((thinRun_right_blocked V A w T hn hb hVF u).mpr hBA)
    rw [thinRun_right V A w T hn hb hVF u]
    exact (thinAccepting_right V A _).mpr hAF

/-- The defined-time union contains the restriction of any ordinary
logspace language to a thin L-uniform NC¹ language. -/
theorem thinRestriction_mem_definedTime (S A : Set (List Bool))
    (hS : S ∈ HolzerUniformNCClass) (hthin : ThinLanguage S)
    (hA : A ∈ LogspaceL) : S∩A ∈ HolzerDiUnion .definedTime := by
  rw [(holzerTheoremEight_holds .synchronized (Or.inr rfl)).2] at hS
  obtain ⟨k,hk,_,_,_,q,V,hdV,_,hU,hV⟩ := hS
  obtain ⟨l,hl,hA'⟩ := holzerLogspaceToHeads_holds.1 A hA
  obtain ⟨_,_,_,r,M,hdM,_,hM⟩ := hA'
  refine ⟨k+l,by omega,inferInstance,⟨true⟩,by omega,q+r,thinMachine V M,
    fun _ => thinMachine_det V M,fun h => absurd h (by decide),?_,?_⟩
  · apply thinMachine_P V M (hdV rfl) hU
    rw [hV]
    exact hthin
  · rw [thinMachine_language V M (hdV rfl) (hdM rfl) hU,hV,hM]

/-- Frozen Theorem 8 would in particular close L-uniform NC¹ under
restriction of arbitrary logspace languages to thin uniform NC¹
languages. This is a language-level consequence, not a trajectory
generation condition. -/
theorem thinRestriction_uniformNC_of_upper
    (hupper : HolzerDiUnion .definedTime ⊆ HolzerUniformNCClass)
    (S A : Set (List Bool)) (hS : S ∈ HolzerUniformNCClass)
    (hthin : ThinLanguage S) (hA : A ∈ LogspaceL) :
    S∩A ∈ HolzerUniformNCClass :=
  hupper (thinRestriction_mem_definedTime S A hS hthin hA)


/-- A nonuniformizable thin restriction would refute the exact
frozen defined-time equality of Theorem 8. This test is conditional
on a language separation; no such separation is asserted here. -/
theorem thinRestriction_refutes_theoremEight_of_separation
    (S A : Set (List Bool)) (hS : S ∈ HolzerUniformNCClass)
    (hthin : ThinLanguage S) (hA : A ∈ LogspaceL)
    (hsep : S∩A ∉ HolzerUniformNCClass) :
    ¬ HolzerDefinedTimeTheoremEightStatement := by
  intro h
  exact hsep (thinRestriction_uniformNC_of_upper
    (Agafonov.Closing.Holzer2.holzerDefinedTime_theoremEight_iff_upper.mp h)
    S A hS hthin hA)

end

end Agafonov.Closing.Holzer3
