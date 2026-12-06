module
public import Agafonov.Algthermo.Heads.BlindPhysicalWriter
public import Agafonov.Algthermo.Heads.BlindStageGain
@[expose] public section

/-!
# Physical conditional mean of the guarded target writer

For the restricted separator (§2.5), the source option in
the finite noisy law is present exactly at the permitted
physical copy times. This identifies the mean used by both
the correlation and record-discrepancy tests.
-/

namespace Agafonov.Algthermo.Heads

open Algthermo
open scoped Classical

noncomputable section

/-- At each target step, the finite source choice records
the physical copy request if it passes the guard, qualification
and radius tests. The independent copy coin is still unused. -/
theorem blindStageTarget_choice_eq {m H L : ℕ} (k : Fin m → ℕ) (F : ∀ j, FeedbackTable (k j))
    (hF : ∀ j, SourceBlind (F j)) (x : ℕ → Fin 2) (N start R slots t : ℕ)
    (hstart : toggleRun x start = (false,N+2)) (hH : start ≤ H) (hL : 16*slots+5 ≤ L)
    (src : Fin L → Fin 2) (hsrc : ∀ i : Fin L, x (N+i.val) = src i) :
    let e := fun j => blindBehavioralEntranceAt (F j) x start H hH
    let w := prefixList (fun i => x (start+i)) t
    blindFiniteTargetChoice slots (blindPrescribedTargetPermit k F e R N) src w =
      if start+t ∈ blindStageCopyTimes k F x start R slots then some (x (toggleRun x (start+t)).2) else none := by
  intro e w
  have hw := prefix_length (fun i => x (start+i)) t
  have hc : start+t ∈ blindStageCopyTimes k F x start R slots ↔
      ∃ j < slots, t = 16*j+7 ∧ blindSlotRetained x start j ∧ blindRadiusPermit k F x start R j := by
    unfold blindStageCopyTimes
    simp only [Finset.mem_image,Finset.mem_filter,Finset.mem_range,Nat.add_assoc,Nat.add_left_cancel_iff]
    constructor
    · rintro ⟨j,⟨⟨hj,hr⟩,hp⟩,he⟩
      exact ⟨j,hj,by omega,hr,hp⟩
    · rintro ⟨j,hj,he,hr,hp⟩
      exact ⟨j,⟨⟨hj,hr⟩,hp⟩,by omega⟩
  have hpermNone (ha : blindFiniteTargetAddress L slots w = none) :
      blindFiniteTargetChoice slots (blindPrescribedTargetPermit k F e R N) src w = none := by
    simp only [blindFiniteTargetChoice,ha,Option.bind_none]
  by_cases hs : t%16 = 7 ∧ t/16 < slots
  · let i : Fin slots := ⟨t/16,hs.2⟩
    have ht : t = 16*i.val+7 := by dsimp [i]; omega
    have hmem : start+t ∈ blindStageCopyTimes k F x start R slots ↔
        blindSlotRetained x start i.val ∧ blindRadiusPermit k F x start R i.val := by
      rw [hc]
      constructor
      · rintro ⟨j,_,hj,hR,hP⟩
        have he : j = i.val := by omega
        subst j
        exact ⟨hR,hP⟩
      · rintro ⟨hR,hP⟩
        exact ⟨i.val,i.isLt,ht,hR,hP⟩
    have hp := blindPrescribedTarget_permit_matches k F hF x N start R slots hstart hH hL src hsrc i
    have hp' : blindFiniteTargetPermit src slots (blindPrescribedTargetPermit k F e R N) w t = true ↔
        start+t ∈ blindStageCopyTimes k F x start R slots := by
      have hwp : w = prefixList (fun j => x (start+j)) (16*i.val+7) := by
        unfold w
        rw [ht]
      rw [hmem,hwp,ht]
      exact hp
    obtain ⟨ha,_,_⟩ := blindVirtualPhysical_slot x N L start slots hstart hL i
    by_cases h : start+t ∈ blindStageCopyTimes k F x start R slots
    · rw [ite_eq_left h]
      have htrue := hp'.2 h
      unfold blindFiniteTargetPermit at htrue
      rw [ite_eq_left hw.symm] at htrue
      cases haddr : blindFiniteTargetAddress L slots w with
      | none => simp [haddr] at htrue
      | some c =>
        simp only [haddr,Option.any_some,decide_eq_true_eq] at htrue
        have hcid : c.val = blindVirtualCenter (fun j => x (start+j)) i.val := by
          have hrequest := (blindFiniteTarget_address_some slots w c haddr).2.2
          rw [hw,blindTargetSourceAt_prefix_eq (blindWordTape w) (fun j => x (start+j)) slots t
            (fun a ha => blindWordTape_eq_of_prefix w _ (by rw [hw]) a (by rwa [hw]))] at hrequest
          obtain ⟨j,_,hj,_,H⟩ := blindTargetSourceAt_some _ slots t c.val hrequest
          rwa [show j = i.val by omega] at H
        unfold blindFiniteTargetChoice
        rw [haddr,Option.bind_some,ite_eq_left htrue,← hsrc c,hcid]
        change some (x (N+blindVirtualCenter (fun j => x (start+j)) i.val)) =
          some (x (toggleRun x (start+t)).2)
        rw [ht,← ha]
        rfl
    · rw [ite_eq_right h]
      have hfalse : ¬ blindFiniteTargetPermit src slots (blindPrescribedTargetPermit k F e R N) w t = true :=
        fun hp₀ => h (hp'.1 hp₀)
      unfold blindFiniteTargetPermit at hfalse
      rw [ite_eq_left hw.symm] at hfalse
      cases haddr : blindFiniteTargetAddress L slots w with
      | none => exact hpermNone haddr
      | some c =>
        simp only [haddr,Option.any_some,decide_eq_true_eq] at hfalse
        simp only [blindFiniteTargetChoice,haddr,Option.bind_some,ite_eq_right hfalse]
  · have hm : start+t ∉ blindStageCopyTimes k F x start R slots := by
      rw [hc]
      rintro ⟨j,hj,he,_,_⟩
      exact hs ⟨by omega,by omega⟩
    rw [ite_eq_right hm]
    apply hpermNone
    unfold blindFiniteTargetAddress blindTargetSourceAt
    rw [hw,ite_eq_right (fun h => hs ⟨h.1,h.2.1⟩)]
    rfl

end
end Agafonov.Algthermo.Heads
