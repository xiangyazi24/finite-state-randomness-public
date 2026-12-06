module
public import Agafonov.Algthermo.Heads.BlindPhysicalExperiment
public import Agafonov.Algthermo.Heads.BlindStageCoefficients
@[expose] public section

/-!
# Physical prefixes of the blind writer and its closing zero

The actual writer uses the pilot before its target entrance.
Every candidate source address and its flank is in the
earlier source corridor. Changing the one closing letter
after the target preserves all permission and visibility tests.
-/

namespace Agafonov.Algthermo.Heads

open Algthermo
open scoped Classical BigOperators

noncomputable section

/-- The source, pilot, target and finite entrance are exactly
the respective streams of the written stage. -/
theorem blindPhysicalWritten_parts {m : ℕ} (k : Fin m → ℕ) (F : ∀ j, FeedbackTable (k j))
    (old src transport : ℕ → Fin 2) (input : ℕ → Bool × Fin 2) (N R : ℕ) :
    let pilot := blindTransportPilot old src transport N
    let start := N+N/2+blindTransportCut pilot N
    let hs : start ≤ 6*N := by have H := blindTransportCut_le pilot N; dsimp [start]; omega
    let e := fun j => blindBehavioralEntranceAt (F j) pilot start (6*N) hs
    let raw := fun i => (input i).2
    let allow := blindPhysicalTargetAllow k F e (N/2) N R (fun i => (input i).1)
    let slots := (N/2-5)/16
    let target := blindTargetWrite raw src slots (blindQualifiedTargetPermit raw src slots allow)
    let x := blindPhysicalWrittenTape k F old src transport input N R
    (∀ i < start, x i = pilot i) ∧ (∀ i < N/2, x (N+i) = src i) ∧
      (fun i => x (start+i)) = target := by
  intro pilot start hs e raw allow slots target x
  have he : x = blindStageVirtualTape old src transport target N := rfl
  rw [he]
  refine ⟨?_,?_,?_⟩
  · intro i hi
    change (if i < start then pilot i else target (i-start)) = pilot i
    exact ite_eq_left hi
  · exact (blindStageVirtual_streams old src transport target N).1
  · exact funext (blindStageVirtual_streams old src transport target N).2

/-- The finite slot-copy set only depends on the written prefix
ending at the last target letter. -/
theorem blindStageCopyTimes_prefix_eq {m : ℕ} (k : Fin m → ℕ) (F : ∀ j, FeedbackTable (k j))
    (x y : ℕ → Fin 2) (N start L R : ℕ) (hstart : toggleRun x start = (false,N+2))
    (hN : N+N/2 ≤ start) (hL : 16*(L/16)+5 ≤ N/2)
    (hxy : ∀ i < start+L, x i = y i) :
    blindStageCopyTimes k F x start R (L/16) = blindStageCopyTimes k F y start R (L/16) := by
  let slots := L/16
  have hsrc (i : ℕ) (hi : i < slots) : blindSlotSource x start i = blindSlotSource y start i := by
    unfold blindSlotSource
    exact congrArg Prod.snd (blindStage_toggle_eq x y _ (fun j hj =>
      hxy j (by unfold slots at hi; omega)))
  have hret (i : ℕ) (hi : i < slots) : blindSlotRetained x start i ↔ blindSlotRetained y start i := by
    let c := blindSlotSource x start i
    obtain ⟨ha,hcap,_⟩ := blindVirtualPhysical_slot x N (N/2) start slots hstart hL ⟨i,hi⟩
    have hc : c+2 < N+N/2 := by
      change c = N+blindVirtualCenter (fun j => x (start+j)) i at ha
      change blindVirtualCenter (fun j => x (start+j)) i+2 < N/2 at hcap
      omega
    unfold blindSlotRetained blindSlotGuard
    rw [← hsrc i hi]
    have hguard (j : ℕ) (hj : j ≤ 5) : x (start+16*i+j) = y (start+16*i+j) := hxy _ (by unfold slots at hi; omega)
    simp only [hxy (start+16*i+6) (by unfold slots at hi; omega)]
    change _ ∧ 2 ≤ c ∧ x (c-2) = 0 ∧ x (c-1) = 1 ∧ x (c+1) = 1 ∧ x (c+2) = 0 ↔
      _ ∧ 2 ≤ c ∧ y (c-2) = 0 ∧ y (c-1) = 1 ∧ y (c+1) = 1 ∧ y (c+2) = 0
    rw [hxy (c-2) (by omega),hxy (c-1) (by omega),hxy (c+1) (by omega),hxy (c+2) (by omega)]
    apply and_congr_left
    intro _
    apply and_congr_left
    intro _
    apply forall_congr'
    intro j
    apply forall_congr'
    intro hj
    rw [hguard j hj]
  have hperm (i : ℕ) (hi : i < slots) : blindRadiusPermit k F x start R i ↔ blindRadiusPermit k F y start R i := by
    unfold blindRadiusPermit
    rw [hsrc i hi]
    apply forall_congr'
    intro j
    rw [blindFeedback_prefix_eq (F j) x y (start+16*i+7) (fun l hl => hxy l (by unfold slots at hi; omega))]
  unfold blindStageCopyTimes
  congr 1
  ext i
  simp only [Finset.mem_filter,Finset.mem_range]
  constructor
  · rintro ⟨⟨hi,hr⟩,hp⟩
    exact ⟨⟨hi,(hret i hi).mp hr⟩,(hperm i hi).mp hp⟩
  · rintro ⟨⟨hi,hr⟩,hp⟩
    exact ⟨⟨hi,(hret i hi).mpr hr⟩,(hperm i hi).mpr hp⟩

/-- Every permitted copy in the stage is strictly before the
closing letter and no earlier than the target entrance. -/
theorem blindStageCopyTimes_bounds {m : ℕ} (k : Fin m → ℕ) (F : ∀ j, FeedbackTable (k j))
    (x : ℕ → Fin 2) (start L R i : ℕ) (hi : i ∈ blindStageCopyTimes k F x start R (L/16)) :
    start ≤ i ∧ i < start+L := by
  obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hi
  have H := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hj).1).1
  omega

end
end Agafonov.Algthermo.Heads
