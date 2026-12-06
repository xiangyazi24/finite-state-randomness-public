module
public import Agafonov.Algthermo.Heads.BlindBlockRecords
public import Agafonov.Algthermo.Heads.BlindStageGain
public import Agafonov.Algthermo.Heads.BlindVisibilityFiber
@[expose] public section

/-!
# The visibility coefficient of a physical blind record test

The restricted blind separator (§2.4) counts a permitted
copy with its full preleader record. At a visible source center
that coefficient can be evaluated with the entire source
interval replaced by prescribed letters in the trailer tape.
-/

namespace Agafonov.Algthermo.Heads

open Algthermo
open scoped Classical

noncomputable section

/-- The record and supplied noncopy conditions select the signed
coefficient without querying the current source-center sign. -/
def blindVisibilityRecordTest {m H l : ℕ} (k : Fin m → ℕ) (F : ∀ j, FeedbackTable (k j))
    (e : ∀ j, BlindBehavioralEntrance (k j) H) (j : Fin m) (w : FeedbackWindow l) (b : Fin 2)
    (old : ℕ → Fin 2) (N start R cutoff c t : ℕ) (p : List (Fin 2)) (qualified : Bool) : ℝ :=
  if t < cutoff ∧ l ≤ t ∧ qualified = true ∧ blindBehavioralPermit k F e R (N+c) p ∧
      blindReplayRecords (F j) ((e j).1.val,((e j).2.1.val,(e j).2.2)) (blindWordTape p)
        (blindRecordReplayTape start old p) l t = w
  then -bitSign b/2 else 0

/-- The proposed coefficient is uniformly bounded for every
guessed entrance, even when the supplied tape does not match. -/
theorem blindVisibilityRecordTest_abs {m H l : ℕ} (k : Fin m → ℕ) (F : ∀ j, FeedbackTable (k j))
    (e : ∀ j, BlindBehavioralEntrance (k j) H) (j : Fin m) (w : FeedbackWindow l) (b : Fin 2)
    (old : ℕ → Fin 2) (N start R cutoff c t : ℕ) (p : List (Fin 2)) (q : Bool) :
    |blindVisibilityRecordTest k F e j w b old N start R cutoff c t p q| ≤ 1 := by
  unfold blindVisibilityRecordTest
  split
  · fin_cases b <;> norm_num [bitSign]
  · norm_num

/-- A matching guarded request reproduces the physical signed
visibility summand, using an outside-interval reconstruction. -/
theorem blindVisibilityRecordTest_matches {m H l : ℕ} (k : Fin m → ℕ) (F : ∀ j, FeedbackTable (k j))
    (hF : ∀ j, SourceBlind (F j)) (j : Fin m) (w : FeedbackWindow l) (b : Fin 2)
    (x old : ℕ → Fin 2) (N start R cutoff i a d c : ℕ) (hH : start ≤ H) (hl : l < R)
    (hl' : l ≤ 16*i+7) (hcut : 16*i+7 < cutoff) (haddr : blindSlotSource x start i = N+c)
    (hc : a ≤ c ∧ c ≤ d) (hwidth : d-a ≤ R)
    (hold : ∀ z < start, z < N+a ∨ N+d < z → old z = x z) (q : Bool) (hq :
      q = true ↔ blindSlotRetained x start i) :
    let e := fun j => blindBehavioralEntranceAt (F j) x start H hH
    let t := 16*i+7
    let p := prefixList (fun v => x (start+v)) t
    blindVisibilityRecordTest k F e j w b old N start R cutoff c t p q*
        kernelLetterSign (x (N+c)) =
      if blindSlotRetained x start i ∧ blindRadiusPermit k F x start R i ∧
        priorRecords l (feedbackRun (F j) x (start+t)).2 = w
      then (bitSign b/2)*bitSign (x (N+c)) else 0 := by
  intro e t p
  have hpermit : blindBehavioralPermit k F e R (N+c) p ↔ blindRadiusPermit k F x start R i := by
    rw [← haddr]
    exact blindBehavioralPermit_matches k F hF x start H R i hH
  have hsign : kernelLetterSign (x (N+c)) = -bitSign (x (N+c)) := by
    generalize x (N+c) = z
    fin_cases z <;> norm_num [bitSign,kernelLetterSign]
  by_cases hr : blindRadiusPermit k F x start R i
  · have he := blindRecordReplay_matches k F hF x old start R i (N+a) (N+d) l j hl hl'
      (by rw [haddr]; omega) (by omega) hr hold
    unfold blindVisibilityRecordTest
    change (if t < cutoff ∧ l ≤ t ∧ q = true ∧ blindBehavioralPermit k F e R (N+c) p ∧
      blindReplayRecords (F j) ((feedbackRun (F j) x start).1,blindDriftStateOf (F j) x start)
        (blindWordTape p) (blindRecordReplayTape start old p) l t = w
      then -bitSign b/2 else 0)*_ = _
    have htcut : t < cutoff := hcut
    have htl : l ≤ t := hl'
    have he' : blindReplayRecords (F j)
        ((feedbackRun (F j) x start).1,blindDriftStateOf (F j) x start)
        (blindWordTape p) (blindRecordReplayTape start old p) l t =
        priorRecords l (feedbackRun (F j) x (start+t)).2 := he
    simp only [htcut,htl,hq,hpermit,hr,true_and,he',hsign]
    split <;> ring
  · simp only [blindVisibilityRecordTest,hpermit,hr,false_and,and_false,ite_false,zero_mul]

/-- The pilot produced from the prescribed outside letters
agrees with the actual pilot off the entire physical block. -/
theorem blindVisibility_pilot_outside (old src transport : ℕ → Fin 2) (N H a R r : ℕ)
    (hH : N/2 ≤ H) (v : blindResidueOutside H a R r → Fin 2)
    (hv : ∀ c : blindResidueOutside H a R r, v c = src c.val) :
    ∀ p, p < N+a ∨ N+a+R ≤ p →
      blindTransportPilot old (blindResidueOutsideTape H a R r v) transport N p =
        blindTransportPilot old src transport N p := by
  intro p hp
  by_cases hN : p < N
  · simp only [blindTransportPilot,ite_eq_left hN]
  · by_cases hsrc : p < N+N/2
    · have hc : p-N ∈ blindResidueOutside H a R r := by
        apply Finset.mem_filter.mpr
        exact ⟨Finset.mem_range.mpr (by omega),fun ht => by omega⟩
      simp only [blindTransportPilot,ite_eq_right hN,ite_eq_left hsrc,blindResidueOutsideTape,dite_eq_left hc,hv]
    · simp only [blindTransportPilot,ite_eq_right hN,ite_eq_right hsrc]

/-- A raw candidate on a guard-neutral written target has the
same address and retention test as the physical candidate. -/
theorem blindVisibility_candidate_matches (x raw src : ℕ → Fin 2) (N start L slots t c : ℕ)
    (hstart : toggleRun x start = (false,N+2)) (hL : 16*slots+5 ≤ L)
    (hsrc : ∀ b < L, x (N+b) = src b)
    (htoggle : ∀ n, toggleRun (fun j => x (start+j)) n = toggleRun raw n)
    (hguard : ∀ i, blindSlotGuard (fun j => x (start+j)) 0 i ↔ blindSlotGuard raw 0 i)
    (hreq : blindTargetSourceAt raw slots t = some c) :
    ∃ i : Fin slots, t = 16*i.val+7 ∧ blindSlotSource x start i.val = N+c ∧ c+2 < L ∧
      (blindFlankQualified src c = true ↔ blindSlotRetained x start i.val) := by
  obtain ⟨i,hi,ht,hg,hc⟩ := blindTargetSourceAt_some raw slots t c hreq
  let v (j : ℕ) := x (start+j)
  have hcenter : blindVirtualCenter v i = c := by
    rw [hc]
    unfold blindVirtualCenter blindSlotSource
    rw [htoggle]
  obtain ⟨ha,hL₀,hret⟩ := blindVirtualPhysical_slot x N L start slots hstart hL ⟨i,hi⟩
  change blindSlotSource x start i = N+blindVirtualCenter v i at ha
  change blindVirtualCenter v i+2 < L at hL₀
  rw [hcenter] at ha hL₀
  refine ⟨⟨i,hi⟩,ht,ha,hL₀,?_⟩
  rw [hret]
  simp only [blindVirtualRetained,blindVirtualGuards,Finset.mem_filter,Finset.mem_univ,true_and]
  change blindFlankQualified src c = true ↔ blindSlotGuard v 0 i ∧
    blindFlankQualified (fun b => x (N+b)) (blindVirtualCenter v i) = true
  rw [hcenter,hguard i]
  simp only [hg,true_and]
  have hc₀ : 2 ≤ c := by rw [hc]; unfold blindVirtualCenter; omega
  rw [blindFlankQualified_iff _ _ hc₀,blindFlankQualified_iff _ _ hc₀]
  rw [hsrc (c-2) (by omega),hsrc (c-1) (by omega),hsrc (c+1) (by omega),hsrc (c+2) hL₀]

end
end Agafonov.Algthermo.Heads
