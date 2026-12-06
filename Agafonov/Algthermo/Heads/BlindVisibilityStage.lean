module
public import Agafonov.Algthermo.Heads.BlindVisibilityRecords
public import Agafonov.Algthermo.Heads.BlindVisibilityCenters
public import Agafonov.Algthermo.Heads.BlindStageCoefficients
@[expose] public section

/-!
# Assembling the record visibility bound on one physical stage

The restricted separator (§2.4) charges every visible
source sign to its unique interval and residue. The short
initial target history contributes only a fixed record-order
charge at every partial stage cutoff.
-/

namespace Agafonov.Algthermo.Heads

open Algthermo
open scoped BigOperators Classical

noncomputable section

/-- A prescribed visibility test uses the physical pilot
off the withheld source residue and the guessed entrance
at the start of the target. -/
def blindStageVisibilityTest {m M l : ℕ} (k : Fin m → ℕ) (F : ∀ j, FeedbackTable (k j))
    (e : ∀ j, BlindBehavioralEntrance (k j) M) (j : Fin m) (w : FeedbackWindow l) (b : Fin 2)
    (old transport : ℕ → Fin 2) (N start cutoff H a R r : ℕ)
    (v : blindResidueOutside H a R r → Fin 2) : ℕ → ℕ → List (Fin 2) → Bool → ℝ :=
  blindVisibilityRecordTest k F e j w b
    (blindTransportPilot old (blindResidueOutsideTape H a R r v) transport N) N start R cutoff

/-- The combined source visibility contribution of every
actual test cutoff is controlled by its fixed-interval sums. -/
theorem blindStageVisibility_charge {m M l : ℕ} (k : Fin m → ℕ) (F : ∀ j, FeedbackTable (k j))
    (hF : ∀ j, SourceBlind (F j)) (j : Fin m) (w : FeedbackWindow l) (b : Fin 2)
    (x old src transport raw : ℕ → Fin 2) (N start cutoff H R S slots : ℕ)
    (hstart : toggleRun x start = (false,N+2)) (hM : start ≤ M) (hl : l < R)
    (hL : 16*slots+5 ≤ N/2) (hH : N/2 ≤ H) (hS : N/2 ≤ S*R)
    (hsrc : ∀ i < N/2, x (N+i) = src i)
    (hpilot : ∀ i < start, x i = blindTransportPilot old src transport N i)
    (allow : List (Fin 2) → ℕ → ℕ → Bool)
    (hwrite : (fun i => x (start+i)) =
      blindTargetWrite raw src slots (blindQualifiedTargetPermit raw src slots allow))
    (B : ℝ) :
    let e := fun j => blindBehavioralEntranceAt (F j) x start M hM
    (∀ a < S, ∀ r < 3,
      |∑ i ∈ Finset.range (blindResidueLength R r),
        blindBlockCoefficient (a*R) R r slots src raw allow
          (blindStageVisibilityTest k F e j w b old transport N start cutoff H (a*R) R r
            (fun c => src c.val)) (fun i => src (blindResidueAddress (a*R) r i)) i *
          kernelLetterSign (src (blindResidueAddress (a*R) r i))| ≤ B) →
    |∑ i ∈ (blindStageCopyTimes k F x start R slots).filter (fun t => start+l ≤ t ∧ t < start+cutoff),
      blindRecordCoefficient (F j) w b x i*bitSign (x (toggleRun x i).2)| ≤ 3*(S : ℝ)*B := by
  intro e hbudget
  let φ (t : ℕ) := blindRecordCoefficient (F j) w b x (start+t)
  let T := blindStageCopyTimes k F x start R slots
  let f (t c : ℕ) : ℝ :=
    if l ≤ t ∧ t < cutoff ∧ start+t ∈ T then φ t*bitSign (src c) else 0
  have htoggle : ∀ n, toggleRun (fun i => x (start+i)) n = toggleRun raw n := by
    rw [hwrite]
    exact blindTargetWrite_toggle_eq raw src slots _
  have hguard : ∀ i, blindSlotGuard (fun j => x (start+j)) 0 i ↔ blindSlotGuard raw 0 i := by
    rw [hwrite]
    exact blindTargetWrite_guard_eq raw src slots _
  have hcan (t c : ℕ) (hc : blindTargetSourceAt raw slots t = some c) :=
    blindVisibility_candidate_matches x raw src N start (N/2) slots t c hstart hL hsrc htoggle hguard hc
  have hmem (i : Fin slots) : start+(16*i.val+7) ∈ T ↔
      blindSlotRetained x start i.val ∧ blindRadiusPermit k F x start R i.val := by
    unfold T blindStageCopyTimes
    constructor
    · intro Ht
      obtain ⟨v,hv,hv'⟩ := Finset.mem_image.mp Ht
      obtain ⟨hv,hperm⟩ := Finset.mem_filter.mp hv
      obtain ⟨_,hret⟩ := Finset.mem_filter.mp hv
      have he : v = i.val := by omega
      subst v
      exact ⟨hret,hperm⟩
    · rintro ⟨hret,hperm⟩
      exact Finset.mem_image.mpr ⟨i.val,Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr i.isLt,hret⟩,hperm⟩,by omega⟩
  have hpiece (a : ℕ) (ha : a < S) (r : ℕ) (hr : r < 3) :
      |∑ c ∈ (Finset.Ico (a*R) (a*R+R)).filter (fun c => (c-a*R)%3 = r),
        blindCenterContribution raw slots f c| ≤ B := by
    let test := blindStageVisibilityTest k F e j w b old transport N start cutoff H (a*R) R r
      (fun c => src c.val)
    rw [blindCenterContribution_residue_eq (a*R) R r slots hr src raw allow test f]
    · exact hbudget a ha r hr
    · intro t c hc hreq
      obtain ⟨_,_,_,_,he⟩ := blindTargetSourceAt_some raw slots t c hreq
      have hmin : 2 ≤ c := by rw [he]; unfold blindVirtualCenter; omega
      omega
    · intro t c hlow hhigh _ _ hreq
      obtain ⟨i,ht,haddr,hc,hqual⟩ := hcan t c hreq
      let d := a*R+R-1
      have hd : c ≤ d := by dsimp [d]; omega
      have hold (p : ℕ) (hp : p < start) (hout : p < N+a*R ∨ N+d < p) :
          blindTransportPilot old (blindResidueOutsideTape H (a*R) R r (fun c => src c.val)) transport N p = x p := by
        rw [hpilot p hp]
        exact blindVisibility_pilot_outside old src transport N H (a*R) R r hH _ (fun _ => rfl) p (by
          dsimp [d] at hout
          omega)
      rw [← hwrite]
      by_cases hprefix : l ≤ t ∧ t < cutoff
      · rw [ht] at hprefix ⊢
        have he := blindVisibilityRecordTest_matches k F hF j w b x _ N start R cutoff i.val
          (a*R) d c hM hl hprefix.1 hprefix.2 haddr ⟨hlow,hd⟩ (by dsimp [d]; omega) hold
          (blindFlankQualified src c) hqual
        dsimp only at he
        rw [hsrc c (by omega)] at he
        unfold test blindStageVisibilityTest f φ blindRecordCoefficient
        rw [he]
        by_cases hm : start+(16*i.val+7) ∈ T
        · have hboth := (hmem i).1 hm
          by_cases hrec : priorRecords l (feedbackRun (F j) x (start+(16*i.val+7))).2 = w <;>
            simp [hprefix.1,hprefix.2,hm,hboth.1,hboth.2,hrec]
        · have hnot : ¬ (blindSlotRetained x start i.val ∧ blindRadiusPermit k F x start R i.val ∧
              priorRecords l (feedbackRun (F j) x (start+(16*i.val+7))).2 = w) :=
            fun h => hm ((hmem i).2 ⟨h.1,h.2.1⟩)
          simp [hprefix.1,hprefix.2,hm,hnot]
      · have hno : ¬ (l ≤ t ∧ t < cutoff ∧ start+t ∈ T) :=
          fun h => hprefix ⟨h.1,h.2.1⟩
        rw [show f t c = 0 from ite_eq_right hno]
        unfold test blindStageVisibilityTest blindVisibilityRecordTest
        rw [ite_eq_right (fun h => hprefix ⟨h.2.1,h.1⟩),zero_mul]
  have hsum := blindVisibility_residue_charge R S (blindCenterContribution raw slots f) B hpiece
  rw [blindCenterContribution_sum] at hsum
  let U := (Finset.range (16*slots)).filter (fun t => l ≤ t ∧ t < cutoff ∧ start+t ∈ T)
  have hU : U.image (fun t => start+t) = T.filter (fun t => start+l ≤ t ∧ t < start+cutoff) := by
    ext i
    constructor
    · intro hi
      obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hi
      have Ht := (Finset.mem_filter.mp ht).2
      exact Finset.mem_filter.mpr ⟨Ht.2.2,by omega⟩
    · intro hi
      obtain ⟨ht,hbounds⟩ := Finset.mem_filter.mp hi
      obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp ht
      have hv' := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hv).1).1
      refine Finset.mem_image.mpr ⟨16*v+7,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
        ?_⟩,by omega⟩
      refine ⟨by omega,by omega,?_⟩
      rw [← Nat.add_assoc]
      exact Finset.mem_image_of_mem _ hv
  rw [← hU,Finset.sum_image (fun _ _ _ _ h => Nat.add_left_cancel h)]
  refine le_trans (le_of_eq ?_) hsum
  congr 1
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro t ht
  by_cases h : l ≤ t ∧ t < cutoff ∧ start+t ∈ T
  · rw [ite_eq_left h]
    obtain ⟨i,hi,he⟩ := Finset.mem_image.mp h.2.2
    have hguard₀ := ((Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2).1
    have hi' := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).1
    have hraw := (hguard i).mp (by simpa only [blindSlotGuard,Nat.zero_add,Nat.add_assoc] using hguard₀)
    have ht' : t = 16*i+7 := by omega
    let c := blindVirtualCenter raw i
    have hc : blindTargetSourceAt raw slots t = some c := by
      unfold blindTargetSourceAt
      rw [ite_eq_left ⟨by omega,by omega,by simpa only [show t/16 = i by omega] using hraw⟩]
      rw [show t/16 = i by omega]
    obtain ⟨j',hj',haddr,hcap,_⟩ := hcan t c hc
    rw [hc,Option.elim_some,ite_eq_left (by omega : c < S*R)]
    unfold f
    rw [ite_eq_left h]
    rw [← hsrc c (by omega)]
    dsimp only [φ]
    change _ * bitSign (x (toggleRun x (start+t)).2) =
      _ * bitSign (x (N+c))
    rw [← haddr,hj']
    simp only [blindSlotSource,Nat.add_assoc]
  · rw [ite_eq_right h]
    cases blindTargetSourceAt raw slots t <;> simp [f,h]

end
end Agafonov.Algthermo.Heads
