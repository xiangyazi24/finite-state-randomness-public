module
public import Agafonov.Algthermo.Heads.BlindRadiusPermission
public import Agafonov.Algthermo.Heads.BlindStageDisparity
@[expose] public section

/-!
# Endpoint correlation from permitted blind copies

The restricted blind separator (§2.5) converts its finite
slot supply to an explicit correlation per physical stage.
Each permitted qualified copy contributes its bias. The
remaining signed score has the centered bound for the same
finite experiment.
-/

namespace Agafonov.Algthermo.Heads

open Algthermo
open scoped BigOperators Classical

noncomputable section

/-- The finite set of physical target positions whose pre-read
source requests pass the guard, flank and radius tests. -/
def blindStageCopyTimes {m : ℕ} (k : Fin m → ℕ) (F : ∀ h, FeedbackTable (k h))
    (x : ℕ → Fin 2) (start R n : ℕ) : Finset ℕ :=
  (((Finset.range n).filter (blindSlotRetained x start)).filter (blindRadiusPermit k F x start R)).image
    (fun i => start+16*i+7)

/-- A stage of the permitted length with enough retained slots
and a small centered score gives the exact finite correlation
budget needed by the delayed diagonal. -/
theorem blindStage_correlation_gain {m : ℕ} (k : Fin m → ℕ) (F : ∀ h, FeedbackTable (k h))
    (x : ℕ → Fin 2) (N start L R E : ℕ) (hN : N ≤ start) (hE : start+L ≤ E)
    (hL : 32 ≤ L) (hcap : E-N ≤ 13*L) (η : ℝ) (hη : 0 ≤ η) :
    let n := L/16
    let T := (Finset.range n).filter (blindSlotRetained x start)
    let O (h : Fin m) := (Finset.range n).filter (fun i => ¬ blindRadiusAway R
      (feedbackRun (F h) x (start+16*i+7)).1 (blindSlotSource x start i))
    let C := blindStageCopyTimes k F x start R n
    let source (i : ℕ) := (toggleRun x i).2
    let φ (i : ℕ) := if toggleGuard x i then bitSign (x (source i)) else 0
    (n : ℝ)/8192 ≤ T.card → (∑ h, ((O h).card : ℝ)) ≤ (n : ℝ)/16384 →
    -η*(L : ℝ)/(2:ℝ)^20 ≤
      (∑ i ∈ Finset.Ico N E, φ i*(bitSign (x i)-blindSignedMean η x source (fun a => a ∈ C) i)) →
    (η/(2:ℝ)^20/26)*((E : ℝ)-N) ≤ toggleCorrelation x E-toggleCorrelation x N := by
  intro n T O C source φ hsupply hloss hcenter
  let A := T.filter (blindRadiusPermit k F x start R)
  have hcard : C.card = A.card := by
    unfold C blindStageCopyTimes
    exact Finset.card_image_of_injective _ (fun a b hb => by omega)
  have hslots : (n : ℝ)/16384 ≤ (C.card : ℝ) := by
    have hn := blindRadius_permitted_card k F x start R n
    change T.card ≤ A.card+∑ h, (O h).card at hn
    have H : (T.card : ℝ) ≤ (A.card : ℝ)+∑ h, ((O h).card : ℝ) := by exact_mod_cast hn
    rw [hcard]
    linarith only [hsupply,hloss,H]
  have hC : C ⊆ Finset.Ico N E := by
    intro j hj
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hj
    have hi' := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).1
    have hle : 16*n ≤ L := by unfold n; omega
    exact Finset.mem_Ico.mpr ⟨by omega,by omega⟩
  have hguard (j : ℕ) (_ : j ∈ Finset.Ico N E) (hj : j ∈ C) : toggleGuard x j := by
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hj
    have H := ((Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2).1
    change (∀ v ≤ 5, x (start+16*i+v) = 0) ∧ x (start+16*i+6) = 1 at H
    unfold toggleGuard
    exact ⟨by omega,by simpa only [show start+16*i+7-3 = start+16*i+4 by omega] using H.1 4 (by decide),
      by simpa only [show start+16*i+7-2 = start+16*i+5 by omega] using H.1 5 le_rfl,
      by simpa only [show start+16*i+7-1 = start+16*i+6 by omega] using H.2⟩
  have hfilter (d : DecidablePred (fun i : ℕ => i ∈ C)) :
      @Finset.filter ℕ (fun i => i ∈ C) d (Finset.Ico N E) = C := by
    ext i
    simp only [Finset.mem_filter]
    exact and_iff_right_of_imp (hC (x := i))
  have hscore := blindToggle_interval_split x N E (hN.trans (by omega)) η (fun a => a ∈ C) hguard
  dsimp only at hscore
  rw [hfilter] at hscore
  rw [hscore]
  have hsize : (L : ℝ) ≤ 32*(n : ℝ) := by
    exact_mod_cast (show L ≤ 32*(L/16) by omega)
  have hbudget : ((E : ℝ)-N) ≤ 13*(L : ℝ) := by
    have H : ((E-N : ℕ) : ℝ) ≤ 13*(L : ℝ) := by exact_mod_cast hcap
    rwa [Nat.cast_sub (hN.trans (by omega))] at H
  have hcopy : η*(L : ℝ)/524288 ≤ η*(C.card : ℝ) := by
    calc
      _ ≤ η*(32*(n : ℝ))/524288 :=
        div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left hsize hη) (by norm_num)
      _ = η*((n : ℝ)/16384) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hslots hη
  change η/(2:ℝ)^20/26*((E : ℝ)-N) ≤
    (∑ i ∈ Finset.Ico N E,
      φ i*(bitSign (x i)-blindSignedMean η x source (fun a => a ∈ C) i)) +
    η*(C.card : ℝ)
  norm_num only [show (2 : ℝ)^20 = 1048576 by norm_num] at hcenter ⊢
  calc
    _ ≤ η/1048576/26*(13*(L : ℝ)) :=
      mul_le_mul_of_nonneg_left hbudget (by positivity)
    _ = η*(L : ℝ)/2097152 := by ring
    _ ≤ η*(L : ℝ)/1048576 :=
      div_le_div_of_nonneg_left (by positivity) (by norm_num) (by norm_num)
    _ = -η*(L : ℝ)/1048576 + η*(L : ℝ)/524288 := by ring
    _ ≤ _ := add_le_add hcenter hcopy

end
end Agafonov.Algthermo.Heads
