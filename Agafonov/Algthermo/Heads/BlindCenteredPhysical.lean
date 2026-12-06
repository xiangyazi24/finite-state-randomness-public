module
public import Agafonov.Algthermo.Heads.BlindTargetCenteredMatch
@[expose] public section

/-!
# From the two maximal tests to the full closed stage

The fair pilot and centered target bounds hold at every
cutoff. The permitted source mean is zero before the target.
The closing zero adds at most one to the absolute centered
score, while preserving the earlier copy set.
-/

namespace Agafonov.Algthermo.Heads

open Algthermo
open scoped Classical BigOperators

noncomputable section

private theorem blindSum_Ico_shift (f : ℕ → ℝ) (a n : ℕ) :
    (∑ i ∈ Finset.Ico a (a+n), f i) = ∑ i ∈ Finset.range n, f (a+i) := by
  have he : Finset.Ico a (a+n) = (Finset.range n).image (fun i => a+i) := by
    ext j
    simp only [Finset.mem_Ico,Finset.mem_image,Finset.mem_range]
    constructor
    · rintro ⟨hj,hj'⟩
      exact ⟨j-a,by omega,by omega⟩
    · rintro ⟨i,hi,rfl⟩
      omega
  rw [he,Finset.sum_image (fun _ _ _ _ h => Nat.add_left_cancel h)]

/-- Good pilot and target maximal tests control the physical
centered score including the one closing zero. -/
theorem blindFiniteCentered_physical {m H N d : ℕ} (k : Fin m → ℕ) (F : ∀ j, FeedbackTable (k j))
    (hF : ∀ j, SourceBlind (F j)) (hH : N/2 ≤ H) (hd : 0 < d)
    (old : ℕ → Fin 2) (b R : ℕ) (coeff : (ℕ → Fin 2) → ℕ → ℝ)
    (hcoeff : ∀ x i, |coeff x i| ≤ 1)
    (hpref : ∀ x y n, (∀ i < n, x i = y i) → coeff x n = coeff y n)
    (z : BlindFiniteStageSample H N d) (V : ℝ) (hV : 0 ≤ V) :
    let L := N/2-5
    let src := finiteEmissionDraws z.1.2
    let transport := finiteEmissionDraws z.2
    let input := finiteEmissionDraws (fun i => blindUniformDraw b (z.1.1 i))
    let pilot := blindTransportPilot old src transport N
    let start := N+N/2+blindTransportCut pilot N
    let stop := start+L
    let x := blindPhysicalWrittenTape k F old src transport input N R
    let y (i : ℕ) := if i = stop then 0 else x i
    let C := blindStageCopyTimes k F y start R (L/16)
    let η := (b : ℝ)/d
    toggleRun x start = (false,N+2) →
    (∀ n ≤ N/2+4*N, |∑ i ∈ Finset.range n, coeff pilot (N+i)*bitSign (pilot (N+i))| ≤ V) →
    (∀ n ≤ L, |blindFiniteTargetTrace k F hH old b R coeff z n| ≤ V) →
    ∀ n, N ≤ n → n ≤ stop+1 →
      |∑ i ∈ Finset.Ico N n, coeff y i*
        (bitSign (y i)-blindSignedMean η y (fun i => (toggleRun y i).2) (fun i => i ∈ C) i)| ≤ 2*V+1 := by
  intro L src transport input pilot start stop x y C η hstart hp ht n hn hn'
  have hstart₀ : N+N/2 ≤ start := by unfold start; omega
  have hstart₁ : start-N ≤ N/2+4*N := by have H' := blindTransportCut_le pilot N; unfold start; omega
  have hxy (i : ℕ) (hi : i < stop) : x i = y i := by simp only [y,ite_eq_right (ne_of_lt hi)]
  have hcopy : blindStageCopyTimes k F x start R (L/16) = C := by
    by_cases hU : 5 ≤ N/2
    · have hL : 16*(L/16)+5 ≤ N/2 := by
        have H' := Nat.div_mul_le_self L 16
        unfold L at *
        omega
      exact blindStageCopyTimes_prefix_eq k F x y N start L R hstart hstart₀ hL hxy
    · have hz : L/16 = 0 := by unfold L; omega
      simp [C,hz,blindStageCopyTimes]
  let f (i : ℕ) := coeff y i*(bitSign (y i)-blindSignedMean η y (fun i => (toggleRun y i).2) (fun i => i ∈ C) i)
  let g (i : ℕ) := coeff x i*(bitSign (x i)-blindSignedMean η x (fun i => (toggleRun x i).2) (fun i => i ∈ C) i)
  have hfg (i : ℕ) (hi : i < stop) : f i = g i := by
    unfold f g
    rw [hpref x y i (fun j hj => hxy j (hj.trans hi)),hxy i hi]
    by_cases h : i ∈ C
    · have hxC : i ∈ blindStageCopyTimes k F x start R (L/16) := hcopy.symm ▸ h
      obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hxC
      have hflag : toggleGuard x (start+16*j+7) := by
        have H' := ((Finset.mem_filter.mp (Finset.mem_filter.mp hj).1).2).1
        unfold blindSlotGuard at H'
        unfold toggleGuard
        exact ⟨by omega,by simpa only [show start+16*j+7-3 = start+16*j+4 by omega] using H'.1 4 (by decide),
          by simpa only [show start+16*j+7-2 = start+16*j+5 by omega] using H'.1 5 le_rfl,
          by simpa only [show start+16*j+7-1 = start+16*j+6 by omega] using H'.2⟩
      have hs := (toggleGuardHoldsPosition x (start+16*j+7) hflag).2
      have hs' := congrArg Prod.snd (blindStage_toggle_eq x y (start+16*j+7)
        (fun l hl => hxy l (hl.trans hi)))
      unfold blindSignedMean
      rw [ite_eq_left h,ite_eq_left h]
      dsimp only
      rw [← hs',hxy _ (hs.trans hi)]
    · simp only [blindSignedMean,ite_eq_right h]
  obtain ⟨hpilot,_,_⟩ := blindPhysicalWritten_parts k F old src transport input N R
  have hpilot' : ∀ i < start, x i = pilot i := hpilot
  have hpre (t : ℕ) (ht₀ : N ≤ t) (ht₁ : t ≤ start) : |∑ i ∈ Finset.Ico N t, g i| ≤ V := by
    have he : N+(t-N) = t := Nat.add_sub_of_le ht₀
    rw [← he,blindSum_Ico_shift]
    have h := hp (t-N) (le_trans (Nat.sub_le_sub_right ht₁ _) hstart₁)
    have hs : (∑ i ∈ Finset.range (t-N), g (N+i)) =
        ∑ i ∈ Finset.range (t-N), coeff pilot (N+i)*bitSign (pilot (N+i)) := by
      apply Finset.sum_congr rfl
      intro i hi
      have hi' : N+i < start := by have H' := Finset.mem_range.mp hi; omega
      have hnot : N+i ∉ C := fun H' =>
        (not_le_of_gt hi') (blindStageCopyTimes_bounds k F y start L R _ H').1
      unfold g blindSignedMean
      rw [ite_eq_right hnot,sub_zero,hpilot' _ hi',hpref x pilot _ (fun j hj => hpilot' j (hj.trans hi'))]
    rw [hs]
    exact h
  have htar (t : ℕ) (ht₀ : start ≤ t) (ht₁ : t ≤ stop) : |∑ i ∈ Finset.Ico start t, g i| ≤ V := by
    have he : start+(t-start) = t := Nat.add_sub_of_le ht₀
    rw [← he,blindSum_Ico_shift]
    have h := ht (t-start) (by unfold stop at ht₁; omega)
    rw [blindFiniteTargetTrace_matches k F hF hH hd old b R coeff hpref z (t-start)
      (by unfold stop at ht₁; omega) hstart,hcopy] at h
    exact h
  have hbefore (t : ℕ) (ht₀ : N ≤ t) (ht₁ : t ≤ stop) : |∑ i ∈ Finset.Ico N t, f i| ≤ 2*V := by
    have he : (∑ i ∈ Finset.Ico N t, f i) = ∑ i ∈ Finset.Ico N t, g i :=
      Finset.sum_congr rfl (fun i hi => hfg i ((Finset.mem_Ico.mp hi).2.trans_le ht₁))
    rw [he]
    by_cases h : t ≤ start
    · exact (hpre t ht₀ h).trans (by linarith)
    · have hst : start ≤ t := le_of_not_ge h
      have hs : N ≤ start := by omega
      rw [← Finset.sum_Ico_consecutive g hs hst]
      exact (abs_add_le _ _).trans (by linarith only [hpre start hs le_rfl,htar t hst ht₁])
  change |∑ i ∈ Finset.Ico N n, f i| ≤ _
  by_cases h : n ≤ stop
  · exact (hbefore n hn h).trans (by linarith)
  · have he : n = stop+1 := by omega
    rw [he,← Finset.sum_Ico_consecutive f (show N ≤ stop by unfold stop; omega) (Nat.le_succ stop)]
    have hs : ∑ i ∈ Finset.Ico stop (stop+1), f i = f stop := by rw [show Finset.Ico stop (stop+1) = {stop} by simp]; simp
    rw [hs]
    have hnot : stop ∉ C := fun H' => (lt_irrefl stop) (blindStageCopyTimes_bounds k F y start L R stop H').2
    have hs' : |f stop| ≤ 1 := by
      unfold f blindSignedMean
      rw [ite_eq_right hnot,sub_zero,abs_mul]
      have hsign : |bitSign (y stop)| = 1 := by generalize y stop = a; fin_cases a <;> norm_num [bitSign]
      rw [hsign,mul_one]
      exact hcoeff _ _
    exact (abs_add_le _ _).trans (add_le_add (hbefore stop (by unfold stop; omega) le_rfl) hs')

end
end Agafonov.Algthermo.Heads
