module
public import Agafonov.Algthermo.Heads.BlindFiniteVisibility
public import Agafonov.Algthermo.Heads.BlindWrittenPrefix
@[expose] public section

/-!
# Uniform visibility over the physical stage interfaces

The fixed visibility tests are unioned over the guessed
entrance, start, record and cutoff, and over the source
interval and residue. The actual stage may choose all of
these afterwards. Their summed charge is a bound on the
full physical record visibility.
-/

namespace Agafonov.Algthermo.Heads

open Algthermo MeasureTheory
open scoped ENNReal BigOperators Classical

noncomputable section

/-- A finite family of all visibility failure interfaces. -/
def blindStageVisibilityBad {m H N d : ℕ} (k l : Fin m → ℕ) (F : ∀ j, FeedbackTable (k j))
    (w : ∀ j, FeedbackWindow (l j)) (letter : Fin m → Fin 2) (old : ℕ → Fin 2) (b K S : ℕ) :
    Set (BlindFiniteStageSample H N d) :=
  {z | ∃ e : ∀ j, BlindBehavioralEntrance (k j) (6*N), ∃ j : Fin m,
    ∃ start ≤ 6*N, ∃ cutoff ≤ N/2-5+1, ∃ a < S, ∃ r < 3,
      (K : ℝ)^3 < |blindFiniteVisibilitySum k F e j (w j) (letter j) old b
        start cutoff (a*K^4) (K^4) r z|}

/-- The complete visibility union has a polynomial interface
factor and the source residue exponential tail. -/
theorem blindStageVisibility_uniform {m H N d : ℕ} (k l : Fin m → ℕ) (F : ∀ j, FeedbackTable (k j))
    (w : ∀ j, FeedbackWindow (l j)) (letter : Fin m → Fin 2) (old : ℕ → Fin 2) (b K S : ℕ)
    (hd : 0 < d) (hK : 2 ≤ K) (hH : S*K^4+2 ≤ H) :
    letI : Nonempty (Fin (2*d)) := ⟨⟨0,by omega⟩⟩
    finiteUniformLaw (BlindFiniteStageSample H N d) (blindStageVisibilityBad k l F w letter old b K S) ≤
      (Fintype.card (∀ j, BlindBehavioralEntrance (k j) (6*N)) : ℝ≥0∞)*(m : ℝ≥0∞)*
        ((6*N+1 : ℕ) : ℝ≥0∞)*((N/2-5+2 : ℕ) : ℝ≥0∞)*(S : ℝ≥0∞)*3*
        (2*(K^4+1 : ℕ) : ℝ≥0∞)*ENNReal.ofReal (Real.exp (-(K : ℝ)^2/2)) := by
  let : Nonempty (Fin (2*d)) := ⟨⟨0,by omega⟩⟩
  let I := (∀ j, BlindBehavioralEntrance (k j) (6*N)) × Fin m × Fin (6*N+1) ×
      Fin (N/2-5+2) × Fin S × Fin 3
  let E (θ : I) : Set (BlindFiniteStageSample H N d) :=
    {z | (K : ℝ)^3 < |blindFiniteVisibilitySum k F θ.1 θ.2.1 (w θ.2.1) (letter θ.2.1)
      old b θ.2.2.1.val θ.2.2.2.1.val (θ.2.2.2.2.1.val*K^4) (K^4) θ.2.2.2.2.2.val z|}
  let μ := finiteUniformLaw (BlindFiniteStageSample H N d)
  let B := (2*(K^4+1 : ℕ) : ℝ≥0∞)*ENNReal.ofReal (Real.exp (-(K : ℝ)^2/2))
  have hsub : blindStageVisibilityBad (H := H) (N := N) (d := d) k l F w letter old b K S ⊆ ⋃ θ, E θ := by
    rintro z ⟨e,j,start,hs,cutoff,hc,a,ha,r,hr,hz⟩
    exact Set.mem_iUnion.mpr ⟨(e,j,⟨start,by omega⟩,⟨cutoff,by omega⟩,⟨a,ha⟩,⟨r,hr⟩),hz⟩
  have hrow (θ : I) : μ (E θ) ≤ B := by
    have ha := θ.2.2.2.2.1.isLt
    have H' := Nat.mul_le_mul_right (K^4) (Nat.succ_le_of_lt ha)
    rw [Nat.succ_mul] at H'
    exact blindFiniteVisibility_scale_tail k F θ.1 θ.2.1 (w θ.2.1) (letter θ.2.1) old b hd
      θ.2.2.1.val θ.2.2.2.1.val (θ.2.2.2.2.1.val*K^4) K θ.2.2.2.2.2.val hK
      (by omega) θ.2.2.2.2.2.isLt
  calc
    _ ≤ ∑ θ, μ (E θ) := (measure_mono hsub).trans (measure_iUnion_fintype_le _ _)
    _ ≤ ∑ _θ : I, B := Finset.sum_le_sum (fun θ _ => hrow θ)
    _ = _ := by
      simp only [I,B,Fintype.card_prod,Fintype.card_fin,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.cast_mul]
      norm_num only [Nat.cast_ofNat]
      ring

/-- Every actual record visibility sum on the closed physical
stage is bounded by the uniform residue charge. -/
theorem blindStageVisibility_actual {m H N d : ℕ} (k l : Fin m → ℕ) (F : ∀ j, FeedbackTable (k j))
    (hF : ∀ j, SourceBlind (F j)) (w : ∀ j, FeedbackWindow (l j)) (letter : Fin m → Fin 2)
    (old : ℕ → Fin 2) (b K S : ℕ) (hK : 2 ≤ K) (hH : N/2 ≤ H) (hS : N/2 ≤ S*K^4)
    (hl : ∀ j, l j < K^4) (z : BlindFiniteStageSample H N d)
    (hgood : z ∉ blindStageVisibilityBad k l F w letter old b K S) :
    let L := N/2-5
    let src := finiteEmissionDraws z.1.2
    let transport := finiteEmissionDraws z.2
    let input := finiteEmissionDraws (fun i => blindUniformDraw b (z.1.1 i))
    let pilot := blindTransportPilot old src transport N
    let start := N+N/2+blindTransportCut pilot N
    let x := blindPhysicalWrittenTape k F old src transport input N (K^4)
    let y (i : ℕ) := if i = start+L then 0 else x i
    let C := blindStageCopyTimes k F y start (K^4) (L/16)
    toggleRun x start = (false,N+2) →
    ∀ j n, N ≤ n → n ≤ start+L+1 →
      |∑ i ∈ C.filter (fun t => start+l j ≤ t ∧ t < n),
        blindRecordCoefficient (F j) (w j) (letter j) y i*bitSign (y (toggleRun y i).2)| ≤
          3*(S : ℝ)*(K : ℝ)^3 := by
  intro L src transport input pilot start x y C hstart j n hn hn'
  have hs : start ≤ 6*N := by have H' := blindTransportCut_le pilot N; unfold start; omega
  let e := fun j => blindBehavioralEntranceAt (F j) pilot start (6*N) hs
  let raw := fun i => (input i).2
  let allow := blindPhysicalTargetAllow k F e (N/2) N (K^4) (fun i => (input i).1)
  obtain ⟨hpilot,hsrc,hwrite⟩ := blindPhysicalWritten_parts k F old src transport input N (K^4)
  have he : (fun j => blindBehavioralEntranceAt (F j) x start (6*N) hs) = e := by
    funext j
    exact blindBehavioralEntrance_prefix_eq (F j) x pilot start _ hs hpilot
  by_cases hU : N/2 < 5
  · have hz : L/16 = 0 := by unfold L; omega
    have hC₀ : C = ∅ := by simp [C,hz,blindStageCopyTimes]
    rw [hC₀,Finset.filter_empty,Finset.sum_empty,abs_zero]
    positivity
  have hL : 16*(L/16)+5 ≤ N/2 := by unfold L; omega
  have hxy (i : ℕ) (hi : i < start+L) : x i = y i := by simp only [y,ite_eq_right (ne_of_lt hi)]
  have hC : blindStageCopyTimes k F x start (K^4) (L/16) = C :=
    blindStageCopyTimes_prefix_eq k F x y N start L (K^4) hstart (by unfold start; omega) hL hxy
  by_cases hnstart : start ≤ n
  · let cutoff := n-start
    have hcutoff : cutoff ≤ L+1 := by unfold cutoff; omega
    have hc : start+cutoff = n := Nat.add_sub_of_le hnstart
    have hbudget (a : ℕ) (ha : a < S) (r : ℕ) (hr : r < 3) :
        |blindFiniteVisibilitySum k F e j (w j) (letter j) old b start cutoff (a*K^4) (K^4) r z| ≤ (K : ℝ)^3 := by
      by_contra! h
      exact hgood ⟨e,j,start,hs,cutoff,hcutoff,a,ha,r,hr,h⟩
    have H' := blindStageVisibility_charge k F hF j (w j) (letter j) x old src transport raw N start cutoff H (K^4) S
      (L/16) hstart hs (hl j) hL hH hS hsrc hpilot allow hwrite ((K : ℝ)^3)
      (fun a ha r hr => by
        rw [he]
        exact hbudget a ha r hr)
    rw [hc,hC] at H'
    refine le_trans (le_of_eq ?_) H'
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    have hmem := (Finset.mem_filter.mp hi).1
    have htime := (blindStageCopyTimes_bounds k F y start L (K^4) i hmem).2
    have hp := blindStage_toggle_eq x y i (fun l hl => hxy l (hl.trans htime))
    rw [blindRecordCoefficient_prefix_eq (F j) (w j) (letter j) x y i
      (fun l hl => hxy l (hl.trans htime)),hp]
    have hguard : toggleGuard y i := by
      obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hmem
      have H' := ((Finset.mem_filter.mp (Finset.mem_filter.mp hv).1).2).1
      unfold blindSlotGuard at H'
      unfold toggleGuard
      exact ⟨by omega,by simpa only [show start+16*v+7-3 = start+16*v+4 by omega] using H'.1 4 (by decide),
        by simpa only [show start+16*v+7-2 = start+16*v+5 by omega] using H'.1 5 le_rfl,
        by simpa only [show start+16*v+7-1 = start+16*v+6 by omega] using H'.2⟩
    rw [hxy _ ((toggleGuardHoldsPosition y i hguard).2.trans htime)]
  · have he : C.filter (fun t => start+l j ≤ t ∧ t < n) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro t ht
      have H' := (Finset.mem_filter.mp ht).2
      omega
    rw [he,Finset.sum_empty,abs_zero]
    positivity

end
end Agafonov.Algthermo.Heads
