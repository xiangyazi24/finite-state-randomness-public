module
public import Agafonov.Algthermo.Heads.SelectorCycle
public import Agafonov.Algthermo.Heads.SelectorCorridorCriterion
public import Agafonov.Algthermo.Heads.SelectorPhysicalInputRate
public import Agafonov.Algthermo.Heads.SelectorStageHalfSupply
public import Agafonov.Algthermo.Heads.SelectorOutputGain
@[expose] public section

/-!
# The adaptive two-head selection witness

The divergent part of *Selection-based multi-head Kamae–Weiss*
(§3.14) uses a geometric causal source with a prescribed access
prefix. The two marked roles belong to one reached parity
class. Almost every physical raw sample satisfies the input
capital tests and the output gain criterion simultaneously.
-/

namespace Agafonov.Algthermo.Heads

open Algthermo Multihead MeasureTheory Filter Topology
open scoped Classical

private theorem selectorPhysicalHalfSupply_eventually {q : ℕ} (R : SelectionRule 2 1 (Fin q))
    (C : Finset (Fin q × Fin 2)) (D : Finset ((Fin q × Fin 2) × Bool))
    (b M P B C₀ D₀ : ℕ) (hb : 2 ≤ b) (hM : 0 < M) (hK : 4*M ≤ b^2)
    (A δ δ' : ℝ) (hA : 0 ≤ A) (hδ : 0 < δ) (hδ' : 0 < δ')
    (u : List (Fin 2)) (raw : ℕ → Fin 2)
    (hgood : ∀ᶠ j : ℕ in atTop, selectorPhysicalStageGood R C D b M P j B C₀ D₀
      (2*(0+20)) A δ δ' u (uniformAdaptive (by decide : 2 ≤ 2) 0) raw) :
    let K := b^2
    let x := selectorGatedTape R K M P u raw
    (∀ n ≥ u.length, selectorFreeState R x n ∈ C ∧ selectorActualParityVertex R x n ∈ D) →
    (∀ᶠ j : ℕ in atTop, corridorStageGate K M j ((R.run x (corridorStageStart K j)).2 0)) →
    ∀ᶠ j : ℕ in atTop,
      let a := corridorStageStart K j
      let W := corridorStageWidth K j
      let mid := a+W/2
      let H := a+W
      corridorStageGate K M j ((R.run x a).2 0) ∧
      (min δ δ'/32)*(W : ℝ) ≤ (retained (adaptiveFlag R x) mid : ℝ)-retained (adaptiveFlag R x) a ∧
      (min δ δ'/32)*(W : ℝ) ≤ (retained (adaptiveFlag R x) H : ℝ)-retained (adaptiveFlag R x) mid := by
  intro K x hclass hgates
  have hK₂ : 2 ≤ K := by unfold K; nlinarith
  let G₀ := uniformAdaptive (by decide : 2 ≤ 2) 0
  have hlarge := selectorStage_eventually_large b u.length 0 0 hb
  obtain ⟨J,hJ⟩ := eventually_atTop.mp (hgood.and hlarge)
  filter_upwards [hgates,eventually_ge_atTop (J+1)] with j hjgate hj
  let j₀ := j-1
  have hj₀ : j₀+1 = j := by unfold j₀; omega
  obtain ⟨hgood',hu',_,_,hW⟩ := hJ j₀ (by unfold j₀; omega)
  have hstart' : u.length ≤ corridorStageStart K (j₀+1) := hu'.trans
    (selectorStageEnd_le_next K j₀ hK₂)
  let L := selectorPhysicalStageLength j₀
  let width := selectorPhysicalSourceWidth D₀ j₀+L
  let κ := ((4*width : ℕ) : ℝ)*(A/Real.sqrt ((selectorPhysicalStageStride j₀ : ℝ)+1))
  let τ := selectorPhysicalStageExponent b (2*(0+20)) j₀
  have hτ : 0 ≤ τ := by
    unfold τ selectorPhysicalStageExponent
    have h₀ : 0 ≤ Real.log (b : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ b by omega))
    have h₁ := Real.log_pos (by norm_num : (1 : ℝ) < 2)
    positivity
  obtain ⟨hfresh,hpair,_,_⟩ := hgood'
  have hL : 0 < L := by unfold L selectorPhysicalStageLength; positivity
  have hwidth : 0 < width := lt_of_lt_of_le hL (Nat.le_add_left _ _)
  have hκ : 0 ≤ κ := mul_nonneg (Nat.cast_nonneg _) (div_nonneg hA (Real.sqrt_nonneg _))
  have hh := selectorStageHalfSupply_of_good R C D K M P j₀ hM hK u raw hu'
    (selectorPhysicalStageStride j₀*B) width (selectorPhysicalStageRadius C₀ b j₀) L
    hwidth κ τ δ δ'
    hκ hτ hδ hδ' G₀ hW (hj₀.symm ▸ hjgate)
    (fun n hn => hclass n (hstart'.trans hn)) hfresh hpair
  rw [hj₀] at hh
  exact ⟨hjgate,by simpa only [div_mul_eq_mul_div] using hh⟩


private theorem selectorPrepared_source {q : ℕ} (R : SelectionRule 2 1 (Fin q))
    (C : Finset (Fin q × Fin 2)) (hC : ClosedLetterClass (freeSelectorStep R) C)
    (hadvance : ∃ u ∈ C, ∃ a : Fin 2, (R.step u.1 (fun _ => u.2,a)).2 0 = true)
    (z : Fin q × Fin 2) (hz : z ∈ C) (hk : R.accepts z.1 = true)
    (v w : List (Fin 2 × Fin 2))
    (hv : v.foldl (freeSelectorStep R) z = z) (hw : w.foldl (freeSelectorStep R) z = z)
    (hneq : selectorFreeCount R z v*w.length ≠ selectorFreeCount R z w*v.length)
    (ε : ℝ) (T : ℕ) (hε : 0 < ε) (hT : 0 < T)
    (hcone : ∀ x, DimensionNormal 2 x → ∀ K, 0 < K →
      (R.run x K).2 0+T ≤ K → selectorFreeState R x K ∈ C →
      ∀ᶠ n : ℕ in atTop, selectorFreeState R x n ∈ C ∧
        ε*(n : ℝ) ≤ (R.run x n).2 0 ∧ ε*(n : ℝ) ≤ (n-(R.run x n).2 0 : ℕ))
    (x₀ : ℕ → Fin 2) (K₀ : ℕ) (hK₀ : 0 < K₀) (hfit : (R.run x₀ K₀).2 0+T ≤ K₀)
    (hstart : selectorFreeState R x₀ K₀ ∈ C) :
    ∃ x, prefixList x K₀ = prefixList x₀ K₀ ∧ AllHeadNormal x ∧
      PositiveDensity (adaptiveFlag R x) ∧ adim 2 {output x (adaptiveFlag R x)} < 1 := by
  let u := prefixList x₀ K₀
  let s := selectorActualParityVertex R x₀ K₀
  obtain ⟨D,hD,hsD,_,hproj⟩ := selectorParityLift_reached_class
    (selectorFreeControl R) C hC s hstart
  have hproj' : D.image Prod.fst = C := by
    rw [← hproj]
    ext v
    simp only [Finset.mem_image]
  have hzD : z ∈ D.image Prod.fst := by rwa [hproj']
  obtain ⟨p,hp,hpz⟩ := Finset.mem_image.mp hzD
  have hpkeep : (selectorFreeControl R).keep p.1 = true := by rw [hpz]; exact hk
  obtain ⟨r,hr,hrk,hrp⟩ := selectorParityLift_opposite_retained (selectorFreeControl R) D hD p hp hpkeep
  have hret : ∀ a : Bool, ∃ t ∈ D, R.accepts t.1.1 = true ∧ t.2 = a := by
    intro a
    by_cases he : p.2 = a
    · exact ⟨p,hp,hpkeep,he⟩
    · have h : (!p.2) = a := by cases H : p.2 <;> cases a <;> simp_all
      exact ⟨r,hr,hrk,hrp.trans h⟩
  obtain ⟨B,C₀,D₀,A,δ,δ',hB,hC₀,hD₀,hA,hδ,hδ',hwidth,hgood⟩ :=
    selectorPhysicalStageGood_ae R C hC D hD hproj' hret z hz hk v w hv hw hneq
  obtain ⟨M,hM,hgate⟩ := corridorStageGate_of_linear_cone ε hε
  let b := 4*M+2
  let K := b^2
  have hb : 2 ≤ b := by unfold b; omega
  have hK : 4*M ≤ K := by unfold K b; nlinarith
  have hK₂ : 2 ≤ K := by unfold K; nlinarith
  let d := min δ δ'/32
  have hd : 0 < d := by unfold d; positivity
  obtain ⟨P,hP⟩ := exists_nat_gt (2*((K : ℝ)+1)/d)
  have hPp : 0 < P := Nat.cast_pos.mp ((by positivity : 0 < 2*((K : ℝ)+1)/d).trans hP)
  have hperiod : ((K : ℝ)+1)/(P : ℝ) ≤ d/2 := by
    have hh := (div_lt_iff₀ hd).mp hP
    apply (div_le_iff₀ (Nat.cast_pos.mpr hPp)).2
    linarith
  let tape := selectorGatedTape R K M P u
  have hu : u.length = K₀ := prefix_length x₀ K₀
  have hprefix (raw : ℕ → Fin 2) : prefixList (tape raw) K₀ = u := by
    have H := selectorGatedTape_prefix R K M P u raw 0
    rwa [Nat.add_zero,hu,selectorGatedWord] at H
  have hpref (raw : ℕ → Fin 2) (i : ℕ) (hi : i < K₀) : tape raw i = x₀ i := by
    have H := List.ofFn_injective (hprefix raw)
    exact congrFun H ⟨i,hi⟩
  have hpos (raw : ℕ → Fin 2) : (R.run (tape raw) K₀).2 0 = (R.run x₀ K₀).2 0 :=
    congrArg (fun s : Fin q × (Fin 1 → ℕ) => s.2 0) (selectionRun_congr_prefix R x₀ (tape raw) K₀ (hpref raw))
  have hstate (raw : ℕ → Fin 2) : selectorFreeState R (tape raw) K₀ = selectorFreeState R x₀ K₀ :=
    selectorFreeState_congr_prefix R x₀ (tape raw) K₀ (by omega) (hpref raw)
  have hclass (raw : ℕ → Fin 2) : ∀ n ≥ u.length,
      selectorFreeState R (tape raw) n ∈ C ∧ selectorActualParityVertex R (tape raw) n ∈ D := by
    have he : selectorActualParityVertex R (tape raw) K₀ = s := by
      have H := congrArg List.length (selectedWord_congr_physical_prefix R x₀ (tape raw) K₀ (hpref raw))
      rw [selectedWord_length,selectedWord_length] at H
      unfold s selectorActualParityVertex
      rw [hstate,H]
    have H := selectorActualParityVertex_closed R D hD (tape raw) K₀ (he.symm ▸ hsD)
    intro n hn
    have hf := H n (by rwa [← hu])
    have hg : selectorFreeState R (tape raw) n ∈ D.image Prod.fst :=
      Finset.mem_image_of_mem Prod.fst hf
    exact ⟨hproj' ▸ hg,hf⟩
  have mall (r k : ℕ) : ∀ᵐ raw ∂(fairRootLaw ℕ),
      ∀ G : AdaptiveMultiheadGambler (Fin 2) (Fin r) k,
      ∀ᶠ j : ℕ in atTop, selectorPhysicalStageGood R C D b M P j B C₀ D₀ (2*(k+20)) A δ δ' u G raw := by
    let := adaptiveGambler_countable r k
    exact ae_all_iff.mpr (hgood b M P hb hM hK u r k)
  have hboth : ∀ᵐ raw ∂(fairRootLaw ℕ), AllHeadNormal (tape raw) ∧ adim 2 {output (tape raw) (adaptiveFlag R (tape raw))} < 1 ∧
      PositiveDensity (adaptiveFlag R (tape raw)) := by
    filter_upwards [ae_all_iff.mpr (fun r => ae_all_iff.mpr (mall r)),
      selectorPhysicalOutput_ae R K M P hK₂ hPp u d hd hperiod] with raw htests hout
    let x := tape raw
    have hx : AllHeadNormal x := by
      apply allHeadNormal_of_logRate_bound (by decide)
      intro h hh r G hG c hc
      exact selectorPhysicalInput_logRate R C D b M P B C₀ D₀ (2*((h-1)+20)) hb hM hK
        A δ δ' hA.le hδ' hwidth u raw G hG (htests r (h-1) G) (hclass raw) c hc
    have hc := hcone x (hx 2 (by decide)) K₀ hK₀ (by rw [hpos]; exact hfit) ((hstate raw).symm ▸ hstart)
    obtain ⟨v₀,hv₀,a₀,ha₀⟩ := hadvance
    have hdensity := selectorClass_positiveDensity_of_cone R C hC v₀ hv₀ a₀ ha₀ z hz hk x
      (hx 2 (by decide)) ε hε hc
    refine ⟨hx,?_,hdensity⟩
    apply hout hdensity
    have hstartGrow : Tendsto (corridorStageStart K) atTop atTop := by
      apply StrictMono.tendsto_atTop
      intro i j hij
      exact pow_right_strictMono₀ (by omega : 1 < K) (by omega : i+1 < j+1)
    have hgates : ∀ᶠ j : ℕ in atTop, corridorStageGate K M j ((R.run x (corridorStageStart K j)).2 0) := by
      filter_upwards [hstartGrow.eventually hc] with j hj
      have hgap := hj.2.2
      have hpos' : (R.run x (corridorStageStart K j)).2 0 ≤ corridorStageStart K j := selectorPhysicalPosition_le R x _
      rw [Nat.cast_sub hpos'] at hgap
      exact hgate K j _ hj.2.1 (by linarith only [hgap])
    exact selectorPhysicalHalfSupply_eventually R C D b M P B C₀ D₀ hb hM hK A δ δ'
      hA.le hδ hδ' u raw (htests 1 0 (uniformAdaptive (by decide : 2 ≤ 2) 0)) (hclass raw) hgates
  obtain ⟨raw,hraw⟩ := hboth.exists
  exact ⟨tape raw,hprefix raw,hraw.1,hraw.2.2,hraw.2.1⟩

end Agafonov.Algthermo.Heads

namespace Agafonov.Algthermo

open Agafonov.Algthermo.Heads

/-- The exact two-head selection witness, including its
prescribed finite physical prefix. -/
theorem SelectionWitness_holds : SelectionWitnessStatement := by
  apply selectionWitness_of_prepared_corridor SelectorCycle_holds
  intro q R C hC hadvance _ hmarks ε T hε _ hT hcone x K hK hfit hclass
  obtain ⟨z,hz,hk,v,w,hv,hw,_,_,_,_,hneq⟩ := hmarks
  exact selectorPrepared_source R C hC hadvance z hz hk v w hv hw hneq ε T hε hT hcone x K hK hfit hclass

end Agafonov.Algthermo
