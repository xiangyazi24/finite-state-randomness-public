module
public import Agafonov.Algthermo.Heads.SelectorHalfScore
public import Agafonov.Algthermo.Heads.SelectorSparseCopyBlock
@[expose] public section

/-!
# Linear tested copies from two half-stage supplies

In *Selection-based multi-head Kamae–Weiss* (§3.14.16), the
test period is chosen sparse enough that the accumulated lag
cannot point before the present source half. The raw half
generates enough new mismatches, and the second half provides
enough selected ranks to use them.
-/

namespace Agafonov.Algthermo.Heads

open Algthermo Multihead Filter Topology MeasureTheory
open scoped Classical BigOperators

private theorem selectorCopiedTest_count_eq_firstHalf {q : ℕ} (R : SelectionRule 2 1 (Fin q))
    (K M P j : ℕ) (hK : 2 ≤ K) (u : List (Fin 2)) (raw : ℕ → Fin 2)
    (hu : u.length ≤ corridorStageStart K j) :
    let x := selectorGatedTape R K M P u raw
    let a := corridorStageStart K j
    let mid := a+corridorStageWidth K j/2
    ((Finset.range (mid-u.length)).filter (fun i => selectorCopiedTest R K M P (prefixList x (u.length+i)))).card =
      ((Finset.range (a-u.length)).filter (fun i => selectorCopiedTest R K M P (prefixList x (u.length+i)))).card := by
  intro x a mid
  congr 1
  ext i
  simp only [Finset.mem_filter,Finset.mem_range]
  constructor
  · rintro ⟨hi,hcopy⟩
    refine ⟨?_,hcopy⟩
    by_contra! H
    exact selectorGatedTape_firstHalf_noTest R K M P j hK u raw (u.length+i) (by omega) (by omega) hcopy
  · rintro ⟨hi,hcopy⟩
    exact ⟨by unfold mid; omega,hcopy⟩

/-- A single pair of long half-stage supplies and a sufficiently
small first-half score gain force many tested copied letters. -/
theorem selectorStage_testedCopies_lower {q : ℕ} (R : SelectionRule 2 1 (Fin q))
    (K M P j : ℕ) (hK : 2 ≤ K) (hP : 0 < P) (u : List (Fin 2)) (raw : ℕ → Fin 2)
    (δ : ℝ) (_hδ : 0 < δ) (hperiod : ((K : ℝ)+1)/(P : ℝ) ≤ δ/2) :
    let x := selectorGatedTape R K M P u raw
    let F := adaptiveFlag R x
    let y := output x F
    let a := corridorStageStart K j
    let W := corridorStageWidth K j
    let mid := a+W/2
    let H := a+W
    u.length ≤ a → PositiveDensity F → corridorStageGate K M j ((R.run x a).2 0) →
    δ*(W : ℝ) ≤ (retained F mid : ℝ)-retained F a →
    δ*(W : ℝ) ≤ (retained F H : ℝ)-retained F mid →
    64*(P : ℝ)^2 ≤ δ*(W : ℝ) →
    (∑ i ∈ Finset.range (retained F mid), sparseSelectorReward P y i)-
      (∑ i ∈ Finset.range (retained F a), sparseSelectorReward P y i) ≤ δ*(W : ℝ)/(8*P) →
    δ*(W : ℝ)/(32*(P : ℝ)^2) ≤
      (((Finset.range (H-u.length)).filter (fun i => selectorCopiedTest R K M P (prefixList x (u.length+i)))).card : ℝ) := by
  intro x F y a W mid H hu hdensity hgate h₁ h₂ hlarge hscore
  let p := retained F mid/2
  let d := min (sparseSelectorMisses P y p) (retained F H/2-p)
  have hP' : (1 : ℝ) ≤ P := by exact_mod_cast hP
  have hPp : 0 < (P : ℝ) := by positivity
  have hW : H = (K+1)*W := by
    have h : a = K*W := by unfold a W corridorStageStart corridorStageWidth; rw [pow_succ']
    unfold H
    rw [h,Nat.add_mul,one_mul]
  have hp : 2*p ≤ retained F mid := by unfold p; omega
  have hp' : retained F mid ≤ 2*p+1 := by unfold p; omega
  have hpReal : (retained F mid : ℝ) ≤ 2*(p : ℝ)+1 := by exact_mod_cast hp'
  have hPbound : (2 : ℝ)*(p : ℝ) ≤ ((K : ℝ)+1)*(W : ℝ) := by
    have H' := (hp.trans (retained_le F _)).trans (show mid ≤ H by unfold mid H; omega)
    rw [hW] at H'
    exact_mod_cast H'
  have hm := sparseSelectorMisses_le_period P y p
  have hmReal : (sparseSelectorMisses P y p : ℝ) ≤ (p : ℝ)/(P : ℝ)+1 := by
    have H' : ((p/P : ℕ) : ℝ) ≤ (p : ℝ)/P := (le_div_iff₀ hPp).2 (by exact_mod_cast Nat.div_mul_le_self p P)
    have H'' : (sparseSelectorMisses P y p : ℝ) ≤ (p/P : ℕ)+1 := by exact_mod_cast hm
    linarith
  have hperiod' := mul_le_mul_of_nonneg_right hperiod (Nat.cast_nonneg (α := ℝ) W)
  have hmax : 2*(sparseSelectorMisses P y p : ℝ) ≤ δ*(W : ℝ)/2+2 := by
    have H' := div_le_div_of_nonneg_right hPbound hPp.le
    rw [show (((K : ℝ)+1)*(W : ℝ))/(P : ℝ) = (((K : ℝ)+1)/(P : ℝ))*(W : ℝ) by ring] at H'
    rw [show 2*(p : ℝ)/(P : ℝ) = 2*((p : ℝ)/(P : ℝ)) by ring] at H'
    linarith only [H',hperiod',hmReal]
  have hlarge' : 6 ≤ δ*(W : ℝ) := by nlinarith only [hlarge,hP',sq_nonneg ((P : ℝ)-1)]
  have hsource : retained F a ≤ 2*sparseSelectorSource P y p := by
    have hmiss := sparseSelectorMisses_le_pair P y p
    have H' : (retained F a : ℝ) ≤ 2*(p : ℝ)-2*(sparseSelectorMisses P y p : ℝ) := by linarith only [h₁,hpReal,hmax,hlarge']
    unfold sparseSelectorSource
    have H'' : (retained F a : ℝ) ≤ ((2*(p-sparseSelectorMisses P y p) : ℕ) : ℝ) := by
      rw [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_sub hmiss]
      linarith
    exact_mod_cast H''
  have hpair := sparseSelectorMisses_of_small_score P hP y (retained F a) (retained F mid)
    (retainedMonotone F (by unfold mid; omega)) (δ*(W : ℝ)/(8*P)) hscore
  have hmiss : δ*(W : ℝ)/(8*P) ≤ sparseSelectorMisses P y p := by
    have H' := div_le_div_of_nonneg_right h₁ (show 0 ≤ 4*(P : ℝ) by positivity)
    have hsmall : (32 : ℝ)*(P : ℝ) ≤ δ*(W : ℝ) := by
      nlinarith only [hlarge,hP',mul_nonneg (sub_nonneg.mpr hP') (show 0 ≤ (P : ℝ) by positivity)]
    change _ ≤ (sparseSelectorMisses P y (retained F mid/2) : ℝ)
    field_simp at hpair H' ⊢
    nlinarith only [hpair,H',hsmall]
  have hretain : δ*(W : ℝ)/(8*P) ≤ ((retained F H/2-p : ℕ) : ℝ) := by
    have hmon : p ≤ retained F H/2 := Nat.div_le_div_right (retainedMonotone F (by unfold mid H; omega))
    rw [Nat.cast_sub hmon]
    have H' : (retained F H : ℝ) ≤ 2*(retained F H/2 : ℕ)+1 := by exact_mod_cast (show retained F H ≤ 2*(retained F H/2)+1 by omega)
    have H'' : 2*(p : ℝ) ≤ retained F mid := by exact_mod_cast hp
    apply (div_le_iff₀ (by positivity : 0 < 8*(P : ℝ))).2
    have hdiff : 0 ≤ ((retained F H/2 : ℕ) : ℝ)-(p : ℝ) :=
      sub_nonneg.mpr (by exact_mod_cast hmon)
    have h := mul_nonneg (sub_nonneg.mpr hP') hdiff
    nlinarith only [H',H'',h₂,hlarge',h]
  have hd : δ*(W : ℝ)/(8*P) ≤ d := by
    unfold d
    rw [Nat.cast_min]
    exact le_min hmiss hretain
  have hd₁ : d ≤ sparseSelectorMisses P y p := min_le_left _ _
  have hd₂ : 2*(p+d) ≤ retained F H := by
    have H' := min_le_right (sparseSelectorMisses P y p) (retained F H/2-p)
    have hmon : p ≤ retained F H/2 := Nat.div_le_div_right (retainedMonotone F (by unfold mid H; omega))
    unfold d
    omega
  have hblock := selectorSparseCopyBlock R K M P j d hK u raw (by change u.length ≤ a+W/2; omega) hdensity hgate hsource hd₁ hd₂
  have hcopies := selectorSparseCopyBlock_test_count R K M P hP x u.length H p d (fun i hi => by
    obtain ⟨t,hmid,ht,hflag,hr,hcopy,hmatch⟩ := hblock i hi
    exact ⟨t,hu.trans ((Nat.le_add_right _ _).trans hmid),ht,hflag,hr,by
      have hc : selectorGatedCopy R K M P (prefixList x t) = some (y (2*sparseSelectorSource P y (p+i))) := hcopy
      rw [hc]
      rfl,hmatch⟩)
  have hfloor : d ≤ (d/P+1)*P := by
    have H' := Nat.mod_add_div d P
    have H'' := Nat.mod_lt d hP
    rw [Nat.add_mul,one_mul]
    rw [Nat.mul_comm P (d/P)] at H'
    omega
  have hfloor' : (d : ℝ) ≤ ((d/P : ℕ)+1)*(P : ℝ) := by exact_mod_cast hfloor
  have hcopies' : ((d/P : ℕ) : ℝ) ≤
      (((Finset.range (H-u.length)).filter (fun i => selectorCopiedTest R K M P (prefixList x (u.length+i)))).card : ℝ)+1 := by
    have H' : d/P ≤ ((Finset.range (H-u.length)).filter (fun i => selectorCopiedTest R K M P (prefixList x (u.length+i)))).card+1 := by omega
    exact_mod_cast H'
  have hcountFloor : ((d/P : ℕ) : ℝ)+1 ≤
      (((Finset.range (H-u.length)).filter (fun i => selectorCopiedTest R K M P (prefixList x (u.length+i)))).card : ℝ)+2 := by
    linarith only [hcopies']
  have H' := mul_le_mul_of_nonneg_right hcountFloor hPp.le
  have hlarge₂ : 64*(P : ℝ)^2 ≤ δ*(W : ℝ) := hlarge
  -- The two possible floor losses fit inside the fixed constant.
  apply (div_le_iff₀ (by positivity : 0 < 32*(P : ℝ)^2)).2
  have h := (div_le_iff₀ (by positivity : 0 < 8*(P : ℝ))).mp hd
  have hbounded := mul_le_mul_of_nonneg_right (hfloor'.trans H') (show 0 ≤ 8*(P : ℝ) by positivity)
  nlinarith only [hlarge₂,h,hbounded]

/-- For almost every physical raw sample, eventual open stages
with linear retained supply in both halves force strict output
two-head dimension loss. -/
theorem selectorPhysicalOutput_ae {q : ℕ} (R : SelectionRule 2 1 (Fin q))
    (K M P : ℕ) (hK : 2 ≤ K) (hP : 0 < P) (u : List (Fin 2))
    (δ : ℝ) (hδ : 0 < δ) (hperiod : ((K : ℝ)+1)/(P : ℝ) ≤ δ/2) :
    ∀ᵐ raw ∂(fairRootLaw ℕ),
      let x := selectorGatedTape R K M P u raw
      let F := adaptiveFlag R x
      PositiveDensity F →
      (∀ᶠ j : ℕ in atTop,
        let a := corridorStageStart K j
        let W := corridorStageWidth K j
        let mid := a+W/2
        let H := a+W
        corridorStageGate K M j ((R.run x a).2 0) ∧
        δ*(W : ℝ) ≤ (retained F mid : ℝ)-retained F a ∧
        δ*(W : ℝ) ≤ (retained F H : ℝ)-retained F mid) →
      adim 2 {output x F} < 1 := by
  filter_upwards [selectorGatedTape_ae_score R K M P u,selectorGatedTape_ae_dimension R K M P hP u]
    with raw hscore hdim
  intro x F hdensity hhalf
  obtain ⟨noise,hnoise,hidentity⟩ := hscore
  let a := corridorStageStart K
  let W := corridorStageWidth K
  let mid (j : ℕ) := a j+W j/2
  let H (j : ℕ) := a j+W j
  let N (j : ℕ) := H j-u.length
  have hpower : StrictMono (fun j : ℕ => K^j) := pow_right_strictMono₀ (by omega : 1 < K)
  have hW : Tendsto W atTop atTop := hpower.tendsto_atTop
  have ha : Tendsto a atTop atTop := by
    apply tendsto_atTop_mono (f := W) (g := a) (fun j => ?_) hW
    unfold a W corridorStageStart corridorStageWidth
    exact hpower.monotone (Nat.le_succ j)
  have hmid : Tendsto mid atTop atTop := tendsto_atTop_mono (f := a) (g := mid)
    (fun j => Nat.le_add_right _ _) ha
  have hH : Tendsto H atTop atTop := tendsto_atTop_mono (f := a) (g := H)
    (fun j => Nat.le_add_right _ _) ha
  have hN : Tendsto N atTop atTop := by
    apply tendsto_atTop.2
    intro t
    filter_upwards [hH.eventually (eventually_ge_atTop (t+u.length))] with j hj
    unfold N
    omega
  have hA₀ : Tendsto (fun j => a j-u.length) atTop atTop := by
    apply tendsto_atTop.2
    intro t
    filter_upwards [ha.eventually (eventually_ge_atTop (t+u.length))] with j hj
    omega
  have hA₁ : Tendsto (fun j => mid j-u.length) atTop atTop := by
    apply tendsto_atTop.2
    intro t
    filter_upwards [hmid.eventually (eventually_ge_atTop (t+u.length))] with j hj
    omega
  have hret : Tendsto (fun j => retained F (u.length+N j)) atTop atTop := by
    apply tendsto_atTop.2
    intro t
    obtain ⟨J,hJ⟩ := exists_nat_gt ((t : ℝ)/δ)
    filter_upwards [hhalf,hW.eventually (eventually_ge_atTop J),ha.eventually (eventually_ge_atTop u.length)] with j hj hj' hj''
    have h : u.length+N j = H j := by unfold N H; omega
    rw [h]
    have h₁ : (t : ℝ) < δ*(W j : ℝ) := by
      have H₀ : (J : ℝ) ≤ W j := by exact_mod_cast hj'
      have H₁ := (div_lt_iff₀ hδ).mp (hJ.trans_le H₀)
      linarith
    have h₂ : (t : ℝ) ≤ retained F (H j) := by
      have H₂ := hj.2.2
      linarith only [H₂,h₁,Nat.cast_nonneg (α := ℝ) (retained F (mid j))]
    exact_mod_cast h₂
  let e := δ/(16*(P : ℝ)*((K : ℝ)+1))
  have he : 0 < e := by unfold e; positivity
  have hε := Metric.tendsto_nhds.1 hnoise e he
  have hsmall : ∀ᶠ j : ℕ in atTop,
      noise (mid j-u.length)-noise (a j-u.length) ≤ δ*(W j : ℝ)/(8*P) := by
    filter_upwards [hA₀.eventually hε,hA₁.eventually hε,
      hA₀.eventually (eventually_ge_atTop (1 : ℕ)),hA₁.eventually (eventually_ge_atTop (1 : ℕ)),
      ha.eventually (eventually_ge_atTop u.length)] with j hj₀ hj₁ hj₂ hj₃ hj₄
    have h₀ : |noise (a j-u.length)/((a j-u.length : ℕ) : ℝ)| < e := by simpa only [Real.dist_eq,sub_zero] using hj₀
    have h₁ : |noise (mid j-u.length)/((mid j-u.length : ℕ) : ℝ)| < e := by simpa only [Real.dist_eq,sub_zero] using hj₁
    have h₀' := (le_div_iff₀ (Nat.cast_pos.mpr (show 0 < a j-u.length by omega))).mp
      (neg_le_of_abs_le h₀.le)
    have h₁' := (div_le_iff₀ (Nat.cast_pos.mpr (show 0 < mid j-u.length by omega))).mp
      (le_of_abs_le h₁.le)
    have hH' : H j = (K+1)*W j := by unfold H a W corridorStageStart corridorStageWidth; rw [pow_succ',Nat.add_mul,one_mul]
    have h₀'' : ((a j-u.length : ℕ) : ℝ) ≤ ((K : ℝ)+1)*(W j : ℝ) := by
      have H₀ : a j-u.length ≤ H j := by unfold H; omega
      rw [hH'] at H₀
      exact_mod_cast H₀
    have h₁'' : ((mid j-u.length : ℕ) : ℝ) ≤ ((K : ℝ)+1)*(W j : ℝ) := by
      have H₀ : mid j-u.length ≤ H j := by unfold mid H; omega
      rw [hH'] at H₀
      exact_mod_cast H₀
    have T₀ := mul_le_mul_of_nonneg_left h₀'' he.le
    have T₁ := mul_le_mul_of_nonneg_left h₁'' he.le
    have T₂ : 2*e*(((K : ℝ)+1)*(W j : ℝ)) = δ*(W j : ℝ)/(8*P) := by
      unfold e
      field_simp
      ring
    linarith only [h₀',h₁',T₀,T₁,T₂]
  let ρ := δ/(32*(P : ℝ)^2*((K : ℝ)+1))
  have hρ : 0 < ρ := by unfold ρ; positivity
  apply hdim N hN hret ρ hρ
  obtain ⟨J,hJ⟩ := exists_nat_gt (64*(P : ℝ)^2/δ)
  filter_upwards [hhalf,hsmall,hW.eventually (eventually_ge_atTop J),
    ha.eventually (eventually_ge_atTop u.length)] with j hj hsmall' hj' hu
  have hbig : 64*(P : ℝ)^2 ≤ δ*(W j : ℝ) := by
    have H' : (J : ℝ) ≤ W j := by exact_mod_cast hj'
    have H'' := (div_lt_iff₀ hδ).mp (hJ.trans_le H')
    linarith
  have hscore₀ := hidentity (a j-u.length)
  have hscore₁ := hidentity (mid j-u.length)
  have hA : u.length+(a j-u.length) = a j := Nat.add_sub_of_le hu
  have hmid' : u.length+(mid j-u.length) = mid j := Nat.add_sub_of_le (hu.trans (Nat.le_add_right _ _))
  rw [hA] at hscore₀
  rw [hmid'] at hscore₁
  have hcount := selectorCopiedTest_count_eq_firstHalf R K M P j hK u raw hu
  change _ = _ at hcount
  rw [hcount] at hscore₁
  have hchange : (∑ i ∈ Finset.range (retained F (mid j)), sparseSelectorReward P (output x F) i)-
      (∑ i ∈ Finset.range (retained F (a j)), sparseSelectorReward P (output x F) i) ≤ δ*(W j : ℝ)/(8*P) := by
    linarith only [hscore₀,hscore₁,hsmall']
  have hc := selectorStage_testedCopies_lower R K M P j hK hP u raw δ hδ hperiod hu hdensity
    hj.1 hj.2.1 hj.2.2 hbig hchange
  apply le_trans _ hc
  have hH' : H j = (K+1)*W j := by unfold H a W corridorStageStart corridorStageWidth; rw [pow_succ',Nat.add_mul,one_mul]
  have hN' : (N j : ℝ) ≤ ((K : ℝ)+1)*(W j : ℝ) := by
    have H₀ : N j ≤ H j := Nat.sub_le _ _
    rw [hH'] at H₀
    exact_mod_cast H₀
  calc
    _ ≤ ρ*(((K : ℝ)+1)*(W j : ℝ)) := mul_le_mul_of_nonneg_left hN' hρ.le
    _ = _ := by unfold ρ; field_simp; ring

end Agafonov.Algthermo.Heads
