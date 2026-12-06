module
public import Agafonov.Algthermo.NullKernelBlockTests
public import Agafonov.Algthermo.Affine.ResidualTape
@[expose] public section

/-!
# The affine residual theorem

The joined residual has zero Cesàro means along every distinct affine test
and positive indicator correlation. The stage horizon bounds give convergence
at all cutoffs (note 35, Proposition W).
-/

namespace Agafonov.Algthermo.Affine

section
open Agafonov.Algthermo
noncomputable section

/-- A stage's physical-prefix contribution is controlled uniformly in
its cutoff. -/
theorem stageTestSum_bound {B : Type*}
    (z : ℕ → B) (P : B → Prop) (C : AffinePastPartition)
    (L : List PastForm) (A : ℕ) (hA : 0 < A) (κ : ℝ)
    (a : AffineForm) (S : Finset AffineForm) (K N T m : ℕ)
    (hm : 0 < m) (hN : 0 < N) (G : StageTestGeometry a S C L A K)
    (hcut : (κ, 0) ∈ C.pairs)
    (hmesh : phaseMesh m ⊆ C.pairs)
    (hstart : (a.cell K : ℝ) ≤ κ * (N : ℝ)) :
    |∑ t ∈ Finset.Icc 1 N,
      (if t < T then stageResidual (P ∘ z) z C κ N t *
        stageLowerWeight a S κ N K (stageResidual (P ∘ z) z C κ N) t else 0)| ≤
      2 * ((2 * Nat.ceil ((N : ℝ) / (m : ℝ)) + 1 : ℕ) : ℝ) +
        Real.sqrt (((Finset.Icc 1 N).card : ℝ) *
          (pastStageError (P ∘ z) z C N - pastStageError (P ∘ z) z (C.refine L A hA) N)) := by
  classical
  let I := Finset.Icc 1 N
  let c := C.observe z N
  let D := C.refine L A hA
  let d := D.observe z N
  let v : ℕ → ℝ := fun t => @ite ℝ ((P ∘ z) t) (Classical.propDecidable _) 1 0
  let w := stageResidual (P ∘ z) z C κ N
  let u := stageLowerWeight a S κ N K w
  have hphase (s t : ℕ) (he : d s = d t) :
      phaseCutAgreement (exactPhaseCuts (phaseMesh m) N) s t := by
    have hsub := exactPhaseCuts_subset hmesh N
    have hc := C.refine_observe_eq L A hA z N s t he
    exact phaseCutAgreement_mono hsub ((cutTrace_eq_iff _ _ _).mp (congrArg (fun x => x.2.1) hc))
  have hu (t : ℕ) : |u t| ≤ 1 := by
    unfold u stageLowerWeight
    split
    · rw [Finset.abs_prod]
      exact Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) (fun _ _ => stageResidual_abs_le _ _ _ _ _ _)
    · norm_num
  have H := prefix_residual_test_bound (T := T) hm hN v c d u
    (fun s _ t _ he => C.refine_observe_eq L A hA z N s t he) hphase
    (fun s hs t ht he => stageLowerWeight_agreement z P C L A hA κ a S K N s t G hcut hstart hs ht he)
    (fun t _ => by unfold v; split <;> norm_num) (fun t _ => hu t)
  refine le_trans ?_ H
  apply le_of_eq
  congr 1
  apply Finset.sum_congr rfl
  intro t ht
  by_cases hT : t < T
  · rw [ite_eq_left hT, ite_eq_left hT]
    change w t * u t = (v t - empiricalFiberMean I v c (c t)) * u t
    by_cases hl : κ * (N : ℝ) < (t : ℝ)
    · have hw : w t = v t - empiricalFiberMean I v c (c t) := by
        change (if t ∈ Finset.Icc 1 N ∧ κ * (N : ℝ) < (t : ℝ) then
          v t - empiricalFiberMean I v c (c t) else 0) = _
        exact ite_eq_left ⟨ht, hl⟩
      exact congrArg (fun s : ℝ => s * u t) hw
    · have htop : ¬ stageTopCell a κ N K t := fun h => hl h.1
      have hzero : u t = 0 := by simp only [u, stageLowerWeight, dite_eq_right htop]
      simp only [hzero, mul_zero]
  · simp only [ite_eq_right hT, mul_zero]

private theorem stage_error_rate {d N : ℕ} (hd : 0 < d) (hdN : d ≤ N)
    (D : ℝ) (hD : D ≤ (N : ℝ) / (4 * ((d^2 : ℕ) : ℝ))) :
    2 * ((2 * Nat.ceil ((N : ℝ) / ((d^2 : ℕ) : ℝ)) + 1 : ℕ) : ℝ) +
      Real.sqrt ((N : ℝ) * D) ≤ 11 * (N : ℝ) / (d : ℝ) := by
  have hp : (0 : ℝ) < d := by exact_mod_cast hd
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  have hd' : (d : ℝ) ≤ N := by exact_mod_cast hdN
  have h1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hdiv : 1 ≤ (N : ℝ) / (d : ℝ) := (one_le_div hp).mpr hd'
  push_cast at hD ⊢
  have hds : (d : ℝ) ≤ (d : ℝ)^2 := by
    simpa only [pow_two, mul_one] using mul_le_mul_of_nonneg_left h1 hp.le
  have hnd : (N : ℝ) / (d : ℝ)^2 ≤ N / (d : ℝ) :=
    div_le_div_of_nonneg_left hN hp hds
  have hceil := (Nat.ceil_lt_add_one (div_nonneg hN (sq_nonneg (d : ℝ)))).le
  have hroot : Real.sqrt ((N : ℝ) * D) ≤ (N : ℝ) / (2 * (d : ℝ)) := by
    calc
      _ ≤ Real.sqrt ((N : ℝ) * ((N : ℝ) / (4 * (d : ℝ)^2))) :=
        Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hD hN)
      _ = _ := by
        have hsq : (N : ℝ) * ((N : ℝ) / (4 * (d : ℝ)^2)) =
            ((N : ℝ) / (2 * (d : ℝ))) ^ 2 := by
          (field_simp [hp.ne']; ring)
        rw [hsq, Real.sqrt_sq (by positivity)]
  have hhalf : (N : ℝ) / (2 * (d : ℝ)) = ((N : ℝ) / (d : ℝ)) / 2 := by
    field_simp [hp.ne']
  rw [hhalf] at hroot
  have he : (11 : ℝ) * N / d = 11 * ((N : ℝ) / d) := by rw [mul_div_assoc]
  rw [he]
  linarith

variable {B : Type*} {z : ℕ → B} {P : B → Prop} {κ : ℝ}
variable (hκ : 0 < κ) (h : PastVarianceLowerBound z P κ)

/-- The contribution of a single late stage to an affine test. -/
def residualStageTerm (f : OrderedAffineTest) (i n : ℕ) : ℝ := by
  classical
  exact if residualBlock hκ h i (f.top.cell n) then
    residualTape hκ h (f.top.cell n) *
      ∏ b ∈ f.lower, residualTape hκ h (b.cell n)
    else 0

/-- If the stage handles this affine test, its full-tape prefix
contribution is controlled by a factor tending to zero with depth. -/
theorem residualStageSum_bound (f : OrderedAffineTest) (i M : ℕ)
    (hf : f ∈ affineTestsAtDepth (i+1)) :
    |∑ n ∈ Finset.range M, residualStageTerm hκ h f i n| ≤
      11 * (residualHorizon hκ h i : ℝ) / ((i+1 : ℕ) : ℝ) := by
  classical
  let st := (residualSchedule hκ h i).2
  let N := residualHorizon hκ h i
  let U := residualPreceding hκ h i
  let w := localResidual hκ h i
  let a := f.top
  obtain ⟨K, G, hstart, hlower⟩ := st.geometry f hf
  have hdN : i+1 ≤ N := by
    have H := st.growth
    have hprod : i+1 ≤ (i+1+1) * (U+1) := by
      simpa only [mul_one] using Nat.mul_le_mul (show i+1 ≤ i+1+1 by omega) (show 1 ≤ U+1 by omega)
    exact hprod.trans H
  have hpoint (n : ℕ) :
      residualStageTerm hκ h f i n = w (a.cell n) * ∏ b ∈ f.lower, w (b.cell n) := by
    by_cases hn : residualBlock hκ h i (a.cell n)
    · have hK : K ≤ n := by
        apply le_of_not_gt
        intro hlt
        have hle : (a.cell n : ℝ) ≤ a.cell K := by
          exact_mod_cast affineCell_monotone a hlt.le
        exact hn.2.not_ge (hle.trans hstart)
      have ht : a.cell n ≤ N := (Finset.mem_Icc.mp hn.1).2
      change residualBlock hκ h i (f.top.cell n) at hn
      rw [residualStageTerm, ite_eq_left hn]
      rw [residualTape_eq_local hκ h (residualPreceding_lt_of_block hκ h hn) ht]
      apply congrArg (fun x : ℝ => w (a.cell n) * x)
      apply Finset.prod_congr rfl
      intro b hb
      exact residualTape_eq_local hκ h (hlower b hb n hK)
        ((G.lowerLocation b hb n hK).2.2.le.trans ht)
    · change ¬ residualBlock hκ h i (f.top.cell n) at hn
      rw [residualStageTerm, ite_eq_right hn]
      have hw : w (a.cell n) = 0 := by
        unfold w localResidual stageResidual
        exact ite_eq_right (show ¬ (a.cell n ∈ Finset.Icc 1 N ∧ κ * (N : ℝ) < (a.cell n : ℝ)) from hn)
      rw [hw, zero_mul]
  simp_rw [hpoint]
  have hreindex := stageTestSum_reindex z P st.coarse κ a f.lower K N M G.unclippedTop hstart
  change (∑ n ∈ Finset.range M, w (a.cell n) * ∏ b ∈ f.lower, w (b.cell n)) = _ at hreindex
  rw [hreindex]
  have hbound := stageTestSum_bound z P st.coarse st.maps st.modulusFactor st.positive κ
    a f.lower K N (a.cell M) ((i+1)^2) (pow_pos (Nat.succ_pos _) _)
    (by omega : 0 < N) G st.cut_mem st.mesh_subset hstart
  have hcard : (Finset.Icc 1 N).card = N := by rw [Nat.card_Icc]; omega
  rw [hcard] at hbound
  exact hbound.trans (stage_error_rate (Nat.succ_pos _) hdN _ st.drop)

end

end

section
open Agafonov.Algthermo Filter
open scoped Classical
noncomputable section

/-- The joined tape has upper normalized correlation at least κ/2
with the indicator defining its residual. -/
theorem residualTape_correlation {B : Type*} {z : ℕ → B} {P : B → Prop} {κ : ℝ}
    (hκ : 0 < κ) (h : PastVarianceLowerBound z P κ) :
    κ / 2 ≤ limsup (scalarCesaro (fun t => residualTape hκ h t *
      (if P (z t) then 1 else 0))) atTop := by
  classical
  let v : ℕ → ℝ := fun t => if P (z t) then 1 else 0
  let w := residualTape hκ h
  let avg := scalarCesaro (fun t => w t * v t)
  let H := residualHorizon hκ h
  let U := residualPreceding hκ h
  have hval (t : ℕ) : |w t * v t| ≤ 1 := by
    unfold v
    split <;> simp [w, residualTape_abs_le]
  have upper : ∀ M, avg M ≤ 1 := by
    intro M
    by_cases hM : M = 0
    · subst M
      simp [avg, scalarCesaro]
    · have hpos : (0 : ℝ) < M := by exact_mod_cast Nat.pos_of_ne_zero hM
      apply (div_le_iff₀ hpos).mpr
      rw [one_mul]
      calc
        _ ≤ ∑ _t ∈ Finset.range M, (1 : ℝ) := by
          exact Finset.sum_le_sum fun t _ => (le_abs_self _).trans (hval t)
        _ = _ := by simp
  have lower (i : ℕ) : κ * (H i : ℝ) / 2 - ((U i + 1 : ℕ) : ℝ) ≤
      ∑ t ∈ Finset.range (H i + 1), w t * v t := by
    let st := (residualSchedule hκ h i).2
    let I := Finset.Icc 1 (H i)
    let R := Finset.range (H i + 1)
    have hc := stageResidual_correlation (P ∘ z) z st.coarse κ (H i)
      st.cut_mem hκ.le st.variance
    have hlocal : ∑ t ∈ I, localResidual hκ h i t * v t =
        ∑ t ∈ R.filter (fun t => U i < t), w t * v t := by
      rw [Finset.sum_filter]
      refine (Finset.sum_subset (s₂ := R) ?_ ?_).trans ?_
      · exact fun t ht => Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp ht).2)
      · intro t ht hI
        have ht' := Finset.mem_range.mp ht
        have hzero : t = 0 := by
          by_contra h0
          exact hI (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
        subst t
        simp [localResidual, stageResidual]
      · apply Finset.sum_congr rfl
        intro t ht
        by_cases hU : U i < t
        · rw [ite_eq_left hU]
          have ht' : t ≤ H i := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
          exact congrArg (fun q : ℝ => q * v t) (residualTape_eq_local hκ h hU ht').symm
        · rw [ite_eq_right hU]
          have hsep : (U i : ℝ) < κ * (H i : ℝ) := st.separation
          have hle : (t : ℝ) ≤ U i := by exact_mod_cast le_of_not_gt hU
          have hno : ¬ (t ∈ I ∧ κ * (H i : ℝ) < (t : ℝ)) :=
            fun hlate => (hle.trans_lt hsep).not_ge hlate.2.le
          have hzero : localResidual hκ h i t = 0 := by
            unfold localResidual stageResidual
            exact ite_eq_right hno
          rw [hzero, zero_mul]
    have hsmall : -(↑(U i + 1) : ℝ) ≤
        ∑ t ∈ R.filter (fun t => t ≤ U i), w t * v t := by
      have hh : (R.filter (fun t => t ≤ U i)).card ≤ U i + 1 := by
        simpa only [Finset.card_range] using Finset.card_le_card
          (t := Finset.range (U i + 1)) (fun t ht =>
            Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp ht).2))
      calc
        _ ≤ -((R.filter (fun t => t ≤ U i)).card : ℝ) := neg_le_neg (by exact_mod_cast hh)
        _ = ∑ _t ∈ R.filter (fun t => t ≤ U i), (-1 : ℝ) := by
          simp [nsmul_eq_mul]
        _ ≤ _ := Finset.sum_le_sum fun t _ => (abs_le.mp (hval t)).1
    have hsum : (∑ t ∈ R.filter (fun t => U i < t), w t * v t) +
        (∑ t ∈ R.filter (fun t => t ≤ U i), w t * v t) = ∑ t ∈ R, w t * v t := by
      simp only [Finset.sum_filter, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro t _
      by_cases hl : U i < t <;> simp [hl, le_of_not_gt]
    change κ * (H i : ℝ) / 2 ≤ ∑ t ∈ I, localResidual hκ h i t * v t at hc
    rw [hlocal] at hc
    linarith
  apply le_of_not_gt
  intro hlt
  obtain ⟨a, ha, ha'⟩ := exists_between hlt
  let ε := κ / 2 - a
  have hε : 0 < ε := sub_pos.mpr ha'
  obtain ⟨K, hK⟩ := exists_nat_gt ((κ / 2 + 1) / ε)
  have hf : ∃ᶠ M : ℕ in atTop, a ≤ avg M := by
    rw [frequently_atTop]
    intro M
    let i := max M K
    let st := (residualSchedule hκ h i).2
    have hM : M ≤ i := le_max_left _ _
    have hKi : (K : ℝ) ≤ (i + 2 : ℕ) := by exact_mod_cast (show K ≤ i+2 by dsimp [i]; omega)
    have hratio := (div_lt_iff₀ hε).mp (hK.trans_le hKi)
    have hg : (i + 2 : ℕ) * (U i + 1) ≤ H i := st.growth
    have hH : i ≤ H i := by
      have hprod := Nat.mul_le_mul (show i ≤ i+2 by omega) (show 1 ≤ U i+1 by omega)
      exact (by simpa only [mul_one] using hprod.trans hg)
    refine ⟨H i + 1, by omega, ?_⟩
    have hεH : ε * ((i + 2 : ℕ) : ℝ) * ((U i + 1 : ℕ) : ℝ) ≤
        ε * ((H i + 1 : ℕ) : ℝ) := by
      have H' : ((i+2 : ℕ) : ℝ) * ((U i + 1 : ℕ) : ℝ) ≤ ((H i + 1 : ℕ) : ℝ) := by
        exact_mod_cast hg.trans (Nat.le_succ _)
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left H' hε.le
    have hratio' : (κ / 2 + 1) * ((U i + 1 : ℕ) : ℝ) ≤
        ε * ((i + 2 : ℕ) : ℝ) * ((U i + 1 : ℕ) : ℝ) := by
      rw [mul_comm ε]
      exact mul_le_mul_of_nonneg_right hratio.le (Nat.cast_nonneg _)
    have hcalc : κ / 2 + ((U i + 1 : ℕ) : ℝ) ≤ ε * ((H i + 1 : ℕ) : ℝ) := by
      apply le_trans _ (hratio'.trans hεH)
      have H' : (1 : ℝ) ≤ ((U i + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos (U i)
      nlinarith [mul_le_mul_of_nonneg_left H' (show 0 ≤ κ / 2 by positivity)]
    apply (le_div_iff₀ (by positivity : (0 : ℝ) < (H i + 1 : ℕ))).mpr
    have Hl := lower i
    push_cast at Hl hcalc ⊢
    dsimp [ε] at hcalc
    nlinarith only [Hl, hcalc]
  exact (not_lt_of_ge (le_limsup_of_frequently_le hf
    (Filter.isBoundedUnder_of ⟨1, upper⟩))) ha

end

end

section
open Agafonov.Algthermo Filter
noncomputable section

variable {B : Type*} {z : ℕ → B} {P : B → Prop} {κ : ℝ}
variable (hκ : 0 < κ) (h : PastVarianceLowerBound z P κ)

/-- Every physical stage horizon exceeds its index. -/
theorem residualHorizon_index_lt (i : ℕ) : i < residualHorizon hκ h i := by
  have H := (residualSchedule hκ h i).2.growth
  have H' := Nat.mul_le_mul_left (i+1+1) (show 1 ≤ (residualSchedule hκ h i).1 + 1 by omega)
  rw [Nat.mul_one] at H'
  have hbound := H'.trans H
  change i + 1 + 1 ≤ residualHorizon hκ h i at hbound
  omega

private theorem affineCell_injOn_pos (a : AffineForm) :
    Set.InjOn a.cell {n | 0 < a.cell n} := by
  intro s hs t ht he
  have hsc : (a.cell s : ℤ) = integerAddress a s := by
    change ((integerAddress a s).toNat : ℤ) = _
    exact Int.toNat_of_nonneg (by change 0 < (integerAddress a s).toNat at hs; omega)
  have htc : (a.cell t : ℤ) = integerAddress a t := by
    change ((integerAddress a t).toNat : ℤ) = _
    exact Int.toNat_of_nonneg (by change 0 < (integerAddress a t).toNat at ht; omega)
  have h := hsc.symm.trans ((congrArg (fun n : ℕ => (n : ℤ)) he).trans htc)
  unfold integerAddress at h
  have hmul : (a.slope : ℤ) * (s : ℤ) = (a.slope : ℤ) * (t : ℤ) := by omega
  have hne : (a.slope : ℤ) ≠ 0 := by exact_mod_cast a.positive.ne'
  exact_mod_cast (Int.mul_eq_mul_left_iff hne).mp hmul

/-- Even without the depth bound, a single stage contributes at most
its horizon to any affine prefix. -/
theorem abs_residualStageSum_le_horizon (f : OrderedAffineTest) (i M : ℕ) :
    |∑ n ∈ Finset.range M, residualStageTerm hκ h f i n| ≤
      (residualHorizon hκ h i : ℝ) := by
  classical
  let V := (Finset.range M).filter (fun n => residualBlock hκ h i (f.top.cell n))
  have hV : V.card ≤ (Finset.Icc 1 (residualHorizon hκ h i)).card := by
    apply Finset.card_le_card_of_injOn f.top.cell
    · exact fun n hn => (Finset.mem_filter.mp hn).2.1
    · intro s hs t ht he
      exact affineCell_injOn_pos f.top
        (Finset.mem_Icc.mp ((Finset.mem_filter.mp hs).2.1)).1
        (Finset.mem_Icc.mp ((Finset.mem_filter.mp ht).2.1)).1 he
  have hc : (Finset.Icc 1 (residualHorizon hκ h i)).card = residualHorizon hκ h i := by
    rw [Nat.card_Icc]
    omega
  rw [hc] at hV
  unfold residualStageTerm
  rw [← Finset.sum_filter]
  calc
    _ ≤ ∑ n ∈ V, |residualTape hκ h (f.top.cell n) *
        ∏ b ∈ f.lower, residualTape hκ h (b.cell n)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _n ∈ V, (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro n _
      rw [abs_mul, Finset.abs_prod]
      simpa only [one_mul] using mul_le_mul (residualTape_abs_le hκ h _)
        (Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) (fun _ _ => residualTape_abs_le hκ h _))
        (Finset.prod_nonneg (fun _ _ => abs_nonneg _)) zero_le_one
    _ ≤ _ := by simp only [Finset.sum_const, nsmul_eq_mul, mul_one]; exact_mod_cast hV

/-- The finite set of stages that can contribute below a physical cutoff. -/
def residualStagesBelow (T : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range (Nat.ceil ((T : ℝ) / κ) + 1)).filter
    (fun i => κ * (residualHorizon hκ h i : ℝ) < (T : ℝ))

/-- Stage membership at a cutoff is exactly its late-boundary inequality. -/
theorem mem_residualStagesBelow {T i : ℕ} :
    i ∈ residualStagesBelow hκ h T ↔ κ * (residualHorizon hκ h i : ℝ) < (T : ℝ) := by
  classical
  unfold residualStagesBelow
  rw [Finset.mem_filter, Finset.mem_range]
  refine ⟨And.right, fun hi => ⟨?_, hi⟩⟩
  have H := (lt_div_iff₀ hκ).mpr (by simpa only [mul_comm] using hi)
  have hj : (i : ℝ) ≤ (residualHorizon hκ h i : ℝ) := by
    exact_mod_cast (residualHorizon_index_lt hκ h i).le
  have hceil : (i : ℝ) ≤ (Nat.ceil ((T : ℝ) / κ) : ℝ) :=
    hj.trans (H.le.trans (Nat.le_ceil _))
  exact Nat.lt_succ_of_le (by exact_mod_cast hceil)

/-- Contributing horizons sum to at most twice the physical cutoff
divided by κ. -/
theorem sum_residualHorizons_below (T : ℕ) :
    (∑ i ∈ residualStagesBelow hκ h T, (residualHorizon hκ h i : ℝ)) ≤ 2 * (T : ℝ) / κ := by
  classical
  let H := residualHorizon hκ h
  let J := residualStagesBelow hκ h T
  have hsum (s : ℕ) : (∑ i ∈ Finset.range (s+1), H i) ≤ 2 * H s := by
    induction s with
    | zero => simp only [zero_add, Finset.sum_range_one]; omega
    | succ s ih =>
      rw [Finset.sum_range_succ]
      have hu := residualHorizon_double hκ h s
      change 2 * H s ≤ H (s+1) at hu
      omega
  by_cases he : J.Nonempty
  · let j := J.max' he
    have hj : j ∈ J := J.max'_mem he
    have hJ : J ⊆ Finset.range (j+1) := fun i hi =>
      Finset.mem_range.mpr (Nat.lt_succ_of_le (J.le_max' _ hi))
    have hb := (mem_residualStagesBelow hκ h).mp hj
    calc
      _ ≤ ∑ i ∈ Finset.range (j+1), (H i : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hJ (fun i _ _ => Nat.cast_nonneg _)
      _ ≤ 2 * (H j : ℝ) := by exact_mod_cast hsum j
      _ ≤ _ := by apply (le_div_iff₀ hκ).mpr; nlinarith only [hb.le]
  · have hJ : J = ∅ := Finset.not_nonempty_iff_eq_empty.mp he
    change (∑ i ∈ J, (H i : ℝ)) ≤ _
    rw [hJ, Finset.sum_empty]
    positivity

/-- Decompose a prefix moment by the stage of its top coordinate. -/
theorem residualMoment_eq_stageSum (f : OrderedAffineTest) (M : ℕ) :
    (∑ n ∈ Finset.range M,
      residualTape hκ h (f.top.cell n) * ∏ b ∈ f.lower, residualTape hκ h (b.cell n)) =
    ∑ i ∈ residualStagesBelow hκ h (f.top.cell M),
      ∑ n ∈ Finset.range M, residualStageTerm hκ h f i n := by
  classical
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro n hn
  let t := f.top.cell n
  by_cases hx : ∃ i, residualBlock hκ h i t
  · obtain ⟨i, hi⟩ := hx
    have htn : t ≤ f.top.cell M := affineCell_monotone f.top (Finset.mem_range.mp hn).le
    have hi' : i ∈ residualStagesBelow hκ h (f.top.cell M) :=
      (mem_residualStagesBelow hκ h).mpr (hi.2.trans_le (by exact_mod_cast htn))
    rw [Finset.sum_eq_single_of_mem i hi']
    · exact (ite_eq_left hi).symm
    · intro j _ hji
      exact ite_eq_right (fun hj => hji (residualBlock_unique hκ h hj hi))
  · have hzero : residualTape hκ h t = 0 := by simp only [residualTape, dite_eq_right hx]
    rw [show f.top.cell n = t from rfl, hzero, zero_mul]
    symm
    exact Finset.sum_eq_zero fun i _ => ite_eq_right fun hi => hx ⟨i, hi⟩

end

end

section
open Agafonov.Algthermo Filter Topology
open scoped Classical
noncomputable section

private theorem cell_le_linear (a : AffineForm) {M : ℕ} (hM : 0 < M) :
    a.cell M ≤ (a.slope + a.offset.natAbs) * M := by
  have ho : a.offset ≤ (a.offset.natAbs : ℤ) := by omega
  have H : a.cell M ≤ a.slope * M + a.offset.natAbs := by
    unfold AffineForm.cell
    have H' : (a.slope : ℤ) * (M : ℤ) + a.offset ≤
        ((a.slope * M + a.offset.natAbs : ℕ) : ℤ) := by
      simpa only [Nat.cast_add, Nat.cast_mul] using
        add_le_add (le_refl ((a.slope : ℤ) * (M : ℤ))) ho
    omega
  rw [Nat.add_mul]
  refine H.trans (Nat.add_le_add_left ?_ _)
  calc
    a.offset.natAbs = a.offset.natAbs * 1 := (Nat.mul_one _).symm
    _ ≤ a.offset.natAbs * M := Nat.mul_le_mul_left _ hM

private theorem stageDepth_eventually_cost_le (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ i : ℕ in atTop, 11 / ((i+1 : ℕ) : ℝ) ≤ ε := by
  obtain ⟨K, hK⟩ := exists_nat_gt ((11 : ℝ) / ε)
  filter_upwards [eventually_ge_atTop K] with i hi
  have hcast : (K : ℝ) ≤ ((i+1 : ℕ) : ℝ) := by exact_mod_cast (hi.trans (Nat.le_succ _))
  have h := (div_le_iff₀ hε).mp (hK.le.trans hcast)
  apply (div_le_iff₀ (by positivity : (0 : ℝ) < (i+1 : ℕ))).mpr
  simpa only [mul_comm] using h

/-- Every ordered affine residual product has zero average at all cutoffs. -/
theorem residualTape_moment_tendsto {B : Type*} {z : ℕ → B} {P : B → Prop} {κ : ℝ}
    (hκ : 0 < κ) (h : PastVarianceLowerBound z P κ)
    (F : Finset AffineForm) (hF : F.Nonempty) :
    Tendsto (scalarCesaro (fun n =>
      ∏ b ∈ F, residualTape hκ h (b.cell n))) atTop (𝓝 0) := by
  classical
  let f := orderAffineTest F hF
  let H := residualHorizon hκ h
  let w := residualTape hκ h
  have hF' : ∀ᶠ i : ℕ in atTop, f ∈ affineTestsAtDepth (i+1) := by
    obtain ⟨K, hK⟩ := eventually_atTop.mp (eventually_mem_affineTestsAtDepth F hF)
    filter_upwards [eventually_ge_atTop K] with i hi
    exact hK (i+1) (hi.trans (Nat.le_succ _))
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  let C : ℝ := (f.top.slope : ℝ) + (f.top.offset.natAbs : ℝ)
  have hC : 0 < C := by
    have ha : (0 : ℝ) < f.top.slope := by exact_mod_cast f.top.positive
    exact add_pos_of_pos_of_nonneg ha (Nat.cast_nonneg _)
  let δ := ε * κ / (8 * C)
  have hδ : 0 < δ := div_pos (mul_pos hε hκ) (by positivity)
  obtain ⟨J₀, hJ₀⟩ := eventually_atTop.mp (hF'.and (stageDepth_eventually_cost_le δ hδ))
  let E : ℝ := ∑ j ∈ Finset.range J₀, (H j : ℝ)
  obtain ⟨M₀, hM₀⟩ := exists_nat_gt (2 * E / ε)
  refine ⟨max M₀ 1, ?_⟩
  intro M hM
  have hMpos : 0 < M := (le_max_right M₀ 1).trans hM
  have hMR : (0 : ℝ) < M := by exact_mod_cast hMpos
  let T := f.top.cell M
  let J := residualStagesBelow hκ h T
  let G := fun j => ∑ n ∈ Finset.range M, residualStageTerm hκ h f j n
  have hbound (j : ℕ) :
      |G j| ≤ (if j < J₀ then (H j : ℝ) else 0) + δ * (H j : ℝ) := by
    by_cases hj : j < J₀
    · rw [ite_eq_left hj]
      exact (abs_residualStageSum_le_horizon hκ h f j M).trans
        (le_add_of_nonneg_right (mul_nonneg hδ.le (Nat.cast_nonneg _)))
    · rw [ite_eq_right hj, zero_add]
      have hh := hJ₀ j (le_of_not_gt hj)
      have H' := residualStageSum_bound hκ h f j M hh.1
      rw [mul_comm (11 : ℝ), mul_div_assoc] at H'
      rw [mul_comm (H j : ℝ)] at H'
      exact H'.trans (mul_le_mul_of_nonneg_right hh.2 (Nat.cast_nonneg _))
  have hsum : |∑ j ∈ J, G j| ≤ E + δ * (2 * (T : ℝ) / κ) := by
    calc
      _ ≤ ∑ j ∈ J, |G j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j ∈ J, ((if j < J₀ then (H j : ℝ) else 0) + δ * (H j : ℝ)) :=
        Finset.sum_le_sum fun j _ => hbound j
      _ ≤ _ := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_filter]
        apply add_le_add
        · exact Finset.sum_le_sum_of_subset_of_nonneg
            (fun j hj => Finset.mem_range.mpr (Finset.mem_filter.mp hj).2)
            (fun _ _ _ => Nat.cast_nonneg _)
        · exact mul_le_mul_of_nonneg_left (sum_residualHorizons_below hκ h T) hδ.le
  have hT : (T : ℝ) ≤ C * (M : ℝ) := by
    dsimp only [T, C]
    exact_mod_cast cell_le_linear f.top hMpos
  have hlast : δ * (2 * (T : ℝ) / κ) ≤ ε * (M : ℝ) / 4 := by
    calc
      _ ≤ δ * (2 * (C * M) / κ) := by
        gcongr
      _ = _ := by
        dsimp only [δ]
        (field_simp [hC.ne', hκ.ne']; ring)
  have hsmall : E < ε * (M : ℝ) / 2 := by
    have hM' : (M₀ : ℝ) ≤ M := by exact_mod_cast (le_max_left M₀ 1).trans hM
    have H' := (div_lt_iff₀ hε).mp (hM₀.trans_le hM')
    linarith
  have hE : |∑ n ∈ Finset.range M, ∏ b ∈ F, w (b.cell n)| = |∑ j ∈ J, G j| := by
    congr 1
    calc
      _ = ∑ n ∈ Finset.range M, w (f.top.cell n) * ∏ b ∈ f.lower, w (b.cell n) := by
        exact Finset.sum_congr rfl fun n _ => orderAffineTest_prod F hF _
      _ = _ := residualMoment_eq_stageSum hκ h f M
  change dist ((∑ n ∈ Finset.range M, ∏ b ∈ F, w (b.cell n)) / (M : ℝ)) 0 < ε
  rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos hMR, hE]
  have hεM : 0 < ε * (M : ℝ) := mul_pos hε hMR
  exact (div_lt_iff₀ hMR).mpr (by linarith only [hsum, hlast, hsmall, hεM])

/-- Positive affine-past indicator variance produces a bounded null kernel
with a positive correlation on the original physical time axis. -/
theorem exists_affineResidual {B : Type*} (z : ℕ → B) (P : B → Prop) (κ : ℝ)
    (hκ : 0 < κ) (h : PastVarianceLowerBound z P κ) :
    ∃ w : ℕ → ℝ, NullKernel none w ∧ (∀ t, |w t| ≤ 1) ∧
      κ / 2 ≤ limsup (scalarCesaro (fun t => w t * (if P (z t) then 1 else 0))) atTop := by
  classical
  let w := residualTape hκ h
  refine ⟨w, ⟨⟨1, residualTape_abs_le hκ h⟩, ?_⟩, residualTape_abs_le hκ h,
    residualTape_correlation hκ h⟩
  intro r hr f hf _
  let F := Finset.univ.image f
  have hF : F.Nonempty := ⟨f ⟨0, hr⟩, Finset.mem_image_of_mem f (Finset.mem_univ _)⟩
  have hm := residualTape_moment_tendsto hκ h F hF
  have hprod (n : ℕ) : (∏ b ∈ F, w (b.cell n)) = ∏ i, w ((f i).cell n) := by
    dsimp only [F]
    exact Finset.prod_image (fun _ _ _ _ e => hf e)
  refine hm.congr fun N => ?_
  unfold scalarCesaro
  apply congrArg (fun u : ℝ => u / (N : ℝ))
  exact Finset.sum_congr rfl (fun n _ => hprod n)

end

end

end Agafonov.Algthermo.Affine
