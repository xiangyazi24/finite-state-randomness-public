module
public import Agafonov.Algthermo.Heads.SharpnessProfiles
public import Agafonov.Algthermo.Heads.ParityDimension
public import Mathlib.Probability.StrongLaw
@[expose] public section

/-!
# Positive parity in the selected output

In the head-product example (Selection-based multi-head Kamae–Weiss,
§3.10.1), a nonzero flag reroutes at least one selected letter to a fair
independent filler. When all flags are zero, the full parity constraint
is visible in the selected letters. The limiting output bias is positive.
-/

namespace Agafonov.Algthermo.Heads

open Algthermo Filter MeasureTheory ProbabilityTheory Topology
open scoped BigOperators ENNReal Classical

noncomputable section

def profileScore {k r : ℕ} (hd : 0 < r*(k+1))
    (w : Fin (r+1) → (Fin (r*(k+1)) → Fin 2)) : ℝ :=
  kernelGroupParity (sharpnessSample (k := k) (w 0) (fun i => w i.succ ⟨0,hd⟩))

private theorem zero_flags_parity {k r : ℕ} (v : Fin (r*(k+1)) → Fin 2)
    (hzero : ∀ j : Fin r, sharpnessFlagsZero v j) :
    (∏ j : Fin r, kernelLetterSign (v (sharpnessRole j (Fin.last k)))) = kernelGroupParity v := by
  unfold kernelGroupParity
  have he := (finProdFinEquiv : Fin r × Fin (k+1) ≃ Fin (r*(k+1))).prod_comp (fun i : Fin (r*(k+1)) => kernelLetterSign (v i))
  rw [← he, Fintype.prod_prod_type]
  apply Finset.prod_congr rfl
  intro j _
  change kernelLetterSign (v (sharpnessRole j (Fin.last k))) =
    ∏ a : Fin (k+1), kernelLetterSign (v (sharpnessRole j a))
  rw [Fin.prod_univ_castSucc]
  have hprod : (∏ a : Fin k, kernelLetterSign (v (sharpnessRole j a.castSucc))) = 1 := by
    apply Finset.prod_eq_one
    intro a _
    rw [show v (sharpnessRole j a.castSucc) = 0 from hzero j a]
    simp [kernelLetterSign]
  rw [hprod, one_mul]

private theorem unbiased_mass_sign_sum {d : ℕ} (hd : 0 < d) :
    (∑ f : Fin d → Fin 2, biasedParityGroupMass 0 f * kernelLetterSign (f ⟨0,hd⟩)) = 0 := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  rw [← (Fin.consEquiv (fun _ : Fin (s+1) => Fin 2)).sum_comp]
  simp only [Fin.consEquiv, Equiv.coe_fn_mk, Fintype.sum_prod_type]
  rw [Fin.sum_univ_two]
  simp [biasedParityGroupMass, kernelLetterSign]

private theorem profile_filler_average {k r : ℕ} (hd : 0 < r*(k+1))
    (v : Fin (r*(k+1)) → Fin 2) :
    (∑ f : Fin r → (Fin (r*(k+1)) → Fin 2),
      (∏ j : Fin r, biasedParityGroupMass 0 (f j)) * profileScore hd (Fin.cons v f)) =
      if ∀ j : Fin r, sharpnessFlagsZero v j then kernelGroupParity v else 0 := by
  let e (j : Fin r) (b : Fin (r*(k+1)) → Fin 2) : ℝ :=
    biasedParityGroupMass 0 b * kernelLetterSign
      (if sharpnessFlagsZero v j then v (sharpnessRole j (Fin.last k)) else b ⟨0,hd⟩)
  have hsum : (∑ f : Fin r → (Fin (r*(k+1)) → Fin 2),
      (∏ j : Fin r, biasedParityGroupMass 0 (f j)) * profileScore hd (Fin.cons v f)) =
      ∏ j : Fin r, ∑ b : Fin (r*(k+1)) → Fin 2, e j b := by
    rw [Fintype.prod_sum]
    apply Finset.sum_congr rfl
    intro f _
    simp only [profileScore, Fin.cons_zero, Fin.cons_succ, sharpnessSample,
      kernelGroupParity, e, Finset.prod_mul_distrib]
  rw [hsum]
  by_cases h : ∀ j, sharpnessFlagsZero v j
  · rw [ite_eq_left h, ← zero_flags_parity v h]
    apply Finset.prod_congr rfl
    intro j _
    simp only [e, ite_eq_left (h j), ← Finset.sum_mul, biasedParityGroupMass_sum hd, one_mul]
  · rw [ite_eq_right h]
    push Not at h
    obtain ⟨j,hj⟩ := h
    have he : (∑ b : Fin (r*(k+1)) → Fin 2, e j b) = 0 := by
      simpa only [e, ite_eq_right hj] using unbiased_mass_sign_sum hd
    exact Finset.prod_eq_zero (Finset.mem_univ j) he

private theorem full_bias_mass_times_parity {d : ℕ} (v : Fin d → Fin 2) :
    biasedParityGroupMass 1 v * kernelGroupParity v = biasedParityGroupMass 1 v := by
  have h := kernelGroupParity_abs v
  by_cases ha : 0 ≤ kernelGroupParity v
  · rw [abs_of_nonneg ha] at h
    rw [h, mul_one]
  · rw [abs_of_neg (lt_of_not_ge ha)] at h
    have hc : kernelGroupParity v = -1 := by linarith
    simp [biasedParityGroupMass, hc]

private theorem profile_singleton_mass {k r : ℕ} (hd : 0 < r*(k+1))
    (w : Fin (r+1) → (Fin (r*(k+1)) → Fin 2)) :
    ((sharpnessProfileMeasure hd) {w}).toReal =
      biasedParityGroupMass 1 (w 0) * ∏ j : Fin r, biasedParityGroupMass 0 (w j.succ) := by
  unfold sharpnessProfileMeasure
  rw [Measure.pi_singleton, Fin.prod_univ_succ, ENNReal.toReal_mul, ENNReal.toReal_prod]
  simp only [sharpnessProfileCoordinate,Fin.cons_zero, Fin.cons_succ,
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    biasedParityGroupPMF_apply, ENNReal.toReal_ofReal (biasedParityGroupMass_nonneg 1 (by norm_num) _),
    ENNReal.toReal_ofReal (biasedParityGroupMass_nonneg 0 (by simp) _)]

private theorem profileScore_integrable {k r : ℕ} (hd : 0 < r*(k+1)) :
    Integrable (profileScore hd) (sharpnessProfileMeasure hd) := by
  apply Integrable.of_bound (measurable_of_countable _).aestronglyMeasurable 1
  exact ae_of_all _ (fun w => by rw [Real.norm_eq_abs, profileScore, kernelGroupParity_abs])

/-- The mean of the finite sampled parity is strictly positive. -/
theorem sharpnessProfile_mean_pos {k r : ℕ} (hd : 0 < r*(k+1)) :
    0 < ∫ w, profileScore hd w ∂(sharpnessProfileMeasure hd) := by
  rw [integral_countable (profileScore_integrable hd)]
  simp only [tsum_fintype, measureReal_def, profile_singleton_mass, smul_eq_mul]
  rw [← (Fin.consEquiv (fun _ : Fin (r+1) => Fin (r*(k+1)) → Fin 2)).sum_comp]
  simp only [Fintype.sum_prod_type, Fin.consEquiv, Equiv.coe_fn_mk, Fin.cons_zero, Fin.cons_succ,
    mul_assoc, ← Finset.mul_sum, profile_filler_average]
  let term (v : Fin (r*(k+1)) → Fin 2) : ℝ :=
    if ∀ j : Fin r, sharpnessFlagsZero v j then biasedParityGroupMass 1 v else 0
  have he (v : Fin (r*(k+1)) → Fin 2) : biasedParityGroupMass 1 v *
      (if ∀ j : Fin r, sharpnessFlagsZero v j then kernelGroupParity v else 0) = term v := by
    by_cases h : ∀ j : Fin r, sharpnessFlagsZero v j
    · simpa [term, h] using full_bias_mass_times_parity v
    · simp [term, h]
  simp only [he]
  let z : Fin (r*(k+1)) → Fin 2 := fun _ => 0
  have hz : 0 < term z := by
    have hf : ∀ j : Fin r, sharpnessFlagsZero z j := fun _ _ => rfl
    have hp : kernelGroupParity z = 1 := by simp [kernelGroupParity,kernelLetterSign,z]
    change 0 < (if (∀ j : Fin r, sharpnessFlagsZero z j) then biasedParityGroupMass 1 z else 0)
    rw [ite_eq_left hf,biasedParityGroupMass,hp]
    positivity
  apply hz.trans_le
  apply Finset.single_le_sum _ (Finset.mem_univ z)
  intro v _
  unfold term
  split
  · exact biasedParityGroupMass_nonneg 1 (by norm_num) _
  · exact le_rfl

/-- Almost every sharpness output has adaptive dimension less than one
at its specified number of heads. -/
theorem sharpnessOutput_ae_dimension {k r : ℕ} (hr : 0 < r) (hd : 0 < r*(k+1)) :
    ∀ᵐ ω ∂(sharpnessLaw hd),
      let x := parityGroupTape hd (sharpnessGroupCell (r*(k+1))) ω
      let R := sharpnessSelector k
      Multihead.adim r {output x (fun n => R.accepts (R.run x n).1 = true)} < 1 := by
  let μ := sharpnessLaw hd
  let X (m : ℕ) (ω : Sum ℕ ℕ → Fin (r*(k+1)) → Fin 2) : ℝ :=
    profileScore hd (sharpnessProfile k r m ω)
  have hMeas : Measurable (profileScore hd) := measurable_of_countable _
  have hint : Integrable (X 0) μ := by
    apply Integrable.of_bound (hMeas.comp (sharpnessProfile_measurable k r 0)).aestronglyMeasurable 1
    exact ae_of_all _ (fun w => by
      change ‖profileScore hd (sharpnessProfile k r 0 w)‖ ≤ 1
      rw [Real.norm_eq_abs,profileScore,kernelGroupParity_abs])
  have hident (m : ℕ) : IdentDistrib (X m) (X 0) μ μ := by
    apply IdentDistrib.comp (u := profileScore hd) _ hMeas
    exact ⟨(sharpnessProfile_measurable k r m).aemeasurable,
      (sharpnessProfile_measurable k r 0).aemeasurable,
      (sharpnessProfile_map hd m).trans (sharpnessProfile_map hd 0).symm⟩
  have hc : 0 < ∫ ω, X 0 ω ∂μ := by
    have H := sharpnessProfile_mean_pos hd
    rw [← sharpnessProfile_map hd 0, integral_map (sharpnessProfile_measurable k r 0).aemeasurable
      hMeas.aestronglyMeasurable] at H
    exact H
  have ha (i : Fin r) : 0 < 2^((k+1)*i.val) * sharpnessGroupPeriod (r*(k+1)) := by
    unfold sharpnessGroupPeriod
    positivity
  have hmono : StrictMono (fun i : Fin r => 2^((k+1)*i.val) * sharpnessGroupPeriod (r*(k+1))) := by
    intro i j hij
    apply Nat.mul_lt_mul_of_pos_right _ (by unfold sharpnessGroupPeriod; positivity)
    apply Nat.pow_lt_pow_right (by decide)
    exact Nat.mul_lt_mul_of_pos_left hij (Nat.succ_pos k)
  have hs := strong_law_ae_real X hint (fun i j hij =>
    (sharpnessProfile_indep hd hij).comp hMeas hMeas) hident
  filter_upwards [hs] with ω hω
  let x := parityGroupTape hd (sharpnessGroupCell (r*(k+1))) ω
  let R := sharpnessSelector k
  let y := output x (fun n => R.accepts (R.run x n).1 = true)
  have hX (m : ℕ) : X m ω = kernelGroupParity (fun j : Fin r => y
      (2^((k+1)*j.val)*sharpnessGroupPeriod (r*(k+1))*m + 2^((k+1)*j.val)*2)) := by
    unfold X profileScore
    congr 1
    funext j
    have H := sharpnessOutput_sample hd ω m j
    dsimp only at H
    rw [show 2^((k+1)*j.val)*sharpnessGroupPeriod (r*(k+1))*m + 2^((k+1)*j.val)*2 =
      sharpnessRank (k:=k) j m by unfold sharpnessRank; ring]
    exact H.symm
  exact adim_lt_one_of_affine_parity hr y _ _ ha hmono _ hc.ne'
    (by unfold scalarCesaro; simpa only [hX] using hω)

end
end Agafonov.Algthermo.Heads
