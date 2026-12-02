import Agafonov.Algthermo.CounterPinningComparison
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Topology.Piecewise
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.List.TakeDrop
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Free-start and hard-wall pressures and their critical derivatives for the binary
pinning model in *Partition functions of finite-state energies and loss of normality*, §6. -/

namespace Agafonov.Algthermo
open Filter Topology
open scoped BigOperators Classical
noncomputable section

private theorem walkHeight_append_initial (u v : List (Fin 2)) (i : ℕ) (hi : i ≤ u.length) :
    walkHeight (u ++ v) i = walkHeight u i := by
  unfold walkHeight
  rw [List.take_append_of_le_length hi]

private theorem walkHeight_append_shift (u v : List (Fin 2)) (j : ℕ) :
    walkHeight (u ++ v) (u.length + j) = walkHeight u u.length + walkHeight v j := by
  unfold walkHeight
  rw [List.take_append, Nat.add_sub_cancel_left,
    List.take_of_length_le (l := u) (Nat.le_add_right u.length j), List.take_length,
    List.map_append, List.sum_append]

private def minimumTimes (w : List (Fin 2)) : Finset ℕ :=
  (Finset.range w.length).filter fun i =>
    ∀ j ≤ w.length, walkHeight w (i + 1) ≤ walkHeight w j

private theorem minimumTimes_append (u v : List (Fin 2)) :
    (minimumTimes (u ++ v)).card ≤ (minimumTimes u).card + (minimumTimes v).card := by
  classical
  let s := minimumTimes (u ++ v)
  have left : (s.filter fun i => i < u.length).card ≤ (minimumTimes u).card := by
    apply Finset.card_le_card
    intro i hi
    obtain ⟨hi, hiu⟩ := Finset.mem_filter.mp hi
    unfold s minimumTimes at hi
    obtain ⟨_, H⟩ := Finset.mem_filter.mp hi
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_range.mpr hiu, fun j hj => ?_⟩
    have J : j ≤ (u ++ v).length := by rw [List.length_append]; omega
    have E := H j J
    rw [walkHeight_append_initial u v _ (Nat.succ_le_of_lt hiu),
      walkHeight_append_initial u v _ hj] at E
    exact E
  have right : (s.filter fun i => ¬i < u.length).card ≤ (minimumTimes v).card := by
    apply Finset.card_le_card_of_injOn (fun i => i - u.length)
    · intro i hi
      obtain ⟨hi, hiu⟩ := Finset.mem_filter.mp hi
      unfold s minimumTimes at hi
      obtain ⟨hi, H⟩ := Finset.mem_filter.mp hi
      have R := Finset.mem_range.mp hi
      rw [List.length_append] at R
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_range.mpr (show i - u.length < v.length by omega), fun j hj => ?_⟩
      have J : u.length + j ≤ (u ++ v).length := by rw [List.length_append]; omega
      have E := H (u.length + j) J
      have I : i + 1 = u.length + (i - u.length + 1) := by omega
      rw [I, walkHeight_append_shift, walkHeight_append_shift] at E
      exact le_of_add_le_add_left E
    · intro i hi j hj eq
      have I := (Finset.mem_filter.mp hi).2
      have J := (Finset.mem_filter.mp hj).2
      change i - u.length = j - u.length at eq
      omega
  rw [← Finset.card_filter_add_card_filter_not (s := s) (· < u.length)]
  exact Nat.add_le_add left right

/-- Minimum-visit energy is nonnegative for nonnegative reward. -/
theorem pinningEnergy_nonneg {ε : ℝ} (he : 0 ≤ ε) (w : List (Fin 2)) :
    0 ≤ pinningEnergy ε w := mul_nonneg he (Nat.cast_nonneg _)

/-- A minimum-visit energy is subadditive and grows at most linearly. -/
theorem pinningEnergy_isWordEnergy {ε : ℝ} (he : 0 ≤ ε) :
    IsWordEnergy (pinningEnergy ε) := by
  refine ⟨by simp [pinningEnergy], ?_, ε, ?_⟩
  · intro u v
    change ε * ((minimumTimes (u ++ v)).card : ℝ) ≤
      ε * ((minimumTimes u).card : ℝ) + ε * ((minimumTimes v).card : ℝ)
    rw [← mul_add, ← Nat.cast_add]
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (minimumTimes_append u v)) he
  · intro w
    rw [abs_of_nonneg (pinningEnergy_nonneg he w)]
    unfold pinningEnergy
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (by
      simpa only [Finset.card_range] using Finset.card_filter_le (Finset.range w.length) _)) he

private theorem sum_exp_ge_exp_mean {D : Type*} [Fintype D] [Nonempty D] (a : D → ℝ) :
    (Fintype.card D : ℝ) * Real.exp ((∑ x, a x) / (Fintype.card D : ℝ)) ≤
      ∑ x, Real.exp (a x) := by
  let C : ℝ := Fintype.card D
  let M : ℝ := (∑ x, a x) / C
  have hC : C ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have G : C ≤ (∑ x, Real.exp (a x)) / Real.exp M := by
    have E : ∑ x, (a x - M + 1) = C := by
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
      change (∑ x, a x) - C * M + C = C
      have Q : C * M = ∑ x, a x := by
        unfold M
        rw [mul_comm, div_mul_cancel₀ _ hC]
      rw [Q, sub_self, zero_add]
    rw [← E]
    simp only [div_eq_mul_inv, Finset.sum_mul]
    apply Finset.sum_le_sum
    intro x _
    simpa only [Real.exp_sub, div_eq_mul_inv] using Real.add_one_le_exp (a x - M)
  exact (le_div_iff₀ (Real.exp_pos M)).mp G

/-- Finite uniform averaging is bounded by the normalized log partition,
with the exact factor of one bit per binary input letter. -/
theorem uniformEnergy_le_pressureAtLength
    (A : List (Fin 2) → ℝ) (β : ℝ) {n : ℕ} (hn : 0 < n) :
    1 + β * uniformEnergyAtLength A n ≤ pressureAtLength A β n := by
  let a (w : Fin n → Fin 2) := Real.log 2 * (β * A (List.ofFn w))
  have H := sum_exp_ge_exp_mean a
  have C : (Fintype.card (Fin n → Fin 2) : ℝ) = (2 : ℝ)^n := by
    simp
  rw [C] at H
  have S : (∑ w, a w) = Real.log 2 * (β * ∑ w : Fin n → Fin 2, A (List.ofFn w)) := by
    simp only [a, Finset.mul_sum]
  rw [S] at H
  have P : (∑ w, Real.exp (a w)) = wordPartition A β n := by
    unfold wordPartition
    apply Finset.sum_congr rfl
    intro w _
    exact (Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2) _).symm
  rw [P] at H
  have h2 : (0 : ℝ) < 2 := by norm_num
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hp : (0 : ℝ) < (2 : ℝ)^n := pow_pos h2 _
  have L := Real.log_le_log (mul_pos hp (Real.exp_pos _)) H
  rw [Real.log_mul hp.ne' (Real.exp_ne_zero _), Real.log_pow, Real.log_exp] at L
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  unfold pressureAtLength logBits uniformEnergyAtLength
  apply (le_div_iff₀ hnR).mpr
  apply (le_div_iff₀ hlog).mpr
  calc
    _ = (n : ℝ) * Real.log 2 +
        Real.log 2 * (β * ∑ w : Fin n → Fin 2, A (List.ofFn w)) / (2 : ℝ)^n := by
      field_simp [hnR.ne', hp.ne']
      ring
    _ ≤ _ := L

/-- A positive flat pressure forces zero uniform mean for a nonnegative
energy. This avoids any contact-count estimate once pressure is known. -/
theorem uniformMeanEnergy_eq_zero_of_flat_pressure
    (A : List (Fin 2) → ℝ) (hA : ∀ w, 0 ≤ A w) {β : ℝ} (hβ : 0 < β)
    (hP : Tendsto (pressureAtLength A β) atTop (𝓝 1)) :
    uniformMeanEnergy A = 0 := by
  have lower (n : ℕ) : 0 ≤ uniformEnergyAtLength A n := by
    exact div_nonneg (div_nonneg (Finset.sum_nonneg fun w _ => hA (List.ofFn w))
      (by positivity)) (Nat.cast_nonneg _)
  have U : Tendsto (fun n => (pressureAtLength A β n - 1) / β) atTop (𝓝 0) := by
    simpa only [sub_self, zero_div] using (hP.sub (tendsto_const_nhds (x := (1 : ℝ)))).div_const β
  have T : Tendsto (uniformEnergyAtLength A) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds U
    · exact Eventually.of_forall lower
    · filter_upwards [eventually_ge_atTop 1] with n hn
      apply (le_div_iff₀ hβ).mpr
      apply le_sub_iff_add_le.mpr
      simpa only [add_comm, mul_comm] using uniformEnergy_le_pressureAtLength A β
        (show 0 < n from lt_of_lt_of_le Nat.zero_lt_one hn)
  exact T.limsup_eq

/-- The pinning pressure is strictly above one on the supercritical interval. -/
theorem pinningFreePressure_gt_one {ε β : ℝ} (he : 0 < ε) (hβ : 1 / ε < β) :
    1 < pinningFreePressure ε β := by
  rw [pinningFreePressure, if_neg (not_le_of_gt hβ)]
  let t := β * ε
  let y := (2 : ℝ) ^ t
  have ht : 1 < t := (div_lt_iff₀ he).mp hβ
  have h2 : (0 : ℝ) < 2 := by norm_num
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hy : 2 < y := by
    simpa only [y, Real.rpow_one] using
      Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) ht
  have hsub : 0 < y - 1 := sub_pos.mpr ((by norm_num : (1 : ℝ) < 2).trans hy)
  have hlogy : Real.log y = t * Real.log 2 := Real.log_rpow h2 t
  have quad : (4 : ℝ) * (y - 1) < y ^ 2 := by
    calc
      _ < 4 * (y - 1) + (y - 2) ^ 2 := lt_add_of_pos_right _ (pow_pos (sub_pos.mpr hy) _)
      _ = _ := by ring
  have H := Real.log_lt_log (mul_pos (by norm_num : (0 : ℝ) < 4) hsub) quad
  rw [Real.log_mul (by norm_num : (4 : ℝ) ≠ 0) hsub.ne', Real.log_pow, hlogy] at H
  have L4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]
    norm_num
  rw [L4] at H
  have K : Real.log (y - 1) < (t - 1) * (Real.log 2 * 2) := by
    apply (add_lt_add_iff_left (2 * Real.log 2)).mp
    calc
      _ < (2 : ℝ) * (t * Real.log 2) := H
      _ = _ := by ring
  have J : logBits (y - 1) / 2 < t - 1 := by
    unfold logBits
    rw [div_div]
    exact (div_lt_iff₀ (mul_pos hl h2)).mpr K
  exact lt_sub_iff_add_lt.mpr (by simpa only [add_comm] using
    (lt_sub_iff_add_lt.mp J))

/-- The closed form of the pressure identifies the full normal interval,
including its critical endpoint. -/
theorem normalTemperatures_pinning {ε : ℝ} (he : 0 < ε)
    (hmean : uniformMeanEnergy (pinningEnergy ε) = 0)
    (pressure : ∀ β, wordPressure (pinningEnergy ε) β = pinningFreePressure ε β) :
    normalTemperatures (pinningEnergy ε) = Set.Iic (1 / ε) := by
  ext β
  change (wordPressure (pinningEnergy ε) β = logBits 2 + β * uniformMeanEnergy (pinningEnergy ε))
    ↔ β ≤ 1 / ε
  rw [pressure, hmean, mul_zero, add_zero]
  have two : logBits 2 = 1 := by
    unfold logBits
    exact div_self (Real.log_pos (by norm_num)).ne'
  rw [two]
  constructor
  · intro H
    exact le_of_not_gt fun h => (ne_of_gt (pinningFreePressure_gt_one he h)) H
  · intro H
    rw [pinningFreePressure, if_pos H]

private def rewardWeight (e b : ℝ) : ℝ := (2 : ℝ) ^ (b * e)

private theorem rewardWeight_critical {e : ℝ} (he : 0 < e) :
    rewardWeight e (1/e) = 2 := by
  rw [rewardWeight, one_div, inv_mul_cancel₀ he.ne', Real.rpow_one]

private theorem rewardWeight_mono {e : ℝ} (he : 0 < e) :
    StrictMono (rewardWeight e) := fun _ _ h =>
  Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (mul_lt_mul_of_pos_right h he)

private theorem rewardWeight_deriv (e b : ℝ) :
    HasDerivAt (rewardWeight e) (Real.log 2 * e * rewardWeight e b) b := by
  have H : HasDerivAt (fun t : ℝ => Real.log 2 * (t*e)) (Real.log 2 * e) b := by
    simpa only [id_eq, one_mul] using ((hasDerivAt_id b).mul_const e).const_mul (Real.log 2)
  have T := (Real.hasDerivAt_exp (Real.log 2 * (b*e))).comp b H
  unfold rewardWeight
  simpa only [Function.comp_def, ← Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2),
    mul_comm ((2 : ℝ) ^ (b*e))] using T

private def pressureSlope (e b : ℝ) : ℝ :=
  e * (rewardWeight e b - 2) / (2 * (rewardWeight e b - 1))

private def rewardedPressure (e b : ℝ) : ℝ := b * e - logBits (rewardWeight e b - 1) / 2

private theorem rewardedPressure_critical {e : ℝ} (he : 0 < e) :
    rewardedPressure e (1/e) = 1 := by
  rw [rewardedPressure, rewardWeight_critical he, one_div, inv_mul_cancel₀ he.ne']
  norm_num [logBits]

private theorem rewardedPressure_deriv {e b : ℝ} (hb : 1 < rewardWeight e b) :
    HasDerivAt (rewardedPressure e) (pressureSlope e b) b := by
  have hn : rewardWeight e b - 1 ≠ 0 := (sub_pos.mpr hb).ne'
  have hl : Real.log (2 : ℝ) ≠ 0 := (Real.log_pos (by norm_num)).ne'
  have H := (hasDerivAt_id b).mul_const e |>.sub
    ((((Real.hasDerivAt_log hn).comp b ((rewardWeight_deriv e b).sub_const 1)).div_const
      (Real.log 2)).div_const 2)
  apply H.congr_deriv
  change 1 * e - ((rewardWeight e b - 1)⁻¹ * (Real.log 2 * e * rewardWeight e b) /
    Real.log 2 / 2) = pressureSlope e b
  unfold pressureSlope
  field_simp [hn, hl]
  ring

private theorem slope_critical {e : ℝ} (he : 0 < e) : pressureSlope e (1/e) = 0 := by
  rw [pressureSlope, rewardWeight_critical he, sub_self, mul_zero, zero_div]

private theorem pinning_pressure_deriv {e : ℝ} (he : 0 < e) (b : ℝ) :
    HasDerivAt (pinningFreePressure e)
      (if b ≤ 1/e then 0 else pressureSlope e b) b := by
  let c : ℝ := 1/e
  have critical := rewardWeight_critical he
  have left : Set.EqOn (pinningFreePressure e) (fun _ => 1) (Set.Iic c) := by
    intro t ht
    exact if_pos ht
  have right : Set.EqOn (pinningFreePressure e) (rewardedPressure e) (Set.Ici c) := by
    intro t ht
    rcases eq_or_lt_of_le (show c ≤ t from ht) with rfl | h
    · rw [rewardedPressure_critical he]
      exact if_pos le_rfl
    · exact if_neg h.not_ge
  rcases lt_trichotomy b c with h | rfl | h
  · rw [if_pos h.le]
    exact (((hasDerivAt_const b (1:ℝ)).hasDerivWithinAt).congr_of_mem left
      (show b ∈ Set.Iic c from h.le)).hasDerivAt (Iic_mem_nhds h)
  · rw [if_pos (le_rfl : c ≤ 1/e)]
    have hl : HasDerivWithinAt (pinningFreePressure e) 0 (Set.Iic c) c :=
      ((hasDerivAt_const c (1:ℝ)).hasDerivWithinAt).congr_of_mem left Set.self_mem_Iic
    have hb : 1 < rewardWeight e c := by rw [critical]; norm_num
    have hd : HasDerivAt (rewardedPressure e) 0 c := by
      exact (rewardedPressure_deriv hb).congr_deriv (show pressureSlope e c = 0 from slope_critical he)
    have hr : HasDerivWithinAt (pinningFreePressure e) 0 (Set.Ici c) c :=
      hd.hasDerivWithinAt.congr_of_mem right Set.self_mem_Ici
    exact (hl.union hr).hasDerivAt (by rw [Set.Iic_union_Ici]; exact Filter.univ_mem)
  · rw [if_neg h.not_ge]
    have hb : 1 < rewardWeight e b := by
      have ht := rewardWeight_mono he h
      rw [critical] at ht
      exact lt_trans (by norm_num) ht
    exact ((rewardedPressure_deriv hb).hasDerivWithinAt.congr_of_mem right
      (show b ∈ Set.Ici c from h.le)).hasDerivAt (Ici_mem_nhds h)

private theorem contDiff_pinning_free {e : ℝ} (he : 0 < e) :
    ContDiff ℝ 1 (pinningFreePressure e) := by
  rw [contDiff_one_iff_hasFDerivAt]
  have hcontinuous : Continuous (deriv (pinningFreePressure e)) := by
    let c : ℝ := 1/e
    have hd : deriv (pinningFreePressure e) =
      (Set.Iic c).piecewise (fun _ : ℝ => 0) (pressureSlope e) :=
      funext fun b => (pinning_pressure_deriv he b).deriv
    rw [hd]
    have hC : Continuous (rewardWeight e) := continuous_iff_continuousAt.mpr
      fun b => (rewardWeight_deriv e b).continuousAt
    apply continuous_piecewise
    · intro t ht
      rw [frontier_Iic] at ht
      rw [Set.mem_singleton_iff.mp ht]
      exact (slope_critical he).symm
    · exact continuous_const.continuousOn
    · rw [Set.compl_Iic, closure_Ioi]
      unfold pressureSlope
      apply (continuous_const.mul (hC.sub continuous_const)).continuousOn.div
        (continuous_const.mul (hC.sub continuous_const)).continuousOn
      intro b hb
      have H := (rewardWeight_mono he).monotone hb
      rw [rewardWeight_critical he] at H
      exact mul_ne_zero (by norm_num) ((sub_pos.mpr (lt_of_lt_of_le (by norm_num) H)).ne')
  refine ⟨fun t => ContinuousLinearMap.toSpanSingletonLIE ℝ ℝ
    (deriv (pinningFreePressure e) t), ?_, ?_⟩
  · exact (ContinuousLinearMap.toSpanSingletonLIE ℝ ℝ).continuous.comp hcontinuous
  · intro t
    change HasFDerivAt (pinningFreePressure e)
      (ContinuousLinearMap.toSpanSingleton ℝ (deriv (pinningFreePressure e) t)) t
    rw [(pinning_pressure_deriv he t).deriv]
    exact (pinning_pressure_deriv he t).hasFDerivAt

private theorem slope_deriv_critical {e : ℝ} (he : 0 < e) :
    HasDerivAt (pressureSlope e) (e^2 * Real.log 2) (1/e) := by
  have H := rewardWeight_deriv e (1/e)
  have hn : 2 * (rewardWeight e (1/e) - 1) ≠ 0 := by
    rw [rewardWeight_critical he]
    norm_num
  have Hd := ((H.sub_const 2).const_mul e).div ((H.sub_const 1).const_mul 2) hn
  apply Hd.congr_deriv
  rw [rewardWeight_critical he]
  ring

private theorem not_differentiable_pinning_slope {e : ℝ} (he : 0 < e) :
    ¬ DifferentiableAt ℝ (deriv (pinningFreePressure e)) (1/e) := by
  intro h
  let c : ℝ := 1/e
  have hl : HasDerivWithinAt (deriv (pinningFreePressure e)) 0 (Set.Iic c) c :=
    ((hasDerivAt_const c (0:ℝ)).hasDerivWithinAt).congr_of_mem (by
      intro b hb
      simpa only [if_pos (show b ≤ 1/e from hb)] using (pinning_pressure_deriv he b).deriv) Set.self_mem_Iic
  have hr : HasDerivWithinAt (deriv (pinningFreePressure e))
      (e^2 * Real.log 2) (Set.Ici c) c :=
    (slope_deriv_critical he).hasDerivWithinAt.congr_of_mem (by
      intro b hb
      rcases eq_or_lt_of_le (show c ≤ b from hb) with rfl | H
      · rw [show pressureSlope e c = 0 from slope_critical he]
        simpa only [if_pos (show c ≤ 1/e from le_rfl)] using (pinning_pressure_deriv he c).deriv
      · simpa only [if_neg (show ¬ b ≤ 1/e from H.not_ge)] using
          (pinning_pressure_deriv he b).deriv) Set.self_mem_Ici
  have Hₗ := hl.derivWithin (uniqueDiffWithinAt_Iic c)
  have Hᵣ := hr.derivWithin (uniqueDiffWithinAt_Ici c)
  rw [h.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Iic c)] at Hₗ
  rw [h.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ici c)] at Hᵣ
  exact (mul_pos (pow_pos he 2) (Real.log_pos (by norm_num))).ne' (Hᵣ.symm.trans Hₗ)

/-- The hard-wall and free-start pressures agree, with a continuous first
derivative and a jump in the second derivative at the critical reward. -/
theorem pinningPressure : PinningPressureStatement := by
  intro ε he
  dsimp only
  have pressure (β : ℝ) : wordPressure (pinningEnergy ε) β = pinningFreePressure ε β :=
    PinningEstimate.free_pinning_pressure_eq he β
  have free_limit (β : ℝ) :
      Tendsto (pressureAtLength (pinningEnergy ε) β) atTop (𝓝 (pinningFreePressure ε β)) :=
    PinningEstimate.free_pinning_limit he β
  have htest : 0 < 1 / ε := one_div_pos.mpr he
  have hflat : Tendsto (pressureAtLength (pinningEnergy ε) (1 / ε)) atTop (𝓝 1) := by
    simpa only [pinningFreePressure, if_pos le_rfl] using free_limit (1 / ε)
  have hmean : uniformMeanEnergy (pinningEnergy ε) = 0 :=
    uniformMeanEnergy_eq_zero_of_flat_pressure (pinningEnergy ε)
      (pinningEnergy_nonneg he.le) htest hflat
  rw [show wordPressure (pinningEnergy ε) = pinningFreePressure ε from funext pressure]
  refine ⟨pinningEnergy_isWordEnergy he.le, hmean, ?_, ?_,
    normalTemperatures_pinning he hmean pressure, ?_, ?_⟩
  · intro w
    simpa [hmean] using pinningEnergy_nonneg he.le w
  · intro β
    refine ⟨rfl, ?_⟩
    exact PinningEstimate.hardWall_pinning_limit he β
  · exact contDiff_pinning_free he
  · exact not_differentiable_pinning_slope he

end
end Agafonov.Algthermo

#print axioms Agafonov.Algthermo.pinningEnergy_nonneg
#print axioms Agafonov.Algthermo.pinningEnergy_isWordEnergy
#print axioms Agafonov.Algthermo.uniformEnergy_le_pressureAtLength
#print axioms Agafonov.Algthermo.uniformMeanEnergy_eq_zero_of_flat_pressure
#print axioms Agafonov.Algthermo.pinningFreePressure_gt_one
#print axioms Agafonov.Algthermo.normalTemperatures_pinning
#print axioms Agafonov.Algthermo.pinningPressure
