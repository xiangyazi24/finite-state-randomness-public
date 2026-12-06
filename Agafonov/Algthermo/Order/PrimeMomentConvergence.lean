module
public import Agafonov.Algthermo.Order.PrimeSignSecondMoments
public import Mathlib.Analysis.PSeries
public import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
@[expose] public section

/-!
# Almost-sure convergence of the prime sign moments on dyadic scales

For the existence argument in item 7, the block moment of the independent
prime signs has summable normalized second moments on each sequence `a * 2^j`.
This gives simultaneous almost-sure convergence on those sequences.
-/

namespace Agafonov.Algthermo.Order

open Agafonov.Algthermo MeasureTheory Filter Topology
open scoped BigOperators ENNReal

noncomputable section

/-- If the square integrals of a sequence of real random variables are
summable, the sequence converges to zero almost surely. -/
theorem ae_tendsto_of_summable_second_moments {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (Y : ℕ → Ω → ℝ)
    (hInt : ∀ j, Integrable (fun z => Y j z ^ 2) μ)
    (hSum : Summable (fun j => ∫ z, Y j z ^ 2 ∂μ)) :
    ∀ᵐ z ∂μ, Tendsto (fun j => Y j z) atTop (𝓝 0) := by
  have htail (ε : ℝ) (hε : 0 < ε) : ∀ᵐ z ∂μ, ∀ᶠ j in atTop, |Y j z| < ε := by
    have hbound (j : ℕ) : μ {z | ε ≤ |Y j z|} ≤
        ENNReal.ofReal ((∫ z, Y j z ^ 2 ∂μ) / ε ^ 2) := by
      let E : Set Ω := {z | ε ≤ |Y j z|}
      let H : Set Ω := {z | ε ^ 2 ≤ Y j z ^ 2}
      have hsub : E ⊆ H := by
        intro z hz
        change ε ≤ |Y j z| at hz
        change ε ^ 2 ≤ Y j z ^ 2
        simpa only [sq_abs] using pow_le_pow_left₀ hε.le hz 2
      have hMarkov : ε ^ 2 * μ.real H ≤ ∫ z, Y j z ^ 2 ∂μ :=
        mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun z => sq_nonneg (Y j z))
          (hInt j) (ε ^ 2)
      have hreal : μ.real E ≤ (∫ z, Y j z ^ 2 ∂μ) / ε ^ 2 := by
        rw [le_div_iff₀ (sq_pos_of_pos hε), mul_comm (μ.real E)]
        exact (mul_le_mul_of_nonneg_left (measureReal_mono hsub) (sq_nonneg ε)).trans hMarkov
      change μ E ≤ _
      calc
        μ E = ENNReal.ofReal (μ.real E) := by
          rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top μ E)]
        _ ≤ _ := ENNReal.ofReal_le_ofReal hreal
    have hscaled : Summable (fun j => (∫ z, Y j z ^ 2 ∂μ) / ε ^ 2) := by
      simpa only [div_eq_mul_inv] using hSum.mul_right ((ε ^ 2)⁻¹)
    have hfinite : (∑' j, μ {z | ε ≤ |Y j z|}) ≠ ∞ :=
      ne_top_of_le_ne_top hscaled.tsum_ofReal_ne_top (tsum_le_tsum hbound)
    simpa only [Set.mem_ofPred_eq, not_le] using ae_eventually_notMem hfinite
  let ε (k : ℕ) : ℝ := 1 / ((k : ℝ) + 1)
  have hε : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hεpos (k : ℕ) : 0 < ε k := by dsimp [ε]; positivity
  filter_upwards [ae_all_iff.mpr (fun k => htail (ε k) (hεpos k))] with z hz
  apply Metric.tendsto_nhds.mpr
  intro r hr
  obtain ⟨k, hk⟩ := (hε.eventually (gt_mem_nhds hr)).exists
  filter_upwards [hz k] with j hj
  simpa only [Real.dist_eq, sub_zero] using hj.trans hk

private theorem primeShiftMoment_abs (S : Finset ℕ) (n : ℕ) (z : ℕ → Fin 2) :
    |primeShiftMoment S n z| = 1 := by
  unfold primeShiftMoment
  rw [Finset.abs_prod]
  have hsign (c : Fin 2) : |kernelLetterSign c| = 1 := by
    by_cases h : c = 0 <;> norm_num [kernelLetterSign, h]
  simp only [hsign, Finset.prod_const_one]

private theorem primeShiftMoment_measurable (S : Finset ℕ) (n : ℕ) :
    Measurable (primeShiftMoment S n) := by
  unfold primeShiftMoment
  refine Finset.measurable_prod _ (fun s _ => ?_)
  simp only [primeBitTape_sign]
  exact Finset.measurable_prod _ fun p _ =>
    ((measurable_of_finite kernelLetterSign).comp (measurable_pi_apply p)).pow_const _

private theorem primeShiftAverage_sq_integrable (S : Finset ℕ) {N : ℕ} (hN : 0 < N) :
    Integrable (fun z => (scalarCesaro (fun n => primeShiftMoment S n z) N) ^ 2)
      primeBitMeasure := by
  have hm : Measurable (fun z => scalarCesaro (fun n => primeShiftMoment S n z) N) := by
    unfold scalarCesaro
    exact (Finset.measurable_sum _ (fun n _ => primeShiftMoment_measurable S n)).div_const (N : ℝ)
  apply Integrable.of_bound (hm.pow_const 2).aestronglyMeasurable 1
  exact ae_of_all _ fun z => by
    have hN' : 0 < (N : ℝ) := by exact_mod_cast hN
    have habs : |scalarCesaro (fun n => primeShiftMoment S n z) N| ≤ 1 := by
      rw [scalarCesaro, abs_div, abs_of_nonneg hN'.le, div_le_iff₀ hN', one_mul]
      calc
        _ ≤ ∑ n ∈ Finset.range N, |primeShiftMoment S n z| :=
          Finset.abs_sum_le_sum_abs _ _
        _ = (N : ℝ) := by simp [primeShiftMoment_abs]
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    simpa only [sq_abs, one_pow] using pow_le_pow_left₀ (abs_nonneg _) habs 2

private theorem primeShiftAverage_second_le {S : Finset ℕ} {s W K N : ℕ}
    (hs : s ∈ S) (hS : ∀ t ∈ S, t ≤ W) (hK : W < K) (hN : 0 < N) :
    (∫ z, (scalarCesaro (fun n => primeShiftMoment S n z) N) ^ 2 ∂primeBitMeasure) ≤
      (Real.sqrt (N + W) * Real.exp (2 * Real.sqrt K)) / (N : ℝ) +
        (S.card : ℝ) * ((N + W : ℝ) / (N : ℝ)) / (K : ℝ) := by
  have hn : 0 < (N : ℝ) := by exact_mod_cast hN
  have hk : 0 < (K : ℝ) := by exact_mod_cast (show 0 < K by omega)
  simp only [scalarCesaro, div_pow, integral_div]
  calc
    _ ≤ ((N : ℝ) * (Real.sqrt (N + W) * Real.exp (2 * Real.sqrt K)) +
        (N : ℝ) * S.card * ((N + W : ℝ) / K)) / (N : ℝ) ^ 2 :=
      div_le_div_of_nonneg_right (primeShiftMoment_second_le hs hS hK) (sq_nonneg _)
    _ = _ := by field_simp [hn.ne', hk.ne']

private theorem exp_eighth_div_sqrt_two_lt_one :
    Real.exp (1 / 8) / Real.sqrt 2 < 1 := by
  have he : (7 : ℝ) / 8 ≤ (Real.exp (1 / 8))⁻¹ := by
    rw [← Real.exp_neg]
    have h := Real.add_one_le_exp (-(1 / 8 : ℝ))
    linarith
  have hmul : (7 : ℝ) / 8 * Real.exp (1 / 8) ≤ 1 :=
    (le_div_iff₀ (Real.exp_pos _)).mp (by simpa only [one_div] using he)
  have he' : Real.exp (1 / 8) ≤ 8 / 7 := by linarith
  have hroot : (8 : ℝ) / 7 < Real.sqrt 2 := Real.lt_sqrt_of_sq_lt (by norm_num)
  exact (div_lt_one (Real.sqrt_pos.2 (by norm_num))).2 (he'.trans_lt hroot)

private theorem sqrt_two_pow (j : ℕ) : Real.sqrt ((2 : ℝ) ^ j) = Real.sqrt 2 ^ j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ, pow_succ, Real.sqrt_mul (by positivity), ih]

private theorem primeShiftAverage_dyadic_second_le {S : Finset ℕ} {s W a j : ℕ}
    (hs : s ∈ S) (hS : ∀ t ∈ S, t ≤ W) (ha : 0 < a) (hj : 16 * (W + 1) ≤ j) :
    (∫ z, (scalarCesaro (fun n => primeShiftMoment S n z) (a * 2 ^ j)) ^ 2
      ∂primeBitMeasure) ≤
      (Real.sqrt ((a : ℝ) + W) / a) * (Real.exp (1 / 8) / Real.sqrt 2) ^ j +
        ((S.card : ℝ) * (((a : ℝ) + W) / a) * 1024) / (j : ℝ) ^ 2 := by
  let q := j / 16
  let K := q ^ 2
  let N := a * 2 ^ j
  have hq : W + 1 ≤ q := by dsimp [q]; omega
  have hqK : q ≤ K := by
    simpa only [K, pow_two, mul_one] using Nat.mul_le_mul_left q (show 1 ≤ q by omega)
  have hKW : W < K := by omega
  have hN : 0 < N := by dsimp [N]; positivity
  have ha' : 0 < (a : ℝ) := by exact_mod_cast ha
  have hj' : 0 < (j : ℝ) := by exact_mod_cast (show 0 < j by omega)
  have hK' : 0 < (K : ℝ) := by exact_mod_cast (show 0 < K by omega)
  have hN' : 0 < (N : ℝ) := by exact_mod_cast hN
  have hNcast : (N : ℝ) = (a : ℝ) * (2 : ℝ) ^ j := by
    simp only [N, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  have hKcast : (K : ℝ) = (q : ℝ) ^ 2 := by simp only [K, Nat.cast_pow]
  have hpowpos : 0 < (2 : ℝ) ^ j := by positivity
  have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ j := by
    simpa only [one_pow] using pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) (by norm_num : (1 : ℝ) ≤ 2) j
  have hshift : (N + W : ℝ) ≤ ((a : ℝ) + W) * (2 : ℝ) ^ j := by
    rw [hNcast, add_mul]
    apply add_le_add_right _ _
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg W)
  have hroot : Real.sqrt (N + W) ≤ Real.sqrt ((a : ℝ) + W) * Real.sqrt 2 ^ j := by
    rw [← sqrt_two_pow, ← Real.sqrt_mul (by positivity : 0 ≤ (a : ℝ) + W)]
    exact Real.sqrt_le_sqrt hshift
  have hexp : Real.exp (2 * Real.sqrt K) ≤ Real.exp (1 / 8) ^ j := by
    rw [hKcast, Real.sqrt_sq (Nat.cast_nonneg q), ← Real.exp_nat_mul]
    have hq' : (q : ℝ) * 16 ≤ (j : ℝ) := by
      exact_mod_cast (show q * 16 ≤ j by dsimp [q]; omega)
    exact Real.exp_monotone (by linarith)
  have hgeom : (Real.sqrt (N + W) * Real.exp (2 * Real.sqrt K)) / (N : ℝ) ≤
      (Real.sqrt ((a : ℝ) + W) / a) * (Real.exp (1 / 8) / Real.sqrt 2) ^ j := by
    calc
      _ ≤ (Real.sqrt ((a : ℝ) + W) * Real.sqrt 2 ^ j * Real.exp (1 / 8) ^ j) / (N : ℝ) :=
        div_le_div_of_nonneg_right
          (mul_le_mul hroot hexp (Real.exp_nonneg _) (by positivity)) hN'.le
      _ = (Real.sqrt ((a : ℝ) + W) / a) *
          (Real.sqrt 2 * Real.exp (1 / 8) / 2) ^ j := by
        rw [hNcast, div_pow, mul_pow]
        field_simp [ha'.ne', hpowpos.ne']
      _ = _ := by
        have H : Real.sqrt 2 * Real.exp (1 / 8) / 2 = Real.exp (1 / 8) / Real.sqrt 2 := by
          apply (div_eq_div_iff (by norm_num) (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne').mpr
          calc
            _ = (Real.sqrt 2)^2 * Real.exp (1 / 8) := by ring
            _ = _ := by rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), mul_comm]
        rw [H]
  have hkLower : ((j : ℝ) / 32) ^ 2 ≤ (K : ℝ) := by
    rw [hKcast]
    apply pow_le_pow_left₀ (by positivity) _ 2
    have hq' : (j : ℝ) ≤ 32 * (q : ℝ) := by
      exact_mod_cast (show j ≤ 32 * q by dsimp [q]; omega)
    linarith
  have hratio : (N + W : ℝ) / (N : ℝ) ≤ ((a : ℝ) + W) / a := by
    calc
      _ ≤ (((a : ℝ) + W) * (2 : ℝ) ^ j) / (N : ℝ) :=
        div_le_div_of_nonneg_right hshift hN'.le
      _ = _ := by
        rw [hNcast]
        field_simp [ha'.ne', hpowpos.ne']
  have hpoly : (S.card : ℝ) * ((N + W : ℝ) / (N : ℝ)) / K ≤
      ((S.card : ℝ) * (((a : ℝ) + W) / a) * 1024) / (j : ℝ) ^ 2 := by
    calc
      _ ≤ ((S.card : ℝ) * (((a : ℝ) + W) / a)) / (K : ℝ) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hratio (by positivity)) hK'.le
      _ ≤ ((S.card : ℝ) * (((a : ℝ) + W) / a)) / (((j : ℝ) / 32) ^ 2) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hkLower
      _ = _ := by
        field_simp [hj'.ne']
        ring
  exact (primeShiftAverage_second_le hs hS hKW hN).trans (add_le_add hgeom hpoly)

/-- The prime sign moment for a nonempty shift set tends to zero almost
surely at horizons `a * 2^j`, for each fixed positive integer `a`. -/
theorem ae_primeShiftMoment_dyadic_of_pos (S : Finset ℕ) (hS : S.Nonempty)
    (a : ℕ) (ha : 0 < a) :
    ∀ᵐ z ∂primeBitMeasure, Tendsto
      (fun j : ℕ => scalarCesaro (fun n => primeShiftMoment S n z) (a * 2 ^ j))
      atTop (𝓝 0) := by
  obtain ⟨s, hs⟩ := hS
  let W := S.max' ⟨s, hs⟩
  have hW : ∀ t ∈ S, t ≤ W := fun t ht => Finset.le_max' _ _ ht
  let Y (j : ℕ) (z : ℕ → Fin 2) := scalarCesaro (fun n => primeShiftMoment S n z) (a * 2 ^ j)
  apply ae_tendsto_of_summable_second_moments primeBitMeasure Y
  · intro j
    exact primeShiftAverage_sq_integrable S (by positivity)
  · let ρ : ℝ := Real.exp (1 / 8) / Real.sqrt 2
    let A : ℝ := Real.sqrt ((a : ℝ) + W) / a
    let B : ℝ := (S.card : ℝ) * (((a : ℝ) + W) / a) * 1024
    let J : ℕ := 16 * (W + 1)
    have hρ : 0 ≤ ρ := div_nonneg (Real.exp_nonneg _) (Real.sqrt_nonneg _)
    have hgeom : Summable (fun j : ℕ => A * ρ ^ j) :=
      (summable_geometric_of_lt_one hρ exp_eighth_div_sqrt_two_lt_one).mul_left A
    have hpoly : Summable (fun j : ℕ => B / (j : ℝ) ^ 2) := by
      simpa only [div_eq_mul_inv, one_mul] using
        ((Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2)).mul_left B)
    have hab : Summable (fun j : ℕ => A * ρ ^ j + B / (j : ℝ) ^ 2) := hgeom.add hpoly
    apply (summable_nat_add_iff J).1
    refine Summable.of_nonneg_of_le (fun j => integral_nonneg (fun z => sq_nonneg (Y (j + J) z)))
      (fun j => ?_) ((summable_nat_add_iff J).2 hab)
    exact primeShiftAverage_dyadic_second_le hs hW ha (Nat.le_add_left J j)

/-- The dyadic prime sign moment limits for all positive scalings hold
on a common set of full measure. -/
theorem ae_primeShiftMoment_dyadic (S : Finset ℕ) (hS : S.Nonempty) :
    ∀ᵐ z ∂primeBitMeasure, ∀ a : ℕ, 0 < a → Tendsto
      (fun j : ℕ => scalarCesaro (fun n => primeShiftMoment S n z) (a * 2 ^ j))
      atTop (𝓝 0) := by
  apply ae_all_iff.mpr
  intro a
  by_cases ha : 0 < a
  · filter_upwards [ae_primeShiftMoment_dyadic_of_pos S hS a ha] with z hz
    exact fun _ => hz
  · exact ae_of_all _ (fun _ ha' => (ha ha').elim)

end

end Agafonov.Algthermo.Order
