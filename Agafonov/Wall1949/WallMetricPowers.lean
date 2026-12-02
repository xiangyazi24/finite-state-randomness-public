import Agafonov.Wall1949.WallFourierConverse
import Agafonov.Wall1949.WallMetricSquareBound
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Sqrt
import Mathlib.Algebra.Order.ToIntervalMod
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Metric uniform distribution of exponential powers

The direct metric proof of the fixed-base theorem quoted in D. D. Wall,
*Normal Numbers* (1949), Section 2, uses the exponential-sum
second-moment bound on unit intervals, the first Borel--Cantelli lemma,
and interpolation from square indices. The Fourier converse supplies
the final passage to Wall's distribution-function definition.
-/

open Filter Topology MeasureTheory Set
open scoped BigOperators Interval

namespace Agafonov.Wall1949

/-- The continuous squared modulus of the finite Weyl sum. -/
private noncomputable def wallMetricEnergy
    (ρ : ℝ) (h : ℤ) (N : ℕ) (x : ℝ) : ℝ :=
  ‖wallWeylSum (fun j : ℕ => x * ρ ^ j) h N‖ ^ 2

private theorem wallMetricEnergy_continuous
    (ρ : ℝ) (h : ℤ) (N : ℕ) :
    Continuous (wallMetricEnergy ρ h N) := by
  unfold wallMetricEnergy wallWeylSum
  fun_prop

/-- One constant valid for the second moment on every unit interval. -/
private noncomputable def wallMetricConstant (ρ : ℝ) (h : ℤ) : ℝ :=
  1 + 2 * ρ / (Real.pi * |(h : ℝ)| * (ρ - 1) ^ 3)

private theorem wallMetricConstant_nonneg
    (ρ : ℝ) (hρ : 1 < ρ) (h : ℤ) (hh : h ≠ 0) :
    0 ≤ wallMetricConstant ρ h := by
  have hp : 0 < Real.pi := Real.pi_pos
  have hr : 0 < ρ := by linarith
  have hdr : 0 < ρ - 1 := by linarith
  have hhR : (h : ℝ) ≠ 0 := by exact_mod_cast hh
  have hah : 0 < |(h : ℝ)| := abs_pos.mpr hhR
  unfold wallMetricConstant
  positivity

/-- The exceptional event for a reciprocal-integer threshold at a square index.
The initial index is omitted because its normalization is zero. -/
private noncomputable def wallMetricBad
    (ρ : ℝ) (h : ℤ) (p j : ℕ) : Set ℝ :=
  if j = 0 then ∅ else
    {x : ℝ |
      (((j : ℝ) ^ 2) / ((p : ℝ) + 1)) ^ 2 ≤
        wallMetricEnergy ρ h (j ^ 2) x}

/-- The Chebyshev estimate for a square index on a unit interval.
The real upper bound is summable in the square-root index. -/
private theorem wallMetric_bad_measure
    (ρ : ℝ) (hρ : 1 < ρ) (h : ℤ) (hh : h ≠ 0)
    (k : ℤ) (p j : ℕ) :
    (volume.restrict (Ioc (k : ℝ) ((k : ℝ) + 1)))
        (wallMetricBad ρ h p j) ≤
      ENNReal.ofReal
        (wallMetricConstant ρ h * ((p : ℝ) + 1) ^ 2 *
          (((j : ℝ) ^ 2)⁻¹)) := by
  by_cases hj : j = 0
  · subst j
    simp [wallMetricBad]
  · have hjpos : 0 < j := Nat.pos_of_ne_zero hj
    let μ : Measure ℝ := volume.restrict (Ioc (k : ℝ) ((k : ℝ) + 1))
    let A : ℝ := (j : ℝ) ^ 2
    let b : ℝ := (p : ℝ) + 1
    let c : ℝ :=
      2 * ρ / (Real.pi * |(h : ℝ)| * (ρ - 1) ^ 3)
    let C : ℝ := wallMetricConstant ρ h
    let E : Set ℝ :=
      {x | (A / b) ^ 2 ≤ wallMetricEnergy ρ h (j ^ 2) x}
    have hp : 0 < Real.pi := Real.pi_pos
    have hr : 0 < ρ := by linarith
    have hdr : 0 < ρ - 1 := by linarith
    have hhR : (h : ℝ) ≠ 0 := by exact_mod_cast hh
    have hah : 0 < |(h : ℝ)| := abs_pos.mpr hhR
    have hc : 0 ≤ c := by
      dsimp [c]
      positivity
    have hC : C = 1 + c := rfl
    have hb : 0 < b := by dsimp [b]; positivity
    have hApos : 0 < A := by dsimp [A]; positivity
    have hAone : 1 ≤ A := by
      have hjone : (1 : ℝ) ≤ j := by exact_mod_cast hjpos
      dsimp [A]
      nlinarith
    have heps : 0 < (A / b) ^ 2 := by positivity
    have hnonneg : 0 ≤ᵐ[μ] wallMetricEnergy ρ h (j ^ 2) :=
      Eventually.of_forall (fun x => sq_nonneg _)
    have hint : Integrable (wallMetricEnergy ρ h (j ^ 2)) μ :=
      (wallMetricEnergy_continuous ρ h (j ^ 2)).intervalIntegrable _ _ |>.1
    have hmark :
        (A / b) ^ 2 * μ.real E ≤
          ∫ x, wallMetricEnergy ρ h (j ^ 2) x ∂μ :=
      mul_meas_ge_le_integral_of_nonneg hnonneg hint _
    have hsecond :
        (∫ x, wallMetricEnergy ρ h (j ^ 2) x ∂μ) ≤ A + c := by
      have hbound :=
        wallMetric_sq_integral_le ρ hρ h hh (k : ℝ) (j ^ 2)
      have heq :
          (∫ x, wallMetricEnergy ρ h (j ^ 2) x ∂μ) =
            ∫ x in (k : ℝ)..((k : ℝ) + 1),
              wallMetricEnergy ρ h (j ^ 2) x := by
        change (∫ x in Ioc (k : ℝ) ((k : ℝ) + 1),
          wallMetricEnergy ρ h (j ^ 2) x) = _
        exact (intervalIntegral.integral_of_le
          (le_add_of_nonneg_right zero_le_one)).symm
      rw [heq]
      simpa only [wallMetricEnergy, A, c, Nat.cast_pow] using hbound
    have hboundC : A + c ≤ C * A := by
      rw [hC]
      nlinarith [mul_nonneg hc (sub_nonneg.mpr (sub_nonneg.mpr hAone))]
    have hreal : μ.real E ≤ C * b ^ 2 / A := by
      have hle : μ.real E ≤ (C * A) / (A / b) ^ 2 :=
        (le_div_iff₀ heps).2 (by nlinarith [hmark.trans (hsecond.trans hboundC)])
      calc
        μ.real E ≤ (C * A) / (A / b) ^ 2 := hle
        _ = C * b ^ 2 / A := by
          field_simp [ne_of_gt hApos, ne_of_gt hb]
    have hfin : μ E ≠ ⊤ := by
      apply ne_of_lt
      calc
        μ E ≤ μ univ := measure_mono (subset_univ _)
        _ < ⊤ := by simp [μ]
    have henn :
        μ E ≤ ENNReal.ofReal (C * b ^ 2 * A⁻¹) := by
      rw [← ofReal_measureReal hfin]
      apply ENNReal.ofReal_le_ofReal
      simpa only [div_eq_mul_inv] using hreal
    simpa only [wallMetricBad, if_neg hj, E, A, b, C, μ] using henn

/-- Summability of all square-index Chebyshev exceptional measures. -/
private theorem wallMetric_bad_summable
    (ρ : ℝ) (hρ : 1 < ρ) (h : ℤ) (hh : h ≠ 0)
    (k : ℤ) (p : ℕ) :
    (∑' j : ℕ,
      (volume.restrict (Ioc (k : ℝ) ((k : ℝ) + 1)))
        (wallMetricBad ρ h p j)) ≠ ⊤ := by
  let C : ℝ := wallMetricConstant ρ h * ((p : ℝ) + 1) ^ 2
  have hsum :
      Summable (fun j : ℕ => C * (((j : ℝ) ^ 2)⁻¹)) := by
    exact (Real.summable_nat_pow_inv.mpr
      (by norm_num : 1 < (2 : ℕ))).mul_left C
  have hmajor :
      (∑' j : ℕ,
        (volume.restrict (Ioc (k : ℝ) ((k : ℝ) + 1)))
          (wallMetricBad ρ h p j)) ≤
      ∑' j : ℕ, ENNReal.ofReal (C * (((j : ℝ) ^ 2)⁻¹)) := by
    apply ENNReal.tsum_le_tsum
    intro j
    simpa only [C, mul_assoc] using
      wallMetric_bad_measure ρ hρ h hh k p j
  exact (lt_of_le_of_lt hmajor hsum.tsum_ofReal_lt_top).ne

/-- Borel--Cantelli gives square-subsequence Weyl decay for almost
every coefficient inside a specified unit interval. -/
private theorem wallMetric_square_ae_local
    (ρ : ℝ) (hρ : 1 < ρ) (h : ℤ) (hh : h ≠ 0) (k : ℤ) :
    ∀ᵐ x ∂volume.restrict (Ioc (k : ℝ) ((k : ℝ) + 1)),
      Tendsto
        (fun j : ℕ =>
          wallWeylSum (fun n : ℕ => x * ρ ^ n) h (j ^ 2) /
            ((j ^ 2 : ℕ) : ℂ))
        atTop (𝓝 0) := by
  let μ : Measure ℝ := volume.restrict (Ioc (k : ℝ) ((k : ℝ) + 1))
  have hbc (p : ℕ) :
      ∀ᵐ x ∂μ, ∀ᶠ j : ℕ in atTop, x ∉ wallMetricBad ρ h p j :=
    ae_eventually_notMem (wallMetric_bad_summable ρ hρ h hh k p)
  filter_upwards [ae_all_iff.2 hbc] with x hx
  apply Metric.tendsto_atTop.2
  intro ε hε
  have hsmall :
      ∀ᶠ p : ℕ in atTop, 1 / ((p : ℝ) + 1) < ε :=
    (tendsto_one_div_add_atTop_nhds_zero_nat).eventually
      (Iio_mem_nhds hε)
  obtain ⟨p, hp⟩ := hsmall.exists
  obtain ⟨J, hJ⟩ := Filter.eventually_atTop.mp (hx p)
  refine ⟨max J 1, ?_⟩
  intro j hjlarge
  have hj : x ∉ wallMetricBad ρ h p j :=
    hJ j ((le_max_left J 1).trans hjlarge)
  have hjpos : 0 < j :=
    lt_of_lt_of_le (by decide : 0 < 1)
      ((le_max_right J 1).trans hjlarge)
  have hjne : j ≠ 0 := Nat.ne_of_gt hjpos
  have hbad :
      ¬ ((((j : ℝ) ^ 2) / ((p : ℝ) + 1)) ^ 2 ≤
        wallMetricEnergy ρ h (j ^ 2) x) := by
    simpa only [wallMetricBad, if_neg hjne, Set.mem_setOf_eq] using hj
  have hlt :
      ‖wallWeylSum (fun n : ℕ => x * ρ ^ n) h (j ^ 2)‖ ^ 2 <
        (((j : ℝ) ^ 2) / ((p : ℝ) + 1)) ^ 2 :=
    lt_of_not_ge hbad
  have hden : 0 < (j : ℝ) ^ 2 := by positivity
  have hpden : 0 < (p : ℝ) + 1 := by positivity
  have hstrict :
      ‖wallWeylSum (fun n : ℕ => x * ρ ^ n) h (j ^ 2)‖ <
        ((j : ℝ) ^ 2) / ((p : ℝ) + 1) := by
    have hn := norm_nonneg
      (wallWeylSum (fun n : ℕ => x * ρ ^ n) h (j ^ 2))
    have hbpos : 0 < ((j : ℝ) ^ 2) / ((p : ℝ) + 1) :=
      div_pos hden hpden
    nlinarith
  have hratio :
      ‖wallWeylSum (fun n : ℕ => x * ρ ^ n) h (j ^ 2) /
        ((j ^ 2 : ℕ) : ℂ)‖ <
        1 / ((p : ℝ) + 1) := by
    rw [norm_div, Complex.norm_natCast]
    push_cast
    apply (div_lt_iff₀ hden).2
    calc
      ‖wallWeylSum (fun n : ℕ => x * ρ ^ n) h (j ^ 2)‖ <
          ((j : ℝ) ^ 2) / ((p : ℝ) + 1) := hstrict
      _ = (1 / ((p : ℝ) + 1)) * ((j : ℝ) ^ 2) := by ring
  simpa only [dist_zero_right] using lt_trans hratio hp

/-- The integer translates of the unit intervals cover the full real line,
so the preceding almost-everywhere assertion is global. -/
private theorem wallMetric_square_ae
    (ρ : ℝ) (hρ : 1 < ρ) (h : ℤ) (hh : h ≠ 0) :
    ∀ᵐ x ∂volume,
      Tendsto
        (fun j : ℕ =>
          wallWeylSum (fun n : ℕ => x * ρ ^ n) h (j ^ 2) /
            ((j ^ 2 : ℕ) : ℂ))
        atTop (𝓝 0) := by
  have hloc (k : ℤ) :
      ∀ᵐ x ∂volume, x ∈ Ioc (k : ℝ) ((k : ℝ) + 1) →
        Tendsto
          (fun j : ℕ =>
            wallWeylSum (fun n : ℕ => x * ρ ^ n) h (j ^ 2) /
              ((j ^ 2 : ℕ) : ℂ)) atTop (𝓝 0) :=
    (ae_restrict_iff' measurableSet_Ioc).mp
      (wallMetric_square_ae_local ρ hρ h hh k)
  filter_upwards [ae_all_iff.2 hloc] with x hx
  have hcover :
      x ∈ ⋃ k : ℤ, Ioc (k : ℝ) ((k : ℝ) + 1) := by
    rw [iUnion_Ioc_intCast ℝ]
    exact mem_univ x
  obtain ⟨k, hk⟩ := mem_iUnion.mp hcover
  exact hx k hk

/-- Every summand of a Weyl sum has complex modulus one. -/
private theorem wallMetric_character_norm
    (ρ x : ℝ) (h : ℤ) (j : ℕ) :
    ‖Complex.exp
       (2 * Real.pi * Complex.I * (h : ℂ) *
         ((x * ρ ^ (j + 1) : ℝ) : ℂ))‖ = 1 := by
  have heq :
      2 * Real.pi * Complex.I * (h : ℂ) *
          ((x * ρ ^ (j + 1) : ℝ) : ℂ) =
        ((2 * Real.pi * (h : ℝ) * x * ρ ^ (j + 1) : ℝ) : ℂ) *
          Complex.I := by
    push_cast
    ring
  rw [heq]
  exact Complex.norm_exp_ofReal_mul_I _

/-- Appending letters adds at most one in complex norm per new letter. -/
private theorem wallMetric_sum_difference
    (ρ x : ℝ) (h : ℤ) (n m : ℕ) (hnm : n ≤ m) :
    ‖wallWeylSum (fun j : ℕ => x * ρ ^ j) h m -
      wallWeylSum (fun j : ℕ => x * ρ ^ j) h n‖ ≤
      (m - n : ℕ) := by
  have hsplit :
      wallWeylSum (fun j : ℕ => x * ρ ^ j) h m =
        wallWeylSum (fun j : ℕ => x * ρ ^ j) h n +
          ∑ j ∈ Finset.Ico n m,
            Complex.exp (2 * Real.pi * Complex.I * (h : ℂ) *
              ((x * ρ ^ (j + 1) : ℝ) : ℂ)) := by
    unfold wallWeylSum
    exact (Finset.sum_range_add_sum_Ico _ hnm).symm
  rw [hsplit, add_sub_cancel_left]
  calc
    ‖∑ j ∈ Finset.Ico n m,
      Complex.exp (2 * Real.pi * Complex.I * (h : ℂ) *
        ((x * ρ ^ (j + 1) : ℝ) : ℂ))‖ ≤
        ∑ j ∈ Finset.Ico n m,
          ‖Complex.exp (2 * Real.pi * Complex.I * (h : ℂ) *
            ((x * ρ ^ (j + 1) : ℝ) : ℂ))‖ := norm_sum_le _ _
    _ = ∑ _j ∈ Finset.Ico n m, (1 : ℝ) := by
      apply Finset.sum_congr rfl
      intro j _
      exact wallMetric_character_norm ρ x h j
    _ = (m - n : ℕ) := by simp

/-- The square-root index goes to infinity with the length. -/
private theorem wallMetric_sqrt_atTop :
    Tendsto Nat.sqrt atTop atTop := by
  apply tendsto_atTop.2
  intro b
  filter_upwards [eventually_ge_atTop (b ^ 2)] with N hN
  exact Nat.le_sqrt.mpr (by simpa only [pow_two] using hN)

/-- A quantitative interpolation bound between consecutive squares. -/
private theorem wallMetric_interpolation_bound
    (ρ x : ℝ) (h : ℤ) (N : ℕ) (hN : 0 < N) :
    ‖wallWeylSum (fun n : ℕ => x * ρ ^ n) h N / (N : ℂ)‖ ≤
      ‖wallWeylSum (fun n : ℕ => x * ρ ^ n) h ((Nat.sqrt N) ^ 2) /
        (((Nat.sqrt N) ^ 2 : ℕ) : ℂ)‖ +
          2 / ((Nat.sqrt N : ℕ) : ℝ) := by
  let j := Nat.sqrt N
  have hjpos : 0 < j := by
    have h1 : 1 ≤ Nat.sqrt N := Nat.le_sqrt.mpr (by omega)
    exact h1
  have hlow : j ^ 2 ≤ N := Nat.sqrt_le' N
  have hhigh : N < (j + 1) ^ 2 := Nat.lt_succ_sqrt' N
  have hgap : N - j ^ 2 ≤ 2 * j := by
    have hpow : (j + 1) ^ 2 = j ^ 2 + 2 * j + 1 := by ring
    rw [hpow] at hhigh
    omega
  have hdiff := wallMetric_sum_difference ρ x h (j ^ 2) N hlow
  have hnorm :
      ‖wallWeylSum (fun n : ℕ => x * ρ ^ n) h N‖ ≤
        ‖wallWeylSum (fun n : ℕ => x * ρ ^ n) h (j ^ 2)‖ +
          (N - j ^ 2 : ℕ) := by
    calc
      ‖wallWeylSum (fun n : ℕ => x * ρ ^ n) h N‖ =
          ‖(wallWeylSum (fun n : ℕ => x * ρ ^ n) h N -
              wallWeylSum (fun n : ℕ => x * ρ ^ n) h (j ^ 2)) +
              wallWeylSum (fun n : ℕ => x * ρ ^ n) h (j ^ 2)‖ := by
                congr 1
                ring
      _ ≤ ‖wallWeylSum (fun n : ℕ => x * ρ ^ n) h N -
             wallWeylSum (fun n : ℕ => x * ρ ^ n) h (j ^ 2)‖ +
             ‖wallWeylSum (fun n : ℕ => x * ρ ^ n) h (j ^ 2)‖ :=
        norm_add_le _ _
      _ ≤ _ := by linarith
  have hNreal : (0 : ℝ) < N := by exact_mod_cast hN
  have hjreal : (0 : ℝ) < j := by exact_mod_cast hjpos
  have hjsq : (0 : ℝ) < (j ^ 2 : ℕ) := by positivity
  have hden : ((j ^ 2 : ℕ) : ℝ) ≤ (N : ℝ) := by
    exact_mod_cast hlow
  have hgapR : ((N - j ^ 2 : ℕ) : ℝ) ≤ 2 * (j : ℝ) := by
    exact_mod_cast hgap
  change ‖wallWeylSum (fun n : ℕ => x * ρ ^ n) h N / (N : ℂ)‖ ≤
    ‖wallWeylSum (fun n : ℕ => x * ρ ^ n) h (j ^ 2) /
      ((j ^ 2 : ℕ) : ℂ)‖ + 2 / (j : ℝ)
  rw [norm_div, norm_div, Complex.norm_natCast, Complex.norm_natCast]
  calc
    ‖wallWeylSum (fun n : ℕ => x * ρ ^ n) h N‖ / (N : ℝ) ≤
        (‖wallWeylSum (fun n : ℕ => x * ρ ^ n) h (j ^ 2)‖ +
          (N - j ^ 2 : ℕ)) / (N : ℝ) :=
      div_le_div_of_nonneg_right hnorm hNreal.le
    _ = ‖wallWeylSum (fun n : ℕ => x * ρ ^ n) h (j ^ 2)‖ / (N : ℝ) +
        ((N - j ^ 2 : ℕ) : ℝ) / (N : ℝ) := by ring
    _ ≤ ‖wallWeylSum (fun n : ℕ => x * ρ ^ n) h (j ^ 2)‖ /
          ((j ^ 2 : ℕ) : ℝ) +
        (2 * (j : ℝ)) / ((j ^ 2 : ℕ) : ℝ) := by
      apply add_le_add
      · exact div_le_div_of_nonneg_left (norm_nonneg _) hjsq hden
      · calc
          ((N - j ^ 2 : ℕ) : ℝ) / (N : ℝ) ≤
              ((N - j ^ 2 : ℕ) : ℝ) / ((j ^ 2 : ℕ) : ℝ) :=
            div_le_div_of_nonneg_left (Nat.cast_nonneg _) hjsq hden
          _ ≤ (2 * (j : ℝ)) / ((j ^ 2 : ℕ) : ℝ) :=
            div_le_div_of_nonneg_right hgapR hjsq.le
    _ = ‖wallWeylSum (fun n : ℕ => x * ρ ^ n) h (j ^ 2)‖ /
          ((j ^ 2 : ℕ) : ℝ) + 2 / (j : ℝ) := by
      push_cast
      field_simp

/-- Square-subsequence convergence extends to all prefix lengths. -/
private theorem wallMetric_interpolate
    (ρ x : ℝ) (h : ℤ)
    (hsq : Tendsto
      (fun j : ℕ =>
        wallWeylSum (fun n : ℕ => x * ρ ^ n) h (j ^ 2) /
          ((j ^ 2 : ℕ) : ℂ)) atTop (𝓝 0)) :
    Tendsto
      (fun N : ℕ =>
        wallWeylSum (fun n : ℕ => x * ρ ^ n) h N / (N : ℂ))
      atTop (𝓝 0) := by
  have hsqNorm : Tendsto
      (fun j : ℕ =>
        ‖wallWeylSum (fun n : ℕ => x * ρ ^ n) h (j ^ 2) /
          ((j ^ 2 : ℕ) : ℂ)‖) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mp hsq
  have hfirst : Tendsto
      (fun N : ℕ =>
        ‖wallWeylSum (fun n : ℕ => x * ρ ^ n) h ((Nat.sqrt N) ^ 2) /
          (((Nat.sqrt N) ^ 2 : ℕ) : ℂ)‖) atTop (𝓝 0) :=
    hsqNorm.comp wallMetric_sqrt_atTop
  have htail : Tendsto
      (fun N : ℕ => 2 / ((Nat.sqrt N : ℕ) : ℝ))
      atTop (𝓝 0) :=
    (tendsto_const_div_atTop_nhds_zero_nat (2 : ℝ)).comp
      wallMetric_sqrt_atTop
  have hupper : Tendsto
      (fun N : ℕ =>
        ‖wallWeylSum (fun n : ℕ => x * ρ ^ n) h ((Nat.sqrt N) ^ 2) /
          (((Nat.sqrt N) ^ 2 : ℕ) : ℂ)‖ +
          2 / ((Nat.sqrt N : ℕ) : ℝ))
      atTop (𝓝 0) := by
    simpa only [add_zero] using hfirst.add htail
  have hnorm : Tendsto
      (fun N : ℕ =>
        ‖wallWeylSum (fun n : ℕ => x * ρ ^ n) h N / (N : ℂ)‖)
      atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
      tendsto_const_nhds hupper
    · exact Eventually.of_forall (fun N => norm_nonneg _)
    · filter_upwards [eventually_gt_atTop (0 : ℕ)] with N hN
      exact wallMetric_interpolation_bound ρ x h N hN
  exact tendsto_zero_iff_norm_tendsto_zero.mpr hnorm

/-- Almost every coefficient has vanishing Weyl averages for all
nonzero integer frequencies. Wall (1949), Section 2, metric input. -/
theorem wallMetric_weyl_ae (ρ : ℝ) (hρ : 1 < ρ) :
    ∀ᵐ x ∂MeasureTheory.volume, ∀ h : ℤ, h ≠ 0 →
      Filter.Tendsto
        (fun N : ℕ =>
          wallWeylSum (fun j : ℕ => x * ρ ^ j) h N / (N : ℂ))
        Filter.atTop (nhds 0) := by
  have hh (h : ℤ) :
      ∀ᵐ x ∂volume, h ≠ 0 →
        Tendsto
          (fun N : ℕ =>
            wallWeylSum (fun j : ℕ => x * ρ ^ j) h N / (N : ℂ))
          atTop (𝓝 0) := by
    by_cases hzero : h = 0
    · filter_upwards with x
      intro hn
      exact (hn hzero).elim
    · filter_upwards [wallMetric_square_ae ρ hρ h hzero] with x hx
      intro _
      exact wallMetric_interpolate ρ x h hx
  exact ae_all_iff.2 hh

/-- The metric statement for one exponential base is the Weyl
converse applied on the preceding full-measure event. -/
theorem wallMetric_ae_UD (ρ : ℝ) (hρ : 1 < ρ) :
    ∀ᵐ x ∂MeasureTheory.volume,
      WallUD (fun j : ℕ => x * ρ ^ j) := by
  filter_upwards [wallMetric_weyl_ae ρ hρ] with x hx
  exact wallUD_of_weyl (fun j : ℕ => x * ρ ^ j) hx

/-- A countable intersection of the fixed-base metric statements.
Wall (1949), Section 2, Theorem 3's countable-family formulation. -/
theorem wallMetric_countable_ae_UD
    (R : Set ℝ) (hR : R.Countable)
    (hR1 : ∀ ρ ∈ R, 1 < ρ) :
    ∀ᵐ x ∂MeasureTheory.volume,
      ∀ ρ ∈ R, WallUD (fun j : ℕ => x * ρ ^ j) := by
  letI : Countable R := hR.to_subtype
  have hρ (ρ : R) :
      ∀ᵐ x ∂volume, WallUD (fun j : ℕ => x * (ρ : ℝ) ^ j) :=
    wallMetric_ae_UD (ρ : ℝ) (hR1 ρ ρ.property)
  filter_upwards [ae_all_iff.2 hρ] with x hx
  intro ρ hmem
  exact hx ⟨ρ, hmem⟩

end Agafonov.Wall1949

#print axioms Agafonov.Wall1949.wallMetric_weyl_ae
#print axioms Agafonov.Wall1949.wallMetric_ae_UD
#print axioms Agafonov.Wall1949.wallMetric_countable_ae_UD
