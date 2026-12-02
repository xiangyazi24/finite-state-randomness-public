import Agafonov.AlmostSureConcentration
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Sqrt
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Wall (1949) and the Riesz-product counterexample

The square-subsequence estimate used in the metric argument for the
Riesz-product counterexample. The second-moment hypothesis is uncentered:
Markov's inequality controls square-index sums directly, and bounded
interpolation fills the gaps between consecutive squares.
-/

open Filter Topology MeasureTheory
open scoped BigOperators ENNReal

namespace Agafonov.Wall1949

private def wallOVSum (X : ℕ → ℂ) (N : ℕ) : ℂ :=
  ∑ j ∈ Finset.range N, X (j + 1)

private theorem wallOV_sum_difference_bound
    (X : ℕ → ℂ) (M : ℝ) (hM : ∀ j, ‖X j‖ ≤ M)
    (n m : ℕ) (hnm : n ≤ m) :
    ‖wallOVSum X m - wallOVSum X n‖ ≤
      ((m - n : ℕ) : ℝ) * |M| := by
  have hsplit :
      wallOVSum X m =
        wallOVSum X n + ∑ j ∈ Finset.Ico n m, X (j + 1) := by
    unfold wallOVSum
    exact (Finset.sum_range_add_sum_Ico _ hnm).symm
  rw [hsplit, add_sub_cancel_left]
  calc
    ‖∑ j ∈ Finset.Ico n m, X (j + 1)‖ ≤
        ∑ j ∈ Finset.Ico n m, ‖X (j + 1)‖ := norm_sum_le _ _
    _ ≤ ∑ _j ∈ Finset.Ico n m, |M| := by
      apply Finset.sum_le_sum
      intro j _hj
      exact (hM (j + 1)).trans (le_abs_self M)
    _ = ((m - n : ℕ) : ℝ) * |M| := by simp

private theorem wallOV_sqrt_tendsto_atTop :
    Tendsto Nat.sqrt atTop atTop := by
  apply tendsto_atTop.2
  intro b
  filter_upwards [eventually_ge_atTop (b ^ 2)] with N hN
  exact Nat.le_sqrt.mpr (by simpa only [pow_two] using hN)

private theorem wallOV_interpolation_bound
    (X : ℕ → ℂ) (M : ℝ) (hM : ∀ j, ‖X j‖ ≤ M)
    (N : ℕ) (hN : 0 < N) :
    ‖wallOVSum X N / (N : ℂ)‖ ≤
      ‖wallOVSum X ((Nat.sqrt N) ^ 2) /
        (((Nat.sqrt N) ^ 2 : ℕ) : ℂ)‖ +
        2 * |M| / (Nat.sqrt N : ℝ) := by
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
  have hdiff :=
    wallOV_sum_difference_bound X M hM (j ^ 2) N hlow
  have hnorm :
      ‖wallOVSum X N‖ ≤
        ‖wallOVSum X (j ^ 2)‖ + ((N - j ^ 2 : ℕ) : ℝ) * |M| := by
    calc
      ‖wallOVSum X N‖ =
          ‖(wallOVSum X N - wallOVSum X (j ^ 2)) +
              wallOVSum X (j ^ 2)‖ := by congr 1; ring
      _ ≤ ‖wallOVSum X N - wallOVSum X (j ^ 2)‖ +
          ‖wallOVSum X (j ^ 2)‖ := norm_add_le _ _
      _ ≤ _ := by
        calc
          ‖wallOVSum X N - wallOVSum X (j ^ 2)‖ +
              ‖wallOVSum X (j ^ 2)‖ ≤
              ((N - j ^ 2 : ℕ) : ℝ) * |M| +
                ‖wallOVSum X (j ^ 2)‖ :=
            add_le_add hdiff le_rfl
          _ = ‖wallOVSum X (j ^ 2)‖ +
              ((N - j ^ 2 : ℕ) : ℝ) * |M| := add_comm _ _
  have hNreal : (0 : ℝ) < N := by exact_mod_cast hN
  have hjreal : (0 : ℝ) < j := by exact_mod_cast hjpos
  have hjsq : (0 : ℝ) < ((j ^ 2 : ℕ) : ℝ) := by positivity
  have hden : ((j ^ 2 : ℕ) : ℝ) ≤ (N : ℝ) := by
    exact_mod_cast hlow
  have hgapR : ((N - j ^ 2 : ℕ) : ℝ) ≤ 2 * (j : ℝ) := by
    exact_mod_cast hgap
  rw [norm_div, norm_div, Complex.norm_natCast, Complex.norm_natCast]
  calc
    ‖wallOVSum X N‖ / (N : ℝ) ≤
        (‖wallOVSum X (j ^ 2)‖ +
          ((N - j ^ 2 : ℕ) : ℝ) * |M|) / (N : ℝ) :=
      div_le_div_of_nonneg_right hnorm hNreal.le
    _ = ‖wallOVSum X (j ^ 2)‖ / (N : ℝ) +
        ((N - j ^ 2 : ℕ) : ℝ) * |M| / (N : ℝ) := by ring
    _ ≤ ‖wallOVSum X (j ^ 2)‖ / ((j ^ 2 : ℕ) : ℝ) +
        (2 * (j : ℝ) * |M|) / ((j ^ 2 : ℕ) : ℝ) := by
      apply add_le_add
      · exact div_le_div_of_nonneg_left (norm_nonneg _) hjsq hden
      · calc
          ((N - j ^ 2 : ℕ) : ℝ) * |M| / (N : ℝ) ≤
              (2 * (j : ℝ) * |M|) / (N : ℝ) :=
            div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_right hgapR (abs_nonneg M)) hNreal.le
          _ ≤ (2 * (j : ℝ) * |M|) / ((j ^ 2 : ℕ) : ℝ) :=
            div_le_div_of_nonneg_left
              (mul_nonneg (by positivity) (abs_nonneg M)) hjsq hden
    _ = ‖wallOVSum X (j ^ 2)‖ / ((j ^ 2 : ℕ) : ℝ) +
        2 * |M| / (j : ℝ) := by
      push_cast
      field_simp [ne_of_gt hjreal]

private theorem wallOV_interpolate
    (X : ℕ → ℂ) (M : ℝ) (hM : ∀ j, ‖X j‖ ≤ M)
    (hSq : Tendsto
      (fun k : ℕ => wallOVSum X (k ^ 2) / ((k ^ 2 : ℕ) : ℂ))
      atTop (nhds 0)) :
    Tendsto (fun N : ℕ => wallOVSum X N / (N : ℂ)) atTop (nhds 0) := by
  have hSqNorm : Tendsto
      (fun k : ℕ => ‖wallOVSum X (k ^ 2) / ((k ^ 2 : ℕ) : ℂ)‖)
      atTop (nhds 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mp hSq
  have hfirst : Tendsto
      (fun N : ℕ =>
        ‖wallOVSum X ((Nat.sqrt N) ^ 2) /
          (((Nat.sqrt N) ^ 2 : ℕ) : ℂ)‖)
      atTop (nhds 0) :=
    hSqNorm.comp wallOV_sqrt_tendsto_atTop
  have htail : Tendsto
      (fun N : ℕ => 2 * |M| / (Nat.sqrt N : ℝ))
      atTop (nhds 0) :=
    (tendsto_const_div_atTop_nhds_zero_nat (2 * |M|)).comp
      wallOV_sqrt_tendsto_atTop
  have hupper : Tendsto
      (fun N : ℕ =>
        ‖wallOVSum X ((Nat.sqrt N) ^ 2) /
          (((Nat.sqrt N) ^ 2 : ℕ) : ℂ)‖ +
          2 * |M| / (Nat.sqrt N : ℝ))
      atTop (nhds 0) := by
    simpa only [add_zero] using hfirst.add htail
  have hnorm : Tendsto
      (fun N : ℕ => ‖wallOVSum X N / (N : ℂ)‖)
      atTop (nhds 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
      tendsto_const_nhds hupper
    · exact Eventually.of_forall (fun N => norm_nonneg _)
    · filter_upwards [eventually_gt_atTop (0 : ℕ)] with N hN
      exact wallOV_interpolation_bound X M hM N hN
  exact tendsto_zero_iff_norm_tendsto_zero.mpr hnorm

/-- Wall (1949), Section 2, item D: bounded interpolation from square
prefix lengths to all prefix lengths. -/
theorem tendsto_average_of_square (X : ℕ → ℂ) (M : ℝ)
    (hM : ∀ j, ‖X j‖ ≤ M)
    (hSq : Tendsto
      (fun k : ℕ =>
        (∑ j ∈ Finset.range (k ^ 2), X (j + 1)) / (k ^ 2 : ℂ))
      atTop (nhds 0)) :
    Tendsto
      (fun N : ℕ =>
        (∑ j ∈ Finset.range N, X (j + 1)) / (N : ℂ))
      atTop (nhds 0) := by
  have hSq' : Tendsto
      (fun k : ℕ =>
        wallOVSum X (k ^ 2) / ((k ^ 2 : ℕ) : ℂ))
      atTop (nhds 0) := by
    simpa only [wallOVSum, Nat.cast_pow] using hSq
  exact wallOV_interpolate X M hM hSq'

private def wallOVRandomSum {Ω : Type*}
    (X : ℕ → Ω → ℂ) (N : ℕ) (y : Ω) : ℂ :=
  ∑ j ∈ Finset.range N, X (j + 1) y

private theorem wallOVRandomEnergy_measurable
    {Ω : Type*} [MeasurableSpace Ω]
    (X : ℕ → Ω → ℂ) (hX : ∀ j, Measurable (X j)) (N : ℕ) :
    Measurable (fun y : Ω => ‖wallOVRandomSum X N y‖ ^ 2) := by
  unfold wallOVRandomSum
  fun_prop

private theorem wallOVRandomEnergy_integrable
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (X : ℕ → Ω → ℂ)
    (hX : ∀ j, Measurable (X j)) (M : ℝ)
    (hM : ∀ᵐ y ∂μ, ∀ j, ‖X j y‖ ≤ M) (N : ℕ) :
    Integrable (fun y => ‖wallOVRandomSum X N y‖ ^ 2) μ := by
  refine Integrable.mono'
    (μ := μ)
    (integrable_const (((N : ℝ) * |M|) ^ 2))
    (wallOVRandomEnergy_measurable X hX N).aestronglyMeasurable
    ?_
  filter_upwards [hM] with y hy
  have hsum :
      ‖wallOVRandomSum X N y‖ ≤ (N : ℝ) * |M| := by
    calc
      ‖wallOVRandomSum X N y‖ ≤
          ∑ j ∈ Finset.range N, ‖X (j + 1) y‖ := by
        unfold wallOVRandomSum
        exact norm_sum_le _ _
      _ ≤ ∑ _j ∈ Finset.range N, |M| := by
        apply Finset.sum_le_sum
        intro j _hj
        exact (hy (j + 1)).trans (le_abs_self M)
      _ = (N : ℝ) * |M| := by simp
  calc
    ‖‖wallOVRandomSum X N y‖ ^ 2‖ =
        ‖wallOVRandomSum X N y‖ ^ 2 :=
      Real.norm_of_nonneg (sq_nonneg _)
    _ ≤ ((N : ℝ) * |M|) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hsum 2

private theorem wallOV_square_average_bad_measure
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (X : ℕ → Ω → ℂ)
    (hX : ∀ j, Measurable (X j)) (M C : ℝ)
    (hM : ∀ᵐ y ∂μ, ∀ j, ‖X j y‖ ≤ M) (hC0 : 0 ≤ C)
    (hC : ∀ N : ℕ,
      ∫ y, ‖∑ j ∈ Finset.range N, X (j + 1) y‖ ^ 2 ∂μ ≤ C * N)
    (k : ℕ) (ε : ℝ) (hε : 0 < ε) :
    μ {y | ε ≤
      ‖wallOVRandomSum X (k ^ 2) y / ((k ^ 2 : ℕ) : ℂ)‖} ≤
      ENNReal.ofReal (4 * C / ((k : ℝ) + 1) ^ 2 / ε ^ 2) := by
  by_cases hk : k = 0
  · subst k
    have hnot : ¬ ε ≤ (0 : ℝ) := not_le_of_gt hε
    simp [wallOVRandomSum, hnot]
  · have hkpos : 0 < k := Nat.pos_of_ne_zero hk
    let n : ℕ := k ^ 2
    have hn : 0 < n := by
      dsimp [n]
      positivity
    have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hkpos
    have hncast : (n : ℝ) = (k : ℝ) ^ 2 := by simp [n]
    let E : Set Ω :=
      {y | ε ≤ ‖wallOVRandomSum X n y / (n : ℂ)‖}
    let E' : Set Ω :=
      {y | (ε * (n : ℝ)) ^ 2 ≤ ‖wallOVRandomSum X n y‖ ^ 2}
    have hsubset : E ⊆ E' := by
      intro y hy
      have hnorm :
          ε ≤ ‖wallOVRandomSum X n y‖ / (n : ℝ) := by
        simpa [E, norm_div, Complex.norm_natCast] using hy
      have hmul :
          ε * (n : ℝ) ≤ ‖wallOVRandomSum X n y‖ :=
        (le_div_iff₀ hnR).mp hnorm
      have hthreshold_nonneg : 0 ≤ ε * (n : ℝ) :=
        mul_nonneg hε.le hnR.le
      exact pow_le_pow_left₀ hthreshold_nonneg hmul 2
    have hmark :
        (ε * (n : ℝ)) ^ 2 * μ.real E' ≤
          ∫ y, ‖wallOVRandomSum X n y‖ ^ 2 ∂μ := by
      simpa [E'] using
        (mul_meas_ge_le_integral_of_nonneg
          (Eventually.of_forall
            (fun y => sq_nonneg (‖wallOVRandomSum X n y‖)))
          (wallOVRandomEnergy_integrable μ X hX M hM n)
          ((ε * (n : ℝ)) ^ 2))
    have hsecond :
        (∫ y, ‖wallOVRandomSum X n y‖ ^ 2 ∂μ) ≤ C * (n : ℝ) := by
      simpa [wallOVRandomSum] using hC n
    have hmul :
        (ε * (n : ℝ)) ^ 2 * μ.real E ≤ C * (n : ℝ) := by
      calc
        (ε * (n : ℝ)) ^ 2 * μ.real E ≤
            (ε * (n : ℝ)) ^ 2 * μ.real E' :=
          mul_le_mul_of_nonneg_left (measureReal_mono hsubset) (sq_nonneg _)
        _ ≤ ∫ y, ‖wallOVRandomSum X n y‖ ^ 2 ∂μ := hmark
        _ ≤ C * (n : ℝ) := hsecond
    have hthreshold : 0 < (ε * (n : ℝ)) ^ 2 := by positivity
    have hquot :
        μ.real E ≤ (C * (n : ℝ)) / ((ε * (n : ℝ)) ^ 2) := by
      apply (le_div_iff₀ hthreshold).2
      calc
        μ.real E * ((ε * (n : ℝ)) ^ 2) =
            (ε * (n : ℝ)) ^ 2 * μ.real E := mul_comm _ _
        _ ≤ C * (n : ℝ) := hmul
    have hreal0 :
        μ.real E ≤ C / (ε ^ 2 * (k : ℝ) ^ 2) := by
      calc
        μ.real E ≤ (C * (n : ℝ)) / ((ε * (n : ℝ)) ^ 2) := hquot
        _ = C / (ε ^ 2 * (k : ℝ) ^ 2) := by
          rw [hncast]
          field_simp [ne_of_gt hε, ne_of_gt hkR]
    have hkRone : (1 : ℝ) ≤ (k : ℝ) := by
      exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hk)
    have hineq : ((k : ℝ) + 1) ^ 2 / 4 ≤ (k : ℝ) ^ 2 := by
      nlinarith [hkRone]
    have hdenSmall :
        ε ^ 2 * (((k : ℝ) + 1) ^ 2 / 4) ≤
          ε ^ 2 * (k : ℝ) ^ 2 :=
      mul_le_mul_of_nonneg_left hineq (sq_nonneg ε)
    have hdenSmallPos :
        0 < ε ^ 2 * (((k : ℝ) + 1) ^ 2 / 4) := by positivity
    have hreal :
        μ.real E ≤ 4 * C / ((k : ℝ) + 1) ^ 2 / ε ^ 2 := by
      calc
        μ.real E ≤ C / (ε ^ 2 * (k : ℝ) ^ 2) := hreal0
        _ ≤ C / (ε ^ 2 * (((k : ℝ) + 1) ^ 2 / 4)) :=
          div_le_div_of_nonneg_left hC0 hdenSmallPos hdenSmall
        _ = 4 * C / ((k : ℝ) + 1) ^ 2 / ε ^ 2 := by
          field_simp [ne_of_gt hε,
            ne_of_gt (by positivity : (0 : ℝ) < (k : ℝ) + 1)]
    have hfin : μ E ≠ ∞ := by
      apply ne_of_lt
      calc
        μ E ≤ μ Set.univ := measure_mono (Set.subset_univ _)
        _ < ∞ := by simp
    have henn :
        μ E ≤ ENNReal.ofReal (4 * C / ((k : ℝ) + 1) ^ 2 / ε ^ 2) := by
      rw [← ofReal_measureReal hfin]
      exact ENNReal.ofReal_le_ofReal hreal
    simpa [E, n] using henn

/-- Wall (1949), Section 2, item D: an uncentered linear second-moment
bound gives almost-sure vanishing of the normalized complex averages. -/
theorem ae_tendsto_average_of_uncentered_second_moment
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (X : ℕ → Ω → ℂ)
    (hX : ∀ j, Measurable (X j)) (M : ℝ)
    (hM : ∀ᵐ y ∂μ, ∀ j, ‖X j y‖ ≤ M)
    (hC : ∃ C : ℝ, 0 ≤ C ∧
      ∀ N : ℕ,
        ∫ y, ‖∑ j ∈ Finset.range N, X (j + 1) y‖ ^ 2 ∂μ ≤ C * N) :
    ∀ᵐ y ∂μ,
      Tendsto
        (fun N : ℕ =>
          (∑ j ∈ Finset.range N, X (j + 1) y) / (N : ℂ))
        atTop (nhds 0) := by
  rcases hC with ⟨C, hC0, hC⟩
  let f : ℕ → Ω → ℝ := fun k y =>
    ‖wallOVRandomSum X (k ^ 2) y / ((k ^ 2 : ℕ) : ℂ)‖
  have hbound (k : ℕ) (ε : ℝ) (hε : 0 < ε) :
      μ {y | ε ≤ |f k y - 0|} ≤
        ENNReal.ofReal (4 * C / ((k : ℝ) + 1) ^ 2 / ε ^ 2) := by
    simpa only [f, sub_zero, abs_of_nonneg (norm_nonneg _)] using
      wallOV_square_average_bad_measure μ X hX M C hM hC0 hC k ε hε
  have hSqNorm :
      ∀ᵐ y ∂μ, Tendsto (fun k => f k y) atTop (nhds 0) :=
    Agafonov.ae_tendsto_of_quadratic_tail μ f 0 (4 * C) hbound
  filter_upwards [hM, hSqNorm] with y hyM hySq
  have hSq : Tendsto
      (fun k : ℕ =>
        (∑ j ∈ Finset.range (k ^ 2), X (j + 1) y) / (k ^ 2 : ℂ))
      atTop (nhds 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have hSqNorm' : Tendsto
        (fun k : ℕ =>
          ‖wallOVRandomSum X (k ^ 2) y /
            ((k ^ 2 : ℕ) : ℂ)‖)
        atTop (nhds 0) := by
      change Tendsto (fun k => f k y) atTop (nhds 0)
      exact hySq
    convert hSqNorm' using 1
    ext k
    simp [wallOVRandomSum, Nat.cast_pow]
  exact tendsto_average_of_square (fun j => X j y) M (fun j => hyM j) hSq

end Agafonov.Wall1949

#print axioms Agafonov.Wall1949.tendsto_average_of_square
#print axioms Agafonov.Wall1949.ae_tendsto_average_of_uncentered_second_moment
