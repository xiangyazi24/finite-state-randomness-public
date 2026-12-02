import Agafonov.Wall1949.WallFourierCriterion
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Second-moment ingredients for Wall's metric theorem

Two estimates behind the metric theorem quoted in Wall's *Normal Numbers*
(1949), Section 2: the integral of `exp (2 π i u x)` over a unit interval has
norm at most `1 / (π |u|)` for real `u ≠ 0`, and for `ρ > 1` the reciprocal
gaps `1 / (ρ ^ (n + 1) - ρ ^ (m + 1))`, `m < n`, sum to at most
`ρ / (ρ - 1) ^ 3`.
-/

open scoped BigOperators Interval

namespace Agafonov.Wall1949

/-- Wall (1949), Section 2: a unit-interval Fourier integral with a
nonzero real frequency is bounded by its reciprocal frequency. -/
theorem wall_exp_interval_integral_norm_le (u a : ℝ) (hu : u ≠ 0) :
    ‖∫ x in a..a + 1,
      Complex.exp (2 * Real.pi * Complex.I * (u : ℂ) * (x : ℂ))‖ ≤
      1 / (Real.pi * |u|) := by
  let c : ℂ := 2 * (Real.pi : ℂ) * Complex.I * (u : ℂ)
  have huc : (u : ℂ) ≠ 0 := by
    exact_mod_cast hu
  have hpic : (Real.pi : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hc : c ≠ 0 := by
    dsimp [c]
    exact mul_ne_zero
      (mul_ne_zero (mul_ne_zero (by norm_num) hpic) Complex.I_ne_zero) huc
  have harg (x : ℝ) :
      c * (x : ℂ) = ((2 * Real.pi * u * x : ℝ) : ℂ) * Complex.I := by
    dsimp [c]
    push_cast
    ring
  have hunit (x : ℝ) : ‖Complex.exp (c * (x : ℂ))‖ = 1 := by
    rw [harg x, Complex.norm_exp_ofReal_mul_I]
  have hnum :
      ‖Complex.exp (c * ((a + 1 : ℝ) : ℂ)) -
          Complex.exp (c * (a : ℂ))‖ ≤ 2 := by
    calc
      _ ≤ ‖Complex.exp (c * ((a + 1 : ℝ) : ℂ))‖ +
          ‖Complex.exp (c * (a : ℂ))‖ := norm_sub_le _ _
      _ = 2 := by
        rw [hunit (a + 1), hunit a]
        norm_num
  have hcnorm : ‖c‖ = 2 * Real.pi * |u| := by
    dsimp [c]
    simp [Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
  have hcnormpos : (0 : ℝ) < ‖c‖ := norm_pos_iff.mpr hc
  have hdenpos : (0 : ℝ) < Real.pi * |u| :=
    mul_pos Real.pi_pos (abs_pos.mpr hu)
  calc
    ‖∫ x in a..a + 1,
      Complex.exp (2 * Real.pi * Complex.I * (u : ℂ) * (x : ℂ))‖ =
        ‖(Complex.exp (c * ((a + 1 : ℝ) : ℂ)) -
            Complex.exp (c * (a : ℂ))) / c‖ := by
          change ‖∫ x in a..a + 1, Complex.exp (c * (x : ℂ))‖ = _
          rw [integral_exp_mul_complex hc]
    _ = ‖Complex.exp (c * ((a + 1 : ℝ) : ℂ)) -
          Complex.exp (c * (a : ℂ))‖ / ‖c‖ := by
          rw [norm_div]
    _ ≤ 2 / ‖c‖ := div_le_div_of_nonneg_right hnum hcnormpos.le
    _ = 1 / (Real.pi * |u|) := by
          rw [hcnorm]
          field_simp [ne_of_gt hdenpos]

/-- The positive tail of the weighted geometric series used in
Wall's Section 2 off-diagonal bound. -/
private noncomputable def wallMetricGeomTail (ρ : ℝ) (n : ℕ) : ℝ :=
  ρ * ((n : ℝ) * (ρ - 1) + 1) / (ρ ^ n * (ρ - 1) ^ 2)

private theorem wallMetricGeomTail_step (ρ : ℝ) (hρ : 1 < ρ) (n : ℕ) :
    wallMetricGeomTail ρ n =
      (n : ℝ) / ρ ^ n + wallMetricGeomTail ρ (n + 1) := by
  have hρzero : ρ ≠ 0 := ne_of_gt (by linarith : 0 < ρ)
  have hsub : ρ - 1 ≠ 0 := ne_of_gt (sub_pos.mpr hρ)
  have hpow : ρ ^ n ≠ 0 := pow_ne_zero n hρzero
  unfold wallMetricGeomTail
  rw [pow_succ]
  push_cast
  field_simp [hρzero, hsub, hpow]
  ring

private theorem wallMetricGeomSum_le (ρ : ℝ) (hρ : 1 < ρ) (N : ℕ) :
    (∑ n ∈ Finset.range N, (n : ℝ) / ρ ^ n) ≤
      ρ / (ρ - 1) ^ 2 := by
  have htel :
      (∑ n ∈ Finset.range N, (n : ℝ) / ρ ^ n) +
          wallMetricGeomTail ρ N = wallMetricGeomTail ρ 0 := by
    induction N with
    | zero =>
        simp
    | succ n ih =>
        rw [Finset.sum_range_succ]
        calc
          (∑ k ∈ Finset.range n, (k : ℝ) / ρ ^ k) +
                (n : ℝ) / ρ ^ n + wallMetricGeomTail ρ (n + 1) =
              (∑ k ∈ Finset.range n, (k : ℝ) / ρ ^ k) +
                wallMetricGeomTail ρ n := by
                  rw [wallMetricGeomTail_step ρ hρ n]
                  ring
          _ = wallMetricGeomTail ρ 0 := ih
  have htail : 0 ≤ wallMetricGeomTail ρ N := by
    unfold wallMetricGeomTail
    have hp : 0 < ρ := by linarith
    have hs : 0 < ρ - 1 := sub_pos.mpr hρ
    positivity
  have hzero : wallMetricGeomTail ρ 0 = ρ / (ρ - 1) ^ 2 := by
    simp [wallMetricGeomTail]
  rw [hzero] at htel
  linarith

private theorem wallMetricOffdiagTerm_le (ρ : ℝ) (hρ : 1 < ρ)
    {m n : ℕ} (hmn : m < n) :
    1 / (ρ ^ (n + 1) - ρ ^ (m + 1)) ≤
      1 / ((ρ - 1) * ρ ^ n) := by
  have hpow : ρ ^ (m + 1) ≤ ρ ^ n :=
    pow_le_pow_right₀ hρ.le (Nat.succ_le_of_lt hmn)
  have hden :
      (ρ - 1) * ρ ^ n ≤ ρ ^ (n + 1) - ρ ^ (m + 1) := by
    rw [pow_succ]
    nlinarith
  have hρpos : 0 < ρ := by linarith
  have hpos : 0 < (ρ - 1) * ρ ^ n :=
    mul_pos (sub_pos.mpr hρ) (pow_pos hρpos n)
  exact one_div_le_one_div_of_le hpos hden

private theorem wallMetricOffdiagRow_le (ρ : ℝ) (hρ : 1 < ρ)
    (N n : ℕ) (hn : n < N) :
    (∑ m ∈ Finset.range N,
      (if m < n then 1 / (ρ ^ (n + 1) - ρ ^ (m + 1)) else 0)) ≤
      (n : ℝ) / ((ρ - 1) * ρ ^ n) := by
  classical
  have hbound :
      (∑ m ∈ Finset.range N,
        (if m < n then 1 / (ρ ^ (n + 1) - ρ ^ (m + 1)) else 0)) ≤
      ∑ m ∈ Finset.range N,
        (if m < n then 1 / ((ρ - 1) * ρ ^ n) else 0) := by
    apply Finset.sum_le_sum
    intro m hm
    split_ifs with hmn
    · exact wallMetricOffdiagTerm_le ρ hρ hmn
    · exact le_refl _
  have hfilter :
      (Finset.range N).filter (fun m => m < n) = Finset.range n := by
    ext m
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  calc
    _ ≤ ∑ m ∈ Finset.range N,
      (if m < n then 1 / ((ρ - 1) * ρ ^ n) else 0) := hbound
    _ = (n : ℝ) / ((ρ - 1) * ρ ^ n) := by
      rw [← Finset.sum_filter, hfilter]
      simp [div_eq_mul_inv]

/-- Wall (1949), Section 2: the off-diagonal reciprocal gaps of a
geometric sequence have a finite bound independent of the cutoff. -/
theorem wall_powers_offdiag_sum_le (ρ : ℝ) (hρ : 1 < ρ) (N : ℕ) :
    (∑ m ∈ Finset.range N, ∑ n ∈ Finset.range N,
      (if m < n then
        1 / (ρ ^ (n + 1) - ρ ^ (m + 1)) else 0)) ≤
      ρ / (ρ - 1) ^ 3 := by
  have hrow :
      (∑ n ∈ Finset.range N, ∑ m ∈ Finset.range N,
        (if m < n then
          1 / (ρ ^ (n + 1) - ρ ^ (m + 1)) else 0)) ≤
        ∑ n ∈ Finset.range N, (n : ℝ) / ((ρ - 1) * ρ ^ n) := by
    apply Finset.sum_le_sum
    intro n hn
    exact wallMetricOffdiagRow_le ρ hρ N n (Finset.mem_range.mp hn)
  have hρsub : 0 < ρ - 1 := sub_pos.mpr hρ
  calc
    (∑ m ∈ Finset.range N, ∑ n ∈ Finset.range N,
      (if m < n then
        1 / (ρ ^ (n + 1) - ρ ^ (m + 1)) else 0)) =
      (∑ n ∈ Finset.range N, ∑ m ∈ Finset.range N,
        (if m < n then
          1 / (ρ ^ (n + 1) - ρ ^ (m + 1)) else 0)) :=
            Finset.sum_comm
    _ ≤ ∑ n ∈ Finset.range N, (n : ℝ) / ((ρ - 1) * ρ ^ n) :=
      hrow
    _ = (∑ n ∈ Finset.range N, (n : ℝ) / ρ ^ n) / (ρ - 1) := by
      calc
        _ = ∑ n ∈ Finset.range N,
              (((n : ℝ) / ρ ^ n) / (ρ - 1)) := by
          apply Finset.sum_congr rfl
          intro n hn
          simp only [div_eq_mul_inv, mul_inv_rev]
          ring
        _ = (∑ n ∈ Finset.range N, (n : ℝ) / ρ ^ n) / (ρ - 1) := by
          simp only [div_eq_mul_inv, Finset.sum_mul]
    _ ≤ (ρ / (ρ - 1) ^ 2) / (ρ - 1) :=
      div_le_div_of_nonneg_right (wallMetricGeomSum_le ρ hρ N) hρsub.le
    _ = ρ / (ρ - 1) ^ 3 := by
      field_simp [ne_of_gt hρsub]

end Agafonov.Wall1949

#print axioms Agafonov.Wall1949.wall_exp_interval_integral_norm_le
#print axioms Agafonov.Wall1949.wall_powers_offdiag_sum_le
