module
public import Agafonov.Wall1949.WallMetricSecondMoment
public import Agafonov.Wall1949.WallMetricExpansion
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
@[expose] public section

/-!
# The second-moment bound in Wall's metric theorem

For `ρ > 1`, `h ≠ 0` and every unit interval `[a, a + 1]`, the integral of
`‖wallWeylSum (fun j => x * ρ ^ j) h N‖ ^ 2` is at most
`N + 2 ρ / (π |h| (ρ - 1) ^ 3)`. Diagonal terms integrate to one; each
off-diagonal pair is bounded by the integral of a nonintegral frequency.
Wall's *Normal Numbers* (1949), Section 2, metric theorem.
-/

open scoped BigOperators Interval

namespace Agafonov.Wall1949

/-- The pairwise character integral arising in the squared norm of a
Weyl sum. Wall (1949), Section 2, metric theorem. -/
private noncomputable def wallMetricPairIntegral
    (ρ : ℝ) (h : ℤ) (a : ℝ) (m n : ℕ) : ℂ :=
  ∫ x in a..a + 1,
    Complex.exp (2 * Real.pi * Complex.I * (h : ℂ) *
      (((ρ ^ (m + 1) - ρ ^ (n + 1) : ℝ)) : ℂ) * (x : ℂ))

/-- A diagonal pair contributes exactly one on a unit interval.
Wall (1949), Section 2, metric theorem. -/
private theorem wallMetricPairIntegral_diag
    (ρ : ℝ) (h : ℤ) (a : ℝ) (m : ℕ) :
    wallMetricPairIntegral ρ h a m m = 1 := by
  unfold wallMetricPairIntegral
  simp [intervalIntegral.integral_const]

/-- At distinct indices, the character integral is bounded by the
reciprocal of the absolute power gap, times the Fourier constant.
Wall (1949), Section 2, metric theorem. -/
private theorem wallMetricPairIntegral_offdiag
    (ρ : ℝ) (hρ : 1 < ρ) (h : ℤ) (hh : h ≠ 0)
    (a : ℝ) (m n : ℕ) (hmn : m ≠ n) :
    ‖wallMetricPairIntegral ρ h a m n‖ ≤
      (1 / (Real.pi * |(h : ℝ)|)) *
        (1 / |ρ ^ (m + 1) - ρ ^ (n + 1)|) := by
  have hhR : (h : ℝ) ≠ 0 := by exact_mod_cast hh
  have hpow : ρ ^ (m + 1) ≠ ρ ^ (n + 1) := by
    intro heq
    have he := (pow_right_strictMono₀ hρ).injective heq
    apply hmn
    omega
  let u : ℝ := (h : ℝ) * (ρ ^ (m + 1) - ρ ^ (n + 1))
  have hu : u ≠ 0 := by
    dsimp [u]
    exact mul_ne_zero hhR (sub_ne_zero.mpr hpow)
  have hrewrite :
      wallMetricPairIntegral ρ h a m n =
        ∫ x in a..a + 1,
          Complex.exp (2 * Real.pi * Complex.I * (u : ℂ) * (x : ℂ)) := by
    unfold wallMetricPairIntegral
    apply intervalIntegral.integral_congr
    intro x _
    dsimp [u]
    push_cast
    ring_nf
  have habs :
      |u| = |(h : ℝ)| * |ρ ^ (m + 1) - ρ ^ (n + 1)| := by
    dsimp [u]
    rw [abs_mul]
  calc
    ‖wallMetricPairIntegral ρ h a m n‖ =
        ‖∫ x in a..a + 1,
          Complex.exp (2 * Real.pi * Complex.I * (u : ℂ) * (x : ℂ))‖ :=
      congrArg norm hrewrite
    _ ≤ 1 / (Real.pi * |u|) :=
      wall_exp_interval_integral_norm_le u a hu
    _ = (1 / (Real.pi * |(h : ℝ)|)) *
        (1 / |ρ ^ (m + 1) - ρ ^ (n + 1)|) := by
      rw [habs]
      simp only [one_div, mul_inv_rev]
      ring

/-- The diagonal and both off-diagonal triangles bound each term.
The two triangles have identical reciprocal-gap sums after swapping
the indices. Wall (1949), Section 2, metric theorem. -/
private theorem wallMetricPairIntegral_majorant
    (ρ : ℝ) (hρ : 1 < ρ) (h : ℤ) (hh : h ≠ 0)
    (a : ℝ) (m n : ℕ) :
    ‖wallMetricPairIntegral ρ h a m n‖ ≤
      (if m = n then (1 : ℝ) else 0) +
      (1 / (Real.pi * |(h : ℝ)|)) *
        (if m < n then
          1 / (ρ ^ (n + 1) - ρ ^ (m + 1)) else 0) +
      (1 / (Real.pi * |(h : ℝ)|)) *
        (if n < m then
          1 / (ρ ^ (m + 1) - ρ ^ (n + 1)) else 0) := by
  rcases lt_trichotomy m n with hlt | heq | hgt
  · have hpow : ρ ^ (m + 1) < ρ ^ (n + 1) :=
      pow_lt_pow_right₀ hρ (Nat.add_lt_add_right hlt 1)
    have habs :
        |ρ ^ (m + 1) - ρ ^ (n + 1)| =
          ρ ^ (n + 1) - ρ ^ (m + 1) := by
      rw [abs_sub_comm, abs_of_pos (sub_pos.mpr hpow)]
    have hb := wallMetricPairIntegral_offdiag ρ hρ h hh a m n (ne_of_lt hlt)
    rw [habs] at hb
    simpa [hlt, ne_of_lt hlt, not_lt_of_ge hlt.le] using hb
  · subst n
    simp [wallMetricPairIntegral_diag]
  · have hpow : ρ ^ (n + 1) < ρ ^ (m + 1) :=
      pow_lt_pow_right₀ hρ (Nat.add_lt_add_right hgt 1)
    have habs :
        |ρ ^ (m + 1) - ρ ^ (n + 1)| =
          ρ ^ (m + 1) - ρ ^ (n + 1) :=
      abs_of_pos (sub_pos.mpr hpow)
    have hb := wallMetricPairIntegral_offdiag ρ hρ h hh a m n (ne_of_gt hgt)
    rw [habs] at hb
    simpa [hgt, ne_of_gt hgt, not_lt_of_ge hgt.le] using hb

/-- The norm of a double finite sum is bounded by the double sum of
the norms. Wall (1949), Section 2, metric theorem. -/
private theorem wallMetric_doubleSum_norm_le (N : ℕ) (J : ℕ → ℕ → ℂ) :
    ‖∑ m ∈ Finset.range N, ∑ n ∈ Finset.range N, J m n‖ ≤
      ∑ m ∈ Finset.range N, ∑ n ∈ Finset.range N, ‖J m n‖ := by
  calc
    _ ≤ ∑ m ∈ Finset.range N,
          ‖∑ n ∈ Finset.range N, J m n‖ := norm_sum_le _ _
    _ ≤ ∑ m ∈ Finset.range N, ∑ n ∈ Finset.range N, ‖J m n‖ := by
      apply Finset.sum_le_sum
      intro m _
      exact norm_sum_le _ _

/-- A diagonal-and-two-triangles majorant collapses to the diagonal
count plus twice one upper triangle.
Wall (1949), Section 2, metric theorem. -/
private theorem wallMetric_doubleSum_majorant
    (N : ℕ) (c : ℝ) (J : ℕ → ℕ → ℂ) (F : ℕ → ℕ → ℝ)
    (hbound : ∀ m n : ℕ,
      ‖J m n‖ ≤ (if m = n then (1 : ℝ) else 0) +
        c * F m n + c * F n m) :
    ‖∑ m ∈ Finset.range N, ∑ n ∈ Finset.range N, J m n‖ ≤
      (N : ℝ) +
        2 * c * (∑ m ∈ Finset.range N, ∑ n ∈ Finset.range N, F m n) := by
  classical
  have hdiag :
      (∑ m ∈ Finset.range N, ∑ n ∈ Finset.range N,
        if m = n then (1 : ℝ) else 0) = (N : ℝ) := by
    calc
      _ = ∑ m ∈ Finset.range N, (1 : ℝ) := by
        apply Finset.sum_congr rfl
        intro m hm
        simp only [Finset.sum_ite_eq, hm, ite_true]
      _ = (N : ℝ) := by simp
  have hswap :
      (∑ m ∈ Finset.range N, ∑ n ∈ Finset.range N, F n m) =
        ∑ m ∈ Finset.range N, ∑ n ∈ Finset.range N, F m n :=
    Finset.sum_comm
  calc
    ‖∑ m ∈ Finset.range N, ∑ n ∈ Finset.range N, J m n‖ ≤
        ∑ m ∈ Finset.range N, ∑ n ∈ Finset.range N, ‖J m n‖ :=
      wallMetric_doubleSum_norm_le N J
    _ ≤ ∑ m ∈ Finset.range N, ∑ n ∈ Finset.range N,
          ((if m = n then (1 : ℝ) else 0) +
            c * F m n + c * F n m) := by
      apply Finset.sum_le_sum
      intro m _
      apply Finset.sum_le_sum
      intro n _
      exact hbound m n
    _ = (∑ m ∈ Finset.range N, ∑ n ∈ Finset.range N,
          if m = n then (1 : ℝ) else 0) +
        c * (∑ m ∈ Finset.range N, ∑ n ∈ Finset.range N, F m n) +
        c * (∑ m ∈ Finset.range N, ∑ n ∈ Finset.range N, F n m) := by
      simp only [Finset.sum_add_distrib, Finset.mul_sum]
    _ = (N : ℝ) +
        2 * c * (∑ m ∈ Finset.range N, ∑ n ∈ Finset.range N, F m n) := by
      rw [hdiag, hswap]
      ring

/-- The integrated squared Weyl sum is at most the diagonal mass plus
the explicit uniform geometric off-diagonal bound.
Wall (1949), Section 2, quoted metric theorem, second-moment step. -/
theorem wallMetric_sq_integral_le (ρ : ℝ) (hρ : 1 < ρ) (h : ℤ) (hh : h ≠ 0)
    (a : ℝ) (N : ℕ) :
    ∫ x in a..a + 1, ‖wallWeylSum (fun j : ℕ => x * ρ ^ j) h N‖ ^ 2 ≤
      (N : ℝ) + 2 * ρ / (Real.pi * |(h : ℝ)| * (ρ - 1) ^ 3) := by
  classical
  let I : ℝ :=
    ∫ x in a..a + 1, ‖wallWeylSum (fun j : ℕ => x * ρ ^ j) h N‖ ^ 2
  let c : ℝ := 1 / (Real.pi * |(h : ℝ)|)
  let F : ℕ → ℕ → ℝ := fun m n =>
    if m < n then 1 / (ρ ^ (n + 1) - ρ ^ (m + 1)) else 0
  let J : ℕ → ℕ → ℂ := wallMetricPairIntegral ρ h a
  have hI_nonneg : 0 ≤ I := by
    dsimp [I]
    apply intervalIntegral.integral_nonneg (by linarith)
    intro x _
    positivity
  have hI_norm : I = ‖(I : ℂ)‖ := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hI_nonneg]
  have hExpansion :
      (I : ℂ) =
        ∑ m ∈ Finset.range N, ∑ n ∈ Finset.range N, J m n := by
    exact wallWeylSum_powers_sq_integral ρ h N a (a + 1)
  have hpoint (m n : ℕ) :
      ‖J m n‖ ≤ (if m = n then (1 : ℝ) else 0) +
        c * F m n + c * F n m :=
    wallMetricPairIntegral_majorant ρ hρ h hh a m n
  have htriangle :=
    wallMetric_doubleSum_majorant N c J F hpoint
  have hOff :
      (∑ m ∈ Finset.range N, ∑ n ∈ Finset.range N, F m n) ≤
        ρ / (ρ - 1) ^ 3 :=
    wall_powers_offdiag_sum_le ρ hρ N
  have hC_nonneg : 0 ≤ 2 * c := by
    dsimp [c]
    positivity
  have hfactor :
      2 * c * (ρ / (ρ - 1) ^ 3) =
        2 * ρ / (Real.pi * |(h : ℝ)| * (ρ - 1) ^ 3) := by
    dsimp [c]
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  calc
    (∫ x in a..a + 1,
      ‖wallWeylSum (fun j : ℕ => x * ρ ^ j) h N‖ ^ 2) = I := rfl
    _ = ‖(I : ℂ)‖ := hI_norm
    _ = ‖∑ m ∈ Finset.range N, ∑ n ∈ Finset.range N, J m n‖ := by
      rw [hExpansion]
    _ ≤ (N : ℝ) +
        2 * c * (∑ m ∈ Finset.range N, ∑ n ∈ Finset.range N, F m n) :=
      htriangle
    _ ≤ (N : ℝ) + 2 * c * (ρ / (ρ - 1) ^ 3) := by
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hOff hC_nonneg)
    _ = (N : ℝ) + 2 * ρ /
        (Real.pi * |(h : ℝ)| * (ρ - 1) ^ 3) := by
      rw [hfactor]

end Agafonov.Wall1949
