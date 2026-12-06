module
public import Mathlib.NumberTheory.NumberField.House
public import Mathlib.NumberTheory.NumberField.Norm
public import Mathlib.Tactic.Linarith
@[expose] public section

/-!
# Separation of nonzero algebraic integers from zero

The coefficients of the finite stationary system for Bienvenu, Cifuentes
and Gimbert, Theorem 36 (arXiv:2604.12457v1), are algebraic. The norm of a
nonzero algebraic integer gives a lower bound for each conjugate when
the house and field degree are bounded.
-/

namespace Agafonov.MatrixNormality.ClassifierQueries

open scoped NumberField

/-- A nonzero algebraic integer has rational norm of absolute value at least one. -/
theorem one_le_norm_of_algebraicInteger {K : Type*} [Field K] [NumberField K]
    {α : K} (hint : IsIntegral ℤ α) (hα : α ≠ 0) :
    1 ≤ ‖Algebra.norm ℚ α‖ := by
  let x : 𝓞 K := ⟨α, hint⟩
  have he : (Algebra.norm ℤ x : ℚ) = Algebra.norm ℚ α := Algebra.coe_norm_int x
  have hz : Algebra.norm ℤ x ≠ 0 := by
    intro h
    apply (Algebra.norm_ne_zero_iff (R := ℚ)).mpr hα
    rw [← he, h]
    simp
  rw [← he, ← Rat.norm_cast_real, Rat.cast_intCast, Real.norm_eq_abs]
  have hh : (1 : ℤ) ≤ |Algebra.norm ℤ x| := by
    have hpos := abs_pos.mpr hz
    omega
  exact_mod_cast hh

/-- A bound on the conjugates and the degree bounds each nonzero conjugate away from zero. -/
theorem algebraicInteger_separation {K : Type*} [Field K] [NumberField K]
    {α : K} (hint : IsIntegral ℤ α) (hα : α ≠ 0) (σ : K →+* ℂ)
    {H : ℝ} (hH : 1 ≤ H) (hhouse : NumberField.house α ≤ H)
    {D : ℕ} (hD : Module.finrank ℚ K ≤ D) :
    (H ^ D)⁻¹ ≤ ‖σ α‖ := by
  have hle := NumberField.norm_norm_le_norm_mul_house_pow α σ
  have hp : NumberField.house α ^ (Module.finrank ℚ K - 1) ≤ H ^ D :=
    (pow_le_pow_left₀ (NumberField.house_nonneg α) hhouse _).trans
      (pow_le_pow_right₀ hH (by omega))
  have h := (one_le_norm_of_algebraicInteger hint hα).trans
    (hle.trans (mul_le_mul_of_nonneg_left hp (norm_nonneg _)))
  rw [← one_div]
  exact (div_le_iff₀ (pow_pos (by linarith) _)).mpr h

/-- A power-of-two house bound yields an explicit bit precision for zero tests. -/
theorem algebraicInteger_binarySeparation {K : Type*} [Field K] [NumberField K]
    {α : K} (hint : IsIntegral ℤ α) (hα : α ≠ 0) (σ : K →+* ℂ)
    {height degree : ℕ} (hhouse : NumberField.house α ≤ (2 : ℝ) ^ height)
    (hdegree : Module.finrank ℚ K ≤ degree) :
    ((2 : ℝ) ^ (height * degree))⁻¹ ≤ ‖σ α‖ := by
  rw [pow_mul]
  exact algebraicInteger_separation hint hα σ (one_le_pow₀ (by norm_num)) hhouse hdegree

/-- A strict absolute error below half the separation threshold permits an exact zero test. -/
theorem zero_iff_small_of_separated {x approximation separation : ℝ}
    (hsep : x ≠ 0 → separation ≤ |x|)
    (herr : |approximation - x| < separation / 2) :
    x = 0 ↔ |approximation| < separation / 2 := by
  constructor
  · rintro rfl
    simpa using herr
  · intro hsmall
    by_contra hzero
    have htriangle : |x| ≤ |approximation| + |approximation - x| := by
      calc
        |x| = |approximation + -(approximation - x)| := by
          congr 1
          ring
        _ ≤ |approximation| + |approximation - x| := by
          simpa only [abs_neg] using abs_add_le approximation (-(approximation - x))
    linarith [hsep hzero]

end Agafonov.MatrixNormality.ClassifierQueries
