module
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
@[expose] public section

/-! A scalar finite-sum comparison underlying the extended-KL reference proof.
This module is independent of the larger Agafonov import closure. It does not
identify the real sum with extended KL in the presence of support failures. -/
namespace Agafonov
open Filter Topology
open scoped BigOperators

/-- The literal base-two finite KL sum, without an infinity convention. -/
noncomputable def finiteKLSumBits {ι : Type*} [Fintype ι] (μ α : ι → ℝ) : ℝ :=
  (∑ a, μ a * Real.log (μ a / α a)) / Real.log 2

/-- A finite sum of absolute reference-log differences, in bits. -/
noncomputable def finiteLogReferenceError {ι : Type*} [Fintype ι] (α β : ι → ℝ) : ℝ :=
  (∑ a, |Real.log (α a) - Real.log (β a)|) / Real.log 2

theorem finiteLogReferenceError_symm {ι : Type*} [Fintype ι] (α β : ι → ℝ) :
    finiteLogReferenceError α β = finiteLogReferenceError β α := by
  simp only [finiteLogReferenceError, abs_sub_comm]

/-- Uniform in the numerator weights: zero numerator coordinates are allowed. -/
theorem finiteKLSumBits_le_add_referenceError {ι : Type*} [Fintype ι]
    (μ α β : ι → ℝ) (hμ : ∀ a, 0 ≤ μ a ∧ μ a ≤ 1)
    (hα : ∀ a, 0 < α a) (hβ : ∀ a, 0 < β a) :
    finiteKLSumBits μ α ≤ finiteKLSumBits μ β + finiteLogReferenceError α β := by
  unfold finiteKLSumBits finiteLogReferenceError
  rw [← add_div]
  apply div_le_div_of_nonneg_right _ (Real.log_pos (by norm_num)).le
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro a _
  by_cases hz : μ a = 0
  · simp only [hz, zero_div, zero_mul, zero_add]
    exact abs_nonneg _
  · rw [Real.log_div hz (ne_of_gt (hα a)), Real.log_div hz (ne_of_gt (hβ a))]
    have h := mul_le_mul_of_nonneg_left
      (le_abs_self (Real.log (β a) - Real.log (α a))) (hμ a).1
    have h' := mul_le_mul_of_nonneg_right (hμ a).2
      (abs_nonneg (Real.log (β a) - Real.log (α a)))
    have hbound := h.trans h'
    rw [one_mul, abs_sub_comm (Real.log (β a))] at hbound
    linarith

/-- The absolute comparison is derived without subtracting extended infinities. -/
theorem abs_finiteKLSumBits_sub_le_referenceError {ι : Type*} [Fintype ι]
    (μ α β : ι → ℝ) (hμ : ∀ a, 0 ≤ μ a ∧ μ a ≤ 1)
    (hα : ∀ a, 0 < α a) (hβ : ∀ a, 0 < β a) :
    |finiteKLSumBits μ α - finiteKLSumBits μ β| ≤ finiteLogReferenceError α β := by
  have hab := finiteKLSumBits_le_add_referenceError μ α β hμ hα hβ
  have hba := finiteKLSumBits_le_add_referenceError μ β α hμ hβ hα
  rw [finiteLogReferenceError_symm β α] at hba
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Coordinatewise convergence to positive reference coordinates removes the error. -/
theorem finiteLogReferenceError_tendsto_zero {ι : Type*} [Fintype ι]
    (α : ι → ℝ) (hα : ∀ a, 0 < α a) (β : ℕ → ι → ℝ)
    (hβ : ∀ a, Tendsto (fun n => β n a) atTop (𝓝 (α a))) :
    Tendsto (fun n => finiteLogReferenceError α (β n)) atTop (𝓝 0) := by
  have ht (a : ι) : Tendsto
      (fun n => |Real.log (α a) - Real.log (β n a)|) atTop (𝓝 0) := by
    have hc : Tendsto (fun _ : ℕ => Real.log (α a)) atTop (𝓝 (Real.log (α a))) :=
      tendsto_const_nhds
    simpa using (hc.sub ((hβ a).log (ne_of_gt (hα a)))).abs
  have hs := (tendsto_finsetSum Finset.univ (fun a _ => ht a)).div_const (Real.log 2)
  simpa only [Finset.sum_const_zero, zero_div, finiteLogReferenceError] using hs

end Agafonov
