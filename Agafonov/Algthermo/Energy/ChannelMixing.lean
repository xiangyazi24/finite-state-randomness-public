module
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.Card
public import Mathlib.Basic.Real.Basic
@[expose] public section

/-!
# Mixing for a finite doubly stochastic kernel

The orbit-rate argument in §4 of *Partition functions of finite-state
energies and loss of normality* uses a positive power of the permutation
chain. A uniform lower bound on the entries gives uniform convergence of
averaged observables to their orbit mean.
-/

namespace Agafonov.Algthermo.Energy

open scoped BigOperators

variable {I : Type*} [Fintype I]

/-- Apply a kernel to an observable by averaging over the destination index. -/
def channelKernelApply (P : I → I → ℝ) (f : I → ℝ) (i : I) : ℝ :=
  ∑ j, P i j * f j

/-- Apply a kernel a prescribed number of times. -/
def channelKernelIterate (P : I → I → ℝ) : ℕ → (I → ℝ) → I → ℝ
  | 0, f => f
  | n + 1, f => channelKernelApply P (channelKernelIterate P n f)

/-- Column sums of one preserve the sum of an observable. -/
theorem channelKernelApply_sum (P : I → I → ℝ)
    (hcol : ∀ j, ∑ i, P i j = 1) (f : I → ℝ) :
    (∑ i, channelKernelApply P f i) = ∑ i, f i := by
  calc
    _ = ∑ j, ∑ i, P i j * f j := Finset.sum_comm
    _ = ∑ j, f j := by
      apply Finset.sum_congr rfl
      intro j _
      rw [← Finset.sum_mul, hcol j, one_mul]

/-- Iteration preserves the sum, in particular a zero sum. -/
theorem channelKernelIterate_sum (P : I → I → ℝ)
    (hcol : ∀ j, ∑ i, P i j = 1) (f : I → ℝ) (n : ℕ) :
    (∑ i, channelKernelIterate P n f i) = ∑ i, f i := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (∑ i, channelKernelApply P (channelKernelIterate P n f) i) = _
    rw [channelKernelApply_sum P hcol, ih]

private theorem channelKernel_floor_sum (P : I → I → ℝ) {δ : ℝ}
    (hrow : ∀ i, ∑ j, P i j = 1) (i : I) :
    (∑ j, (P i j - δ)) = 1 - δ * (Fintype.card I : ℝ) := by
  rw [Finset.sum_sub_distrib, hrow i]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]

/-- The contraction coefficient of a positive kernel on a nonempty index
set is nonnegative and strictly less than one. -/
theorem channelKernel_contraction_factor [Nonempty I] (P : I → I → ℝ) {δ : ℝ}
    (hrow : ∀ i, ∑ j, P i j = 1) (hfloor : ∀ i j, δ ≤ P i j) (hδ : 0 < δ) :
    0 ≤ 1 - δ * (Fintype.card I : ℝ) ∧ 1 - δ * (Fintype.card I : ℝ) < 1 := by
  obtain ⟨i⟩ := (inferInstance : Nonempty I)
  constructor
  · rw [← channelKernel_floor_sum P hrow i]
    exact Finset.sum_nonneg fun j _ => sub_nonneg.mpr (hfloor i j)
  · exact sub_lt_self _ (mul_pos hδ (Nat.cast_pos.mpr Fintype.card_pos))

/-- A common floor can be subtracted from the kernel when the observable
sums to zero. The remaining row mass is the contraction coefficient. -/
theorem channelKernelApply_abs_le (P : I → I → ℝ) {δ B : ℝ}
    (hrow : ∀ i, ∑ j, P i j = 1) (hfloor : ∀ i j, δ ≤ P i j)
    (f : I → ℝ) (hf : ∑ j, f j = 0) (hB : ∀ j, |f j| ≤ B) (i : I) :
    |channelKernelApply P f i| ≤ (1 - δ * (Fintype.card I : ℝ)) * B := by
  have he : (∑ j, (P i j - δ) * f j) = channelKernelApply P f i := by
    simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, hf, mul_zero, sub_zero,
      channelKernelApply]
  rw [← he]
  calc
    _ ≤ ∑ j, |(P i j - δ) * f j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j, (P i j - δ) * B := by
      apply Finset.sum_le_sum
      intro j _
      have hj := sub_nonneg.mpr (hfloor i j)
      rw [abs_mul, abs_of_nonneg hj]
      exact mul_le_mul_of_nonneg_left (hB j) hj
    _ = (1 - δ * (Fintype.card I : ℝ)) * B := by
      rw [← Finset.sum_mul, channelKernel_floor_sum P hrow i]

/-- A finite doubly stochastic kernel contracts the uniform bound on a
zero-sum observable geometrically. The pointwise hypothesis on the
initial bound allows any bound on the supremum. -/
theorem channelKernelIterate_abs_le (P : I → I → ℝ) {δ B : ℝ}
    (hrow : ∀ i, ∑ j, P i j = 1) (hcol : ∀ j, ∑ i, P i j = 1)
    (hfloor : ∀ i j, δ ≤ P i j) (f : I → ℝ)
    (hf : ∑ j, f j = 0) (hB : ∀ j, |f j| ≤ B) (n : ℕ) :
    ∀ i, |channelKernelIterate P n f i| ≤ (1 - δ * (Fintype.card I : ℝ)) ^ n * B := by
  induction n with
  | zero =>
    intro i
    simpa only [channelKernelIterate, pow_zero, one_mul] using hB i
  | succ n ih =>
    intro i
    have hzero : ∑ j, channelKernelIterate P n f j = 0 :=
      (channelKernelIterate_sum P hcol f n).trans hf
    calc
      _ ≤ (1 - δ * (Fintype.card I : ℝ)) * ((1 - δ * (Fintype.card I : ℝ)) ^ n * B) :=
        channelKernelApply_abs_le P hrow hfloor (channelKernelIterate P n f) hzero ih i
      _ = (1 - δ * (Fintype.card I : ℝ)) ^ (n + 1) * B := by
        rw [pow_succ', mul_assoc]

private theorem channelKernelApply_sub_const (P : I → I → ℝ)
    (hrow : ∀ i, ∑ j, P i j = 1) (f : I → ℝ) (μ : ℝ) (i : I) :
    channelKernelApply P (fun j => f j - μ) i = channelKernelApply P f i - μ := by
  simp only [channelKernelApply, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hrow,
    one_mul]

private theorem channelKernelIterate_sub_const (P : I → I → ℝ)
    (hrow : ∀ i, ∑ j, P i j = 1) (f : I → ℝ) (μ : ℝ) (n : ℕ) :
    channelKernelIterate P n (fun j => f j - μ) =
      fun i => channelKernelIterate P n f i - μ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    funext i
    change channelKernelApply P (channelKernelIterate P n (fun j => f j - μ)) i =
      channelKernelApply P (channelKernelIterate P n f) i - μ
    rw [ih, channelKernelApply_sub_const P hrow]

/-- The iterated kernel approaches the uniform mean of an observable,
with error controlled by its centered uniform bound. -/
theorem channelKernelIterate_mean_bias (P : I → I → ℝ) {δ B μ : ℝ}
    (hrow : ∀ i, ∑ j, P i j = 1) (hcol : ∀ j, ∑ i, P i j = 1)
    (hfloor : ∀ i j, δ ≤ P i j) (f : I → ℝ)
    (hmean : ∑ j, f j = (Fintype.card I : ℝ) * μ)
    (hB : ∀ j, |f j - μ| ≤ B) (n : ℕ) (i : I) :
    |channelKernelIterate P n f i - μ| ≤ (1 - δ * (Fintype.card I : ℝ)) ^ n * B := by
  have hzero : ∑ j, (f j - μ) = 0 := by
    rw [Finset.sum_sub_distrib, hmean]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, sub_self]
  have h := channelKernelIterate_abs_le P hrow hcol hfloor (fun j => f j - μ) hzero hB n i
  rwa [channelKernelIterate_sub_const P hrow] at h

/-- A uniformly bounded error in comparison with a mixed observable adds
directly to the error bound relative to its uniform mean. -/
theorem channelKernelIterate_mean_bias_of_error (P : I → I → ℝ) {δ B μ E : ℝ}
    (hrow : ∀ i, ∑ j, P i j = 1) (hcol : ∀ j, ∑ i, P i j = 1)
    (hfloor : ∀ i j, δ ≤ P i j) (f : I → ℝ)
    (hmean : ∑ j, f j = (Fintype.card I : ℝ) * μ)
    (hB : ∀ j, |f j - μ| ≤ B) (n : ℕ) (i : I) {x : ℝ}
    (hx : |x - channelKernelIterate P n f i| ≤ E) :
    |x - μ| ≤ E + (1 - δ * (Fintype.card I : ℝ)) ^ n * B := by
  calc
    |x - μ| =
        |(x - channelKernelIterate P n f i) + (channelKernelIterate P n f i - μ)| := by
      rw [sub_add_sub_cancel]
    _ ≤ |x - channelKernelIterate P n f i| + |channelKernelIterate P n f i - μ| :=
      abs_add_le _ _
    _ ≤ _ := add_le_add hx (channelKernelIterate_mean_bias P hrow hcol hfloor f hmean hB n i)

end Agafonov.Algthermo.Energy
