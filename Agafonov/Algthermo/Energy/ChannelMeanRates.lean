module
public import Agafonov.Algthermo.Energy.ChannelMixing
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Tactic.Linarith
@[expose] public section

/-!
# Mean rates from individual starting clusters

In the channel model of §4 of *Partition functions of finite-state energies
and loss of normality*, a fixed-length prefix mixes the initial cluster.
The bounded cut error and the finite prefix cost disappear after division
by the number of return blocks.
-/

namespace Agafonov.Algthermo.Energy

open Filter Topology
open scoped BigOperators

/-- If mixing the starting cluster only changes the expected energy
by a bounded amount, each starting cluster has the asymptotic
expected rate of the uniform orbit average. -/
theorem channelMeanRate_of_mixing {I : Type*} [Fintype I] [Nonempty I]
    (P : I → I → ℝ) (δ : ℝ) (hδ : 0 < δ)
    (hrow : ∀ i, ∑ j, P i j = 1) (hcol : ∀ j, ∑ i, P i j = 1)
    (hfloor : ∀ i j, δ ≤ P i j)
    (u : ℕ → I → ℝ) (a : ℕ → ℝ) (θ B : ℝ)
    (hmean : ∀ n, ∑ j, u n j = (Fintype.card I : ℝ) * a n)
    (hB : ∀ n j, |u n j - a n| ≤ B * n)
    (E : ℕ → ℝ)
    (hcut : ∀ t n i, |u n i - channelKernelIterate P t (u n) i| ≤ E t)
    (ha : Tendsto (fun n : ℕ => a n / n) atTop (𝓝 θ)) (i : I) :
    Tendsto (fun n : ℕ => u n i / n) atTop (𝓝 θ) := by
  let ρ := 1 - δ * (Fintype.card I : ℝ)
  have hρ : 0 ≤ ρ ∧ ρ < 1 := channelKernel_contraction_factor P hrow hfloor hδ
  have hpow : Tendsto (fun t : ℕ => ρ^t * B) atTop (𝓝 0) := by
    simpa only [zero_mul] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one hρ.1 hρ.2).mul_const B
  have hdiff : Tendsto (fun n : ℕ => u n i / n - a n / n) atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    obtain ⟨t, ht⟩ := ((tendsto_order.1 hpow).2 (ε / 2) (by positivity)).exists
    have he : Tendsto (fun n : ℕ => E t / (n : ℝ)) atTop (𝓝 0) := by
      have hinv := tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))
      simpa only [Function.comp_apply, div_eq_mul_inv, mul_zero] using hinv.const_mul (E t)
    filter_upwards [eventually_ge_atTop (1 : ℕ),
      (tendsto_order.1 he).2 (ε / 2) (by positivity)] with n hn he'
    have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.succ_le_iff.mp hn)
    have hh := channelKernelIterate_mean_bias_of_error P hrow hcol hfloor (u n)
      (hmean n) (hB n) t i (hcut t n i)
    rw [Real.dist_eq, sub_zero, ← sub_div, abs_div, abs_of_pos hn']
    calc
      _ ≤ (E t + ρ^t * (B * n)) / n := div_le_div_of_nonneg_right hh hn'.le
      _ = E t / n + ρ^t * B := by rw [add_div, ← mul_assoc, mul_div_cancel_right₀ _ hn'.ne']
      _ < ε := by linarith only [he', ht]
  have hsum := hdiff.add ha
  simpa only [sub_add_cancel, zero_add] using hsum

end Agafonov.Algthermo.Energy
