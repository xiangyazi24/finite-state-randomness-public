import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics

/-!
# Cesàro convergence of double averages

If the Cesàro means of a real sequence `c` converge to `L`, then so do the
double means `N⁻² ∑_{i,j<N} c (|i - j|)`. No boundedness of `c` is needed.
This is the averaging step in the mean-ergodic form of the cylinder
correlation criterion, Kamae (1973), §1.1.

The double sum equals `2 ∑_{m<N} S (m + 1) - N c 0` with `S n = ∑_{k<n} c k`;
writing `S (m + 1) = (m + 1) (L + b m)` with `b m → 0`, the error is bounded
by a constant over `N` plus twice the Cesàro mean of `|b|`.
-/

namespace Agafonov.Kamae1973

open Filter Topology

/-- The double sum over `i, j < N` of `c (max i j - min i j)` in terms of the
partial sums of `c`. -/
private theorem double_sum_eq (c : ℕ → ℝ) (N : ℕ) :
    ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, c (max i j - min i j) =
      2 * ∑ m ∈ Finset.range N, (∑ k ∈ Finset.range (m + 1), c k) - N * c 0 := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hrev : ∑ i ∈ Finset.range (N + 1), c (N - i) =
        ∑ k ∈ Finset.range (N + 1), c k := by
      have h := Finset.sum_range_reflect c (N + 1)
      simpa using h
    have hrow : ∑ j ∈ Finset.range (N + 1), c (max N j - min N j) =
        ∑ k ∈ Finset.range (N + 1), c k := by
      rw [← hrev]
      refine Finset.sum_congr rfl (fun j hj => ?_)
      have hj' : j ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [max_eq_left hj', min_eq_right hj']
    have hcol : ∑ i ∈ Finset.range N, c (max i N - min i N) =
        ∑ k ∈ Finset.range (N + 1), c k - c 0 := by
      have h : ∑ i ∈ Finset.range N, c (max i N - min i N) =
          ∑ i ∈ Finset.range N, c (N - i) :=
        Finset.sum_congr rfl (fun i hi => by
          have hi' : i ≤ N := (Finset.mem_range.mp hi).le
          rw [max_eq_right hi', min_eq_left hi'])
      rw [h, ← hrev, Finset.sum_range_succ, Nat.sub_self]
      ring
    have hsplit : ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range (N + 1), c (max i j - min i j) =
        ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, c (max i j - min i j) +
          ∑ i ∈ Finset.range N, c (max i N - min i N) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun i _ => Finset.sum_range_succ _ _)
    rw [Finset.sum_range_succ
        (fun i => ∑ j ∈ Finset.range (N + 1), c (max i j - min i j)) N,
      Finset.sum_range_succ (fun m => ∑ k ∈ Finset.range (m + 1), c k) N,
      hsplit, hrow, hcol, ih]
    push_cast
    ring

private theorem sum_range_succ_cast (N : ℕ) :
    ∑ m ∈ Finset.range N, ((m : ℝ) + 1) = (N : ℝ) * ((N : ℝ) + 1) / 2 := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

/-- If the Cesàro means of `c` converge to `L`, so do the double means of
`c (max i j - min i j)` over `i, j < N`. Kamae (1973), §1.1. -/
theorem cesaro_double_average_tendsto (c : ℕ → ℝ) (L : ℝ)
    (hc : Filter.Tendsto (fun N : ℕ => (∑ k ∈ Finset.range N, c k) / (N : ℝ))
      Filter.atTop (nhds L)) :
    Filter.Tendsto (fun N : ℕ =>
      (∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, c (max i j - min i j)) /
        (N : ℝ) ^ 2) Filter.atTop (nhds L) := by
  let b : ℕ → ℝ := fun m =>
    (∑ k ∈ Finset.range (m + 1), c k) / ((m + 1 : ℕ) : ℝ) - L
  have hb : Tendsto b atTop (𝓝 0) := by
    have h := (hc.comp (tendsto_add_atTop_nat 1)).sub_const L
    rw [sub_self] at h
    exact h
  have hbabs : Tendsto (fun m => |b m|) atTop (𝓝 0) := by
    simpa using hb.abs
  have hces := hbabs.cesaro
  have hS : ∀ m : ℕ, ∑ k ∈ Finset.range (m + 1), c k =
      ((m : ℝ) + 1) * L + ((m : ℝ) + 1) * b m := by
    intro m
    have hm : ((m : ℝ) + 1) ≠ 0 := by positivity
    simp only [b]
    push_cast
    field_simp
    ring
  have hX : ∀ N : ℕ, |∑ m ∈ Finset.range N, ((m : ℝ) + 1) * b m| ≤
      (N : ℝ) * ∑ m ∈ Finset.range N, |b m| := by
    intro N
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum (fun m hm => ?_)
    have hmN : (m : ℝ) + 1 ≤ N := by
      have := Finset.mem_range.mp hm
      exact_mod_cast this
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (m : ℝ) + 1)]
    exact mul_le_mul_of_nonneg_right hmN (abs_nonneg _)
  have hbound : ∀ᶠ N : ℕ in atTop,
      ‖(∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, c (max i j - min i j)) /
          (N : ℝ) ^ 2 - L‖ ≤
        (|L| + |c 0|) / N + 2 * ((N : ℝ)⁻¹ * ∑ m ∈ Finset.range N, |b m|) := by
    refine Filter.eventually_atTop.2 ⟨1, fun N hN => ?_⟩
    have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
    set X := ∑ m ∈ Finset.range N, ((m : ℝ) + 1) * b m with hXdef
    have hsum : ∑ m ∈ Finset.range N, (∑ k ∈ Finset.range (m + 1), c k) =
        L * ((N : ℝ) * ((N : ℝ) + 1) / 2) + X := by
      rw [Finset.sum_congr rfl (fun m _ => hS m), Finset.sum_add_distrib,
        ← Finset.sum_mul, sum_range_succ_cast]
      ring
    have heq : (∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, c (max i j - min i j)) /
          (N : ℝ) ^ 2 - L =
        L / N + 2 * X / (N : ℝ) ^ 2 + (-(c 0) / N) := by
      rw [double_sum_eq, hsum]
      field_simp
      ring
    rw [Real.norm_eq_abs, heq]
    refine (abs_add_three _ _ _).trans ?_
    rw [abs_div, abs_div, abs_div, abs_neg, abs_of_pos hNpos,
      abs_of_pos (by positivity : (0 : ℝ) < (N : ℝ) ^ 2), abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have h2 : 2 * |X| / (N : ℝ) ^ 2 ≤
        2 * ((N : ℝ)⁻¹ * ∑ m ∈ Finset.range N, |b m|) := by
      rw [div_le_iff₀ (by positivity)]
      have := hX N
      have hN2 : (N : ℝ) ^ 2 = N * N := by ring
      rw [hN2, ← hXdef] at *
      calc 2 * |X| ≤ 2 * ((N : ℝ) * ∑ m ∈ Finset.range N, |b m|) := by linarith
        _ = 2 * ((N : ℝ)⁻¹ * ∑ m ∈ Finset.range N, |b m|) * (N * N) := by
          field_simp
    have h1 : |L| / N + |c 0| / N = (|L| + |c 0|) / N := by ring
    linarith
  have hlim : Tendsto (fun N : ℕ =>
      (|L| + |c 0|) / N + 2 * ((N : ℝ)⁻¹ * ∑ m ∈ Finset.range N, |b m|))
      atTop (𝓝 0) := by
    simpa using (tendsto_const_div_atTop_nhds_zero_nat (|L| + |c 0|)).add
      (hces.const_mul 2)
  exact tendsto_sub_nhds_zero_iff.mp (squeeze_zero_norm' hbound hlim)

end Agafonov.Kamae1973

#print axioms Agafonov.Kamae1973.cesaro_double_average_tendsto
