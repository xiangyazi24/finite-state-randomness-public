module
public import Agafonov.Algthermo.NullKernelProgressions
public import Mathlib.Order.Interval.Finset.Nat
@[expose] public section

/-!
# Affine statistics on moving intervals

A bounded sequence with zero Cesàro mean has negligible sum
over every moving subinterval of the sampling prefix. This
allows uniform affine marginals to be restricted to the
activity phases of a truncated window (KR, §6.2).
-/

namespace Agafonov.Algthermo.Affine
open Agafonov.Algthermo Filter Topology
noncomputable section

/-- A prefix with a moving endpoint bounded by N+1 has negligible sum
when normalized by N, even if the endpoint itself stays bounded. -/
theorem tendsto_prefixSum_scaled_zero (v : ℕ → ℝ) (C : ℝ)
    (hC : 0 ≤ C) (hv : ∀ t, |v t| ≤ C)
    (hz : Tendsto (scalarCesaro v) atTop (𝓝 0)) (M : ℕ → ℕ)
    (hM : ∀ N, M N ≤ N + 1) :
    Tendsto (fun N => (∑ t ∈ Finset.range (M N), v t) / (N : ℝ)) atTop (𝓝 0) := by
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp hz (ε / 4) (by positivity)
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (C * K / ε)
  refine ⟨max 1 N₀, ?_⟩
  intro N hN
  have hP : 1 ≤ N := (le_max_left 1 N₀).trans hN
  have hP' : 0 < (N : ℝ) := by exact_mod_cast hP
  simp only [Real.dist_eq, sub_zero, abs_div, abs_of_pos hP']
  apply (div_lt_iff₀ hP').mpr
  by_cases hlarge : max 1 K ≤ M N
  · have hNZ : (0 : ℝ) < (M N : ℝ) := by
      exact_mod_cast (le_max_left 1 K).trans hlarge
    have hsmall := hK (M N) ((le_max_right 1 K).trans hlarge)
    simp only [Real.dist_eq, sub_zero, scalarCesaro, abs_div, abs_of_pos hNZ] at hsmall
    have h := (div_lt_iff₀ hNZ).mp hsmall
    have hMN : (M N : ℝ) ≤ 2 * (N : ℝ) := by
      exact_mod_cast (show M N ≤ 2 * N by have := hM N; omega)
    exact h.trans_le (by nlinarith only [hε, hMN, hP'])
  · have hbound : |∑ t ∈ Finset.range (M N), v t| ≤ C * K := by
      calc
        _ ≤ ∑ t ∈ Finset.range (M N), |v t| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _t ∈ Finset.range (M N), C := Finset.sum_le_sum fun t _ => hv t
        _ = (M N : ℝ) * C := by simp [nsmul_eq_mul]
        _ ≤ _ := by
          rw [mul_comm C]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast (show M N ≤ K by omega)) hC
    have hN₀' : (N₀ : ℝ) ≤ N := by exact_mod_cast (le_max_right 1 N₀).trans hN
    exact hbound.trans_lt (by simpa only [mul_comm ε] using (div_lt_iff₀ hε).mp (hN₀.trans_le hN₀'))

/-- The sum on (l,u] is a difference between prefixes even when the
interval is empty. -/
theorem sum_Ioc_eq_range_difference (v : ℕ → ℝ) (l u : ℕ) :
    ∑ t ∈ Finset.Ioc l u, v t =
      (∑ t ∈ Finset.range (u+1), v t) -
        ∑ t ∈ Finset.range (min l u + 1), v t := by
  classical
  have hsub : Finset.range (min l u + 1) ⊆ Finset.range (u+1) :=
    Finset.range_mono (Nat.succ_le_succ (min_le_right _ _))
  have hset : (Finset.range (u+1)) \ (Finset.range (min l u + 1)) = Finset.Ioc l u := by
    ext t
    simp only [Finset.mem_sdiff, Finset.mem_range, Finset.mem_Ioc]
    omega
  have h := Finset.sum_sdiff (f := v) hsub
  rw [hset] at h
  linarith

/-- A signed test with zero full-prefix Cesàro mean has zero mean
on every moving interval, normalized by the full horizon. -/
theorem tendsto_intervalSum_scaled_zero (v : ℕ → ℝ) (C : ℝ)
    (hC : 0 ≤ C) (hv : ∀ t, |v t| ≤ C)
    (hz : Tendsto (scalarCesaro v) atTop (𝓝 0)) (l u : ℕ → ℕ)
    (hU : ∀ N, u N ≤ N) :
    Tendsto (fun N => (∑ t ∈ Finset.Ioc (l N) (u N), v t) / (N : ℝ)) atTop (𝓝 0) := by
  have hu := tendsto_prefixSum_scaled_zero v C hC hv hz (fun N => u N+1)
    (fun N => Nat.succ_le_succ (hU N))
  have hl := tendsto_prefixSum_scaled_zero v C hC hv hz (fun N => min (l N) (u N)+1)
    (fun N => Nat.succ_le_succ ((min_le_right _ _).trans (hU N)))
  simpa only [sum_Ioc_eq_range_difference, sub_div, sub_zero] using hu.sub hl

end

end Agafonov.Algthermo.Affine
