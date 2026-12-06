module
public import Agafonov.Algthermo.AdaptiveRecurrence
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
@[expose] public section

/-!
# Strong success from a positive polynomial capital exponent

The three-head separation (§4) produces a normalized capital whose
logarithm divided by log time tends to one half. Such a limit supplies
the strong-success conjunct directly.
-/

namespace Agafonov.Algthermo.Heads

open Algthermo Filter Multihead Topology

/-- Nonnegative capital with positive limiting polynomial exponent tends
to infinity along the full sequence of prefixes. -/
theorem tendsto_atTop_of_positive_log_ratio (d : ℕ → ℝ) (h0 : ∀ n, 0 ≤ d n)
    (p : ℝ) (hp : 0 < p)
    (hlim : Tendsto (fun n => Real.log (d n) / Real.log n) atTop (𝓝 p)) :
    Tendsto d atTop atTop := by
  have hhalf : 0 < p / 2 := by positivity
  have hlog : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hlin : Tendsto (fun n : ℕ => (p / 2) * Real.log n) atTop atTop :=
    (tendsto_const_mul_atTop_of_pos hhalf).mpr hlog
  apply tendsto_atTop_mono' atTop _ (Real.tendsto_exp_atTop.comp hlin)
  filter_upwards [(tendsto_order.1 hlim).1 (p / 2) (by linarith),
    eventually_ge_atTop (2 : ℕ)] with n hn htwo
  have hnpos : 0 < Real.log (n : ℝ) := by
    apply Real.log_pos
    exact_mod_cast (show 1 < n by omega)
  have hprod := (lt_div_iff₀ hnpos).mp hn
  have hd : 0 < d n := by
    by_contra! h
    rw [le_antisymm h (h0 n), Real.log_zero] at hprod
    exact (not_lt_of_ge (mul_nonneg hhalf.le hnpos.le)) hprod
  change Real.exp ((p / 2) * Real.log (n : ℝ)) ≤ d n
  rw [← Real.exp_log hd]
  exact Real.exp_le_exp.mpr hprod.le

/-- A polynomial exponent of one half on the separating tape proves
strong success for its three-head gambler. -/
theorem threeHead_strongSuccess_of_exponent {q : ℕ}
    (G : AdaptiveMultiheadGambler (Fin 2) (Fin q) 2) (x : ℕ → Fin 2)
    (h : Tendsto (fun n => Real.log (G.finiteNormalizedCapital (prefixList x n)) /
      Real.log n) atTop (𝓝 (1 / 2 : ℝ))) : StrongSuccess G.finiteNormalizedCapital x :=
  tendsto_atTop_of_positive_log_ratio _ (fun n => G.finiteNormalizedCapital_nonneg (prefixList x n))
    (1 / 2) (by norm_num) h

end Agafonov.Algthermo.Heads
