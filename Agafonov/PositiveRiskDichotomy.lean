module
public import Agafonov.PositiveRiskRates
@[expose] public section

/-! A corrected positive-wager version of ADSD III.1(2). Its strict cumulative-risk
bound is restricted to positive recurrent risk; zero recurrent risk is separate. -/
namespace Agafonov.WeightedGambler
open Filter Topology
noncomputable section
variable {b : ℕ} {α : LetterDistribution b} {Q : Type*}

/-- Positive asymptotic risk makes cumulative risk diverge linearly. -/
theorem risk_tendsto_atTop_of_rate (G : WeightedGambler α Q) (hG : G.Positive)
    (x : ℕ → Fin b) {R : ℝ} (hR : 0 < R)
    (hr : Tendsto (fun n : ℕ => G.risk hG G.start (prefixList x n) / n) atTop (𝓝 R)) :
    Tendsto (fun n : ℕ => G.risk hG G.start (prefixList x n)) atTop atTop := by
  have h := Filter.Tendsto.atTop_mul_pos hR (tendsto_natCast_atTop_atTop (R := ℝ)) hr
  apply h.congr'
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  field_simp

/-- The exact relative risk law uses bits on both sides. -/
theorem logCapital_div_risk_tendsto (G : WeightedGambler α Q) (hG : G.Positive)
    (x : ℕ → Fin b) {R : ℝ} (hR : 0 < R)
    (hl : Tendsto (fun n : ℕ => G.logCapitalBits hG G.start (prefixList x n) / n) atTop (𝓝 (-R)))
    (hr : Tendsto (fun n : ℕ => G.risk hG G.start (prefixList x n) / n) atTop (𝓝 R)) :
    Tendsto (fun n : ℕ => G.logCapitalBits hG G.start (prefixList x n) /
      G.risk hG G.start (prefixList x n)) atTop (𝓝 (-1)) := by
  have h := hl.div hr (ne_of_gt hR)
  simp only [neg_div, div_self (ne_of_gt hR)] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  exact div_div_div_cancel_right₀ hn0 _ _

/-- The strict ADSD-shaped bound is valid once the recurrent risk rate is positive.
No positive lower bound on γ is needed in this finite-risk, positive-rate case. -/
theorem eventual_strict_risk_bound_of_rates (G : WeightedGambler α Q) (hG : G.Positive)
    (x : ℕ → Fin b) {R : ℝ} (hR : 0 < R)
    (hl : Tendsto (fun n : ℕ => G.logCapitalBits hG G.start (prefixList x n) / n) atTop (𝓝 (-R)))
    (hr : Tendsto (fun n : ℕ => G.risk hG G.start (prefixList x n) / n) atTop (𝓝 R))
    (γ : ℝ) (hγ : γ < 1) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      G.capital G.start (prefixList x n) < (2 : ℝ) ^ (-γ * G.risk hG G.start (prefixList x n)) := by
  have hlim := hl.add (hr.const_mul γ)
  have hm : -R + γ * R < 0 := by nlinarith
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hlim.eventually (gt_mem_nhds hm))
  refine ⟨max N 1, fun n hn => ?_⟩
  have hnR : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hsum : (G.logCapitalBits hG G.start (prefixList x n) +
      γ * G.risk hG G.start (prefixList x n)) / n < 0 := by
    rw [add_div, mul_div_assoc]
    exact hN n (by omega)
  have hsum' := (div_lt_iff₀ hnR).mp hsum
  have hlog : Real.log (G.capital G.start (prefixList x n)) / Real.log 2 <
      -γ * G.risk hG G.start (prefixList x n) := by
    change G.logCapitalBits hG G.start (prefixList x n) < _
    linarith
  have he := Real.exp_lt_exp.mpr ((div_lt_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < 2))).mp hlog)
  rw [Real.exp_log (G.capital_pos hG _ _)] at he
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
  simpa only [mul_comm (Real.log 2)] using he

/-- Corrected quantitative positive-wager endpoint. The rate is produced from the
recurrent component. Zero rate retains both transient constants instead of asserting
a false universal strict risk inequality. -/
theorem positive_risk_dichotomy [Fintype Q] (G : WeightedGambler α Q)
    (hG : G.Positive) (hα : α.FullSupport) {x : ℕ → Fin b} (hx : IsWeightedNormal α x) :
    ∃ R : ℝ, 0 ≤ R ∧
      Tendsto (fun n : ℕ => G.logCapitalBits hG G.start (prefixList x n) / n) atTop (𝓝 (-R)) ∧
      Tendsto (fun n : ℕ => G.risk hG G.start (prefixList x n) / n) atTop (𝓝 R) ∧
      (R = 0 → ∃ s : ℕ, ∀ n : ℕ, s ≤ n →
        G.capital G.start (prefixList x n) = G.capital G.start (prefixList x s) ∧
        G.risk hG G.start (prefixList x n) = G.risk hG G.start (prefixList x s)) ∧
      (0 < R →
        Tendsto (fun n : ℕ => G.risk hG G.start (prefixList x n)) atTop atTop ∧
        Tendsto (fun n : ℕ => G.logCapitalBits hG G.start (prefixList x n) /
          G.risk hG G.start (prefixList x n)) atTop (𝓝 (-1)) ∧
        ∀ γ : ℝ, γ < 1 → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
          G.capital G.start (prefixList x n) <
            (2 : ℝ) ^ (-γ * G.risk hG G.start (prefixList x n))) := by
  obtain ⟨R, hR, hl, hr, hzero⟩ := G.exists_positive_risk_rates hG hα hx
  exact ⟨R, hR, hl, hr, hzero, fun hp =>
    ⟨G.risk_tendsto_atTop_of_rate hG x hp hr,
      G.logCapital_div_risk_tendsto hG x hp hl hr,
      fun γ hγ => G.eventual_strict_risk_bound_of_rates hG x hp hl hr γ hγ⟩⟩

end
end Agafonov.WeightedGambler
