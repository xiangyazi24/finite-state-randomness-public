module
public import Agafonov.GamblingConverse
@[expose] public section

namespace Agafonov

/-- A nonnormal stream admits a positive fair finite-state gambler which exceeds
an exponential threshold at arbitrarily large times, as in Schnorr–Stimm (b). -/
theorem exists_positive_exponential_winner {b : ℕ} (hb : 2 ≤ b)
    (x : ℕ → Fin b) (hx : ¬ IsNormal x) :
    ∃ Q : Type, ∃ _inst : Fintype Q, ∃ G : PositiveGambler (Fin b) Q,
      ∃ r : ℝ, 1 < r ∧ ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧
        r ^ n < G.capital G.start (prefixList x n) := by
  classical
  have hnot : ¬ (∀ (Q : Type) [Fintype Q] (G : PositiveGambler (Fin b) Q),
      ∀ η : ℝ, 0 < η → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
        Real.log (G.capital G.start (prefixList x n)) / (n : ℝ) < η) :=
    fun h => hx (isNormal_of_no_exponential_growth hb x h)
  push Not at hnot
  obtain ⟨Q, inst, G, η, hη, hrec⟩ := hnot
  let := inst
  refine ⟨Q, inst, G, Real.exp (η / 2), ?_, fun N => ?_⟩
  · simpa using Real.exp_lt_exp.mpr (show 0 < η / 2 by positivity)
  · obtain ⟨n, hn, hg⟩ := hrec (N + 1)
    have hnN : N ≤ n := by omega
    have hn1 : 1 ≤ n := by omega
    have hnR : 0 < (n : ℝ) := by exact_mod_cast hn1
    have hlog := (le_div_iff₀ hnR).mp hg
    have hstrict : (η / 2) * n < Real.log (G.capital G.start (prefixList x n)) := by
      nlinarith [mul_pos hη hnR]
    have hExp := Real.exp_lt_exp.mpr hstrict
    have hpow : Real.exp ((η / 2) * (n : ℝ)) = (Real.exp (η / 2)) ^ n := by
      rw [mul_comm, Real.exp_nat_mul]
    rw [hpow, Real.exp_log (G.capital_pos G.start _)] at hExp
    exact ⟨n, hnN, hExp⟩

end Agafonov
