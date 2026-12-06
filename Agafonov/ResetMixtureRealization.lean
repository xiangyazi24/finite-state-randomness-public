module
public import Agafonov.ResetMixtureDomination
public import Agafonov.ResetMixtureRate
@[expose] public section

namespace Agafonov
open Filter Topology
open scoped BigOperators ENNReal Classical
noncomputable section

/-- Exact empirical index and logarithmic reset charge for every component. -/
theorem resetMixture_log_capital_lower {b k M J : ℕ}
    (α : LetterDistribution b) (hα : α.FullSupport) (hk : 0 < k) (hM : 0 < M)
    (β : Fin J → LetterDistribution (Fintype.card (Fin k → Fin b))) (hJ : 0 < J)
    (hβ : ∀ j, (β j).FullSupport) (x : ℕ → Fin b) (n : ℕ) (j : Fin J) :
    -(n+1 : ℝ) * Real.log (J : ℝ) +
      (((n+1)*M : ℕ) : ℝ) * Real.log 2 *
        (empiricalBlockLaw x k ((n+1)*M-1)).logScore (β j) (α.blockLaw k) ≤
      Real.log ((blockLawGambler α hα (Nat.mul_pos hM hk) (resetMixtureLaw β hJ)
        (resetMixtureLaw_fullSupport β hJ hβ)).capital
          (blockPrefixStart (Nat.mul_pos hM hk)) (prefixList x ((n+1)*(M*k)))) := by
  have hp := (blockLawGambler α hα hk (β j) (hβ j)).capital_pos
    (blockLawGambler_positive α hα hk (β j) (hβ j))
    (blockPrefixStart hk) (prefixList x ((n+1)*(M*k)))
  have hJp : (0 : ℝ) < J := by exact_mod_cast hJ
  have hlog := Real.log_le_log (div_pos hp (pow_pos hJp _))
    (resetMixture_capital_domination α hα hk hM β hJ hβ j x (n+1))
  rw [Real.log_div (ne_of_gt hp) (ne_of_gt (pow_pos hJp _)), Real.log_pow] at hlog
  have hNM : (n+1)*M-1+1 = (n+1)*M := Nat.sub_add_cancel    (Nat.one_le_iff_ne_zero.mpr (Nat.ne_of_gt (Nat.mul_pos (Nat.succ_pos n) hM)))
  have hscore := blockLawGambler_log_capital α hα hk (β j) (hβ j) x ((n+1)*M-1)
  rw [hNM, Nat.mul_assoc] at hscore
  have hcast : (((n+1)*M-1 : ℕ) : ℝ) + 1 = (((n+1)*M : ℕ) : ℝ) := by
    exact_mod_cast hNM
  rw [hcast] at hscore
  rw [hscore] at hlog
  push_cast at hlog ⊢
  linarith

/-- One fixed positive rational finite-state reset gambler attains every rate
strictly below lower divergence at all sufficiently late aligned prefixes. -/
theorem exists_finiteState_block_log_rate_of_lt_lowerDivergence {b : ℕ}
    (α : LetterDistribution b) (hα : α.FullSupport) (x : ℕ → Fin b)
    (r : ℝ) (hr : 0 ≤ r) (h : ENNReal.ofReal r < lowerDivergence x α) :
    ∃ (Q : Type) (_ : Fintype Q) (G : WeightedGambler α Q),
      G.Positive ∧ G.RationalWagers ∧ ∃ k : ℕ, 0 < k ∧
        ∀ᶠ n in atTop, r <
          Real.log (G.capital G.start (prefixList x ((n+1)*k))) /
            ((((n+1)*k : ℕ) : ℝ) * Real.log 2) := by
  obtain ⟨k, hk, a, hra, J, hJ, β, hβ, hrat, hcover⟩ :=
    exists_eventual_finite_block_score_cover α hα x r hr h
  obtain ⟨M, hM, hcharge⟩ := exists_reset_length (J := J) hk hra
  let B := resetMixtureLaw (M := M) β hJ
  have hB : B.FullSupport := resetMixtureLaw_fullSupport β hJ hβ
  let G := blockLawGambler α hα (Nat.mul_pos hM hk) B hB
  refine ⟨BlockPrefixState b (M*k), inferInstance, G,
    blockLawGambler_positive α hα (Nat.mul_pos hM hk) B hB,
    blockLawGambler_rational α hα (Nat.mul_pos hM hk) B hB
      (resetMixtureLaw_rational β hJ hrat), M*k, Nat.mul_pos hM hk, ?_⟩
  apply G.eventual_log_rate_of_reset_score_bound x β hk hM hcharge hcover
  intro n j
  exact resetMixture_log_capital_lower α hα hk hM β hJ hβ x n j

end
end Agafonov
