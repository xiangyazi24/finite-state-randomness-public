module
public import Agafonov.ResetMixtureCapital
@[expose] public section

namespace Agafonov
open scoped BigOperators Classical
noncomputable section
variable {b l M J : ℕ}

theorem blockLawGambler_capital_super_succ (α : LetterDistribution b)
    (hα : α.FullSupport) (hl : 0 < l)
    (β : LetterDistribution (Fintype.card (Fin l → Fin b)))
    (hβ : β.FullSupport) (x : ℕ → Fin b) (N M : ℕ) :
    (blockLawGambler α hα hl β hβ).capital (blockPrefixStart hl)
      (prefixList x ((N+1)*(M*l))) =
    (blockLawGambler α hα hl β hβ).capital (blockPrefixStart hl)
      (prefixList x (N*(M*l))) *
    (blockLawGambler α hα hl β hβ).capital (blockPrefixStart hl)
      (prefixList (fun t => x (N*(M*l)+t)) (M*l)) := by
  rw [Nat.add_mul, one_mul, prefix_add, WeightedGambler.capital_append]
  rw [show (blockLawGambler α hα hl β hβ).run (blockPrefixStart hl)
      (prefixList x (N*(M*l))) = blockPrefixStart hl by
    simpa only [Nat.mul_assoc] using
      blockLawGambler_run_aligned α hα hl β hβ x (N*M)]

theorem resetMixture_capital_domination (α : LetterDistribution b) (hα : α.FullSupport)
    (hl : 0 < l) (hM : 0 < M)
    (β : Fin J → LetterDistribution (Fintype.card (Fin l → Fin b))) (hJ : 0 < J)
    (hβ : ∀ j, (β j).FullSupport) (j : Fin J) (x : ℕ → Fin b) (N : ℕ) :
    (blockLawGambler α hα hl (β j) (hβ j)).capital (blockPrefixStart hl)
        (prefixList x (N*(M*l))) / (J : ℝ)^N ≤
    (blockLawGambler α hα (Nat.mul_pos hM hl) (resetMixtureLaw β hJ)
      (resetMixtureLaw_fullSupport β hJ hβ)).capital (blockPrefixStart (Nat.mul_pos hM hl))
        (prefixList x (N*(M*l))) := by
  induction N with
  | zero => simp [WeightedGambler.capital]
  | succ N ih =>
    rw [
      blockLawGambler_capital_super_succ α hα hl (β j) (hβ j) x N M]
    have hrec := blockLawGambler_capital_super_succ α hα (Nat.mul_pos hM hl)
      (resetMixtureLaw β hJ) (resetMixtureLaw_fullSupport β hJ hβ) x N 1
    simp only [one_mul] at hrec
    rw [hrec, pow_succ, mul_div_mul_comm]
    exact mul_le_mul ih (resetMixture_capital_one α hα hl hM β hJ hβ j _)
      (div_nonneg ((blockLawGambler α hα hl (β j) (hβ j)).capital_nonneg _ _)
        (Nat.cast_nonneg _))
      ((blockLawGambler α hα (Nat.mul_pos hM hl) (resetMixtureLaw β hJ)
        (resetMixtureLaw_fullSupport β hJ hβ)).capital_nonneg _ _)

/-- The same fixed-gambler domination in inverse-power form, using the
left-associated prefix length `N * M * l`. -/
theorem resetMixture_capital_ge (α : LetterDistribution b) (hα : α.FullSupport)
    (hl : 0 < l) (hM : 0 < M)
    (β : Fin J → LetterDistribution (Fintype.card (Fin l → Fin b))) (hJ : 0 < J)
    (hβ : ∀ j, (β j).FullSupport) (j : Fin J) (x : ℕ → Fin b) (N : ℕ) :
    ((J : ℝ)⁻¹)^N *
      (blockLawGambler α hα hl (β j) (hβ j)).capital (blockPrefixStart hl)
        (prefixList x (N*M*l)) ≤
    (blockLawGambler α hα (Nat.mul_pos hM hl) (resetMixtureLaw β hJ)
      (resetMixtureLaw_fullSupport β hJ hβ)).capital (blockPrefixStart (Nat.mul_pos hM hl))
        (prefixList x (N*M*l)) := by
  rw [inv_pow, mul_comm]
  simpa only [Nat.mul_assoc, div_eq_mul_inv] using
    resetMixture_capital_domination α hα hl hM β hJ hβ j x N

end
end Agafonov
