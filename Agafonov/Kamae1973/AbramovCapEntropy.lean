import Agafonov.Kamae1973.InducedCapRefinement
import Agafonov.Kamae1973.FiniteLawFactorEntropy

/-!
# Entropy monotonicity under capped return-gap refinement

A coarser return-gap cap is a deterministic factor of a finer cap.
The finite-law factor inequality compares block entropies, and the
nonnegative entropy ratios permit comparison of their indexed infima.
This is the cap monotonicity step of Kamae (1973), P11:17,25, and C12 §7.
-/

namespace Agafonov.Kamae1973

open scoped BigOperators

/-- Positive-length capped block-entropy ratios are nonnegative;
the bounded-below input for the infimum in C12 §7. -/
private theorem cappedEntropyRatio_nonneg
    (μ : BlockFamily Bool) (hρ : 0 < returnGapOneMass μ)
    (K n : ℕ) :
    0 ≤ (inducedCappedLaw μ K hρ).blockEntropy (n + 1) /
      ((n + 1 : ℕ) : ℝ) := by
  exact div_nonneg
    (finiteLawEntropy_nonneg
      ((inducedCappedLaw μ K hρ).law (n + 1))
      ((inducedCappedLaw μ K hρ).nonneg (n + 1))
      ((inducedCappedLaw μ K hρ).normalized (n + 1)))
    (Nat.cast_nonneg (n + 1))

/-- A finer gap cap has at least as much finite-block entropy.
This is the deterministic-factor step of Kamae (1973), P11:17,
and the cap-refinement argument in C12 §7. -/
theorem inducedCappedLaw_blockEntropy_mono
    (μ : BlockFamily Bool) (hρ : 0 < returnGapOneMass μ)
    (K D : ℕ) (hKD : K ≤ D) (m : ℕ) :
    (inducedCappedLaw μ K hρ).blockEntropy m ≤
      (inducedCappedLaw μ D hρ).blockEntropy m := by
  classical
  have hfactor :
      (inducedCappedLaw μ K hρ).law m =
        finitePushforward (returnRecapBlock K)
          ((inducedCappedLaw μ D hρ).law m) := by
    funext v
    change (inducedCappedLaw μ K hρ).law m v =
      ∑ w : Fin m → Fin (D + 1),
        if returnRecapBlock K w = v then
          (inducedCappedLaw μ D hρ).law m w else 0
    exact inducedCappedLaw_cap_factor μ hρ K D hKD m v
  change finiteLawEntropy ((inducedCappedLaw μ K hρ).law m) ≤
    finiteLawEntropy ((inducedCappedLaw μ D hρ).law m)
  rw [hfactor]
  exact finiteLawEntropy_pushforward_le
    (returnRecapBlock K)
    ((inducedCappedLaw μ D hρ).law m)
    ((inducedCappedLaw μ D hρ).nonneg m)
    ((inducedCappedLaw μ D hρ).normalized m)

/-- Entropy rate is monotone under refinement of return-gap caps.
Divide the block-entropy comparison by the positive length and
compare the resulting infima; Kamae (1973), P11:25, and C12 §7. -/
theorem inducedCappedLaw_entropyRate_mono
    (μ : BlockFamily Bool) (hρ : 0 < returnGapOneMass μ)
    (K D : ℕ) (hKD : K ≤ D) :
    (inducedCappedLaw μ K hρ).entropyRate ≤
      (inducedCappedLaw μ D hρ).entropyRate := by
  change
    (⨅ n : ℕ, (inducedCappedLaw μ K hρ).blockEntropy (n + 1) /
      ((n + 1 : ℕ) : ℝ)) ≤
    (⨅ n : ℕ, (inducedCappedLaw μ D hρ).blockEntropy (n + 1) /
      ((n + 1 : ℕ) : ℝ))
  apply ciInf_mono
  · refine ⟨0, ?_⟩
    intro x hx
    obtain ⟨n, rfl⟩ := hx
    exact cappedEntropyRatio_nonneg μ hρ K n
  · intro n
    have hpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) :=
      Nat.cast_pos.mpr (Nat.succ_pos n)
    exact (div_le_div_iff_of_pos_right hpos).2
      (inducedCappedLaw_blockEntropy_mono μ hρ K D hKD (n + 1))

end Agafonov.Kamae1973

#print axioms Agafonov.Kamae1973.inducedCappedLaw_blockEntropy_mono
#print axioms Agafonov.Kamae1973.inducedCappedLaw_entropyRate_mono
