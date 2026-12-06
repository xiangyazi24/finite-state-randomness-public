module
public import Agafonov.WeightedNormality
public import Agafonov.FiniteKLRisk
public import Agafonov.FiniteKLSupport
public import Agafonov.BlockEntropy
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Basic.ENNReal.BigOperators
public import Mathlib.Tactic.Ring
@[expose] public section

/-!
# Entropy as the average point-mass relative divergence

This file proves the finite-alphabet, base-two identity expressing Shannon
entropy as the probability-weighted relative divergence from point masses.
Zero-probability coordinates are omitted explicitly, so no product of zero
with an infinite extended-real divergence is formed.

Huang, Lutz, Mayordomo, and Stull, “Asymptotic divergences and strong
dichotomy,” Eq. (3), PDF p. 3, lines 343–350.
-/

namespace Agafonov

open scoped BigOperators ENNReal

noncomputable section

/-- The Dirac probability law concentrated at one alphabet symbol. -/
def pointMassLaw {b : ℕ} (a : Fin b) : LetterDistribution b where
  prob c := if c = a then 1 else 0
  nonneg c := by
    split_ifs <;> norm_num
  sum_eq_one := by
    classical
    simp

private theorem pointMassLaw_kl_finite {b : ℕ}
    (α : LetterDistribution b) (a : Fin b) (ha : 0 < α.prob a) :
    (pointMassLaw a).klBits α ≠ ∞ := by
  intro htop
  obtain ⟨c, hcpos, hczero⟩ :=
    (LetterDistribution.klBits_eq_top_iff (pointMassLaw a) α).mp htop
  have hca : c = a := by
    by_contra hne
    simp [pointMassLaw, hne] at hcpos
  subst c
  exact (ne_of_gt ha) hczero

private theorem pointMassLaw_kl_toReal {b : ℕ}
    (α : LetterDistribution b) (a : Fin b) (ha : 0 < α.prob a) :
    ((pointMassLaw a).klBits α).toReal =
      - Real.log (α.prob a) / Real.log 2 := by
  have hfinite := pointMassLaw_kl_finite α a ha
  have hsum :
      (∑ c : Fin b,
        (pointMassLaw a).prob c *
          Real.log ((pointMassLaw a).prob c / α.prob c)) =
        Real.log (1 / α.prob a) := by
    calc
      _ = ∑ c : Fin b,
          if c = a then Real.log (1 / α.prob a) else 0 := by
            apply Finset.sum_congr rfl
            intro c _hc
            by_cases hca : c = a
            · subst c
              simp [pointMassLaw]
            · simp [pointMassLaw, hca]
      _ = Real.log (1 / α.prob a) := by
        simp
  have hlog :
      Real.log (1 / α.prob a) = - Real.log (α.prob a) := by
    simpa only [one_div] using Real.log_inv (α.prob a)
  rw [LetterDistribution.klBits_finite_value
    (pointMassLaw a) α hfinite, hsum, hlog]

/-- Shannon entropy is the average, over supported symbols, of the
base-two KL divergence from the corresponding point mass to the law.
The zero-coordinate branch is defined to contribute exactly zero.
Huang–Lutz–Mayordomo–Stull, Eq. (3), PDF p. 3, lines 343–350. -/
theorem entropyBits_eq_supported_pointMass_kl {b : ℕ}
    (α : LetterDistribution b) :
    α.entropyBits =
      ∑ a : Fin b,
        if 0 < α.prob a then
          α.prob a * ((pointMassLaw a).klBits α).toReal
        else 0 := by
  classical
  have hterm (a : Fin b) :
      (if 0 < α.prob a then
        α.prob a * ((pointMassLaw a).klBits α).toReal
       else 0) =
        -(α.prob a * Real.log (α.prob a)) / Real.log 2 := by
    by_cases ha : 0 < α.prob a
    · rw [ite_eq_left ha, pointMassLaw_kl_toReal α a ha]
      ring
    · have hzero : α.prob a = 0 :=
        le_antisymm (le_of_not_gt ha) (α.nonneg a)
      simp [hzero]
  calc
    α.entropyBits =
        (∑ a : Fin b, -(α.prob a * Real.log (α.prob a))) *
          (Real.log 2)⁻¹ := by
            simp only [LetterDistribution.entropyBits, div_eq_mul_inv,
              Finset.sum_neg_distrib]
    _ = ∑ a : Fin b,
          (-(α.prob a * Real.log (α.prob a))) * (Real.log 2)⁻¹ := by
            rw [Finset.sum_mul]
    _ = ∑ a : Fin b,
          if 0 < α.prob a then
            α.prob a * ((pointMassLaw a).klBits α).toReal
          else 0 := by
            apply Finset.sum_congr rfl
            intro a _ha
            rw [hterm]
            rw [div_eq_mul_inv]


end
end Agafonov
