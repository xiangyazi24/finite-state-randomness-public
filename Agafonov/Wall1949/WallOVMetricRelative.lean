import Agafonov.Wall1949.WallOVMetricStatements
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Tactic.Linarith

/-!
# Relative separation in Wall's 1949 A2 estimate

This module reduces the signed relative-separation property to
uniform separation for finitely many positive actual top exponents.
The remaining finite-top estimate is the metric part of Wall's
1949 A2 argument.
-/

namespace Agafonov
namespace Wall1949

open MeasureTheory

/-- Uniform separation for a bounded range of positive actual top
exponents, with the bound allowed to depend on the range. -/
def FinitePositiveTopGap (β : ℝ) : Prop :=
  ∀ h : ℕ, 2 ≤ h → ∀ S : ℕ,
    ∃ δ : ℝ, 0 < δ ∧
      ∀ s : ℕ, 1 ≤ s → s < S →
        ∀ σ : ℕ → ℤ, IsSigned σ →
          δ ≤ |(h : ℝ) + signedValue β (s : ℤ) σ|

/-- The leading-digit estimate has a cutoff depending only on h and
the lower endpoint ten, not on the signed digit sequence. -/
private theorem signedValue_large_top_distance_uniform
    (β : ℝ) (h : ℕ) (hβ : 10 < β) (hh : 2 ≤ h) :
    ∃ S₀ : ℕ, 0 < S₀ ∧
      ∀ s : ℕ, S₀ ≤ s →
        ∀ σ : ℕ → ℤ, IsSigned σ → σ 0 ≠ 0 →
          1 ≤ |(h : ℝ) + signedValue β (s : ℤ) σ| := by
  obtain ⟨S₀, hS₀⟩ :=
    pow_unbounded_of_one_lt
      ((9 / 8 : ℝ) * ((h : ℝ) + 1))
      (by norm_num : (1 : ℝ) < 10)
  have hS₀pos : 0 < S₀ := by
    by_contra hnot
    have hzero : S₀ = 0 := by omega
    subst S₀
    rw [pow_zero] at hS₀
    have hhR : (2 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh
    nlinarith
  have hpow10 : (10 : ℝ) ^ S₀ ≤ β ^ S₀ := by
    gcongr
  have hβone : 1 ≤ β := by linarith
  refine ⟨S₀, hS₀pos, ?_⟩
  intro s hs σ hσ htop
  have hpowβ : β ^ S₀ ≤ β ^ s := by
    gcongr
  have hlarge :
      (9 / 8 : ℝ) * ((h : ℝ) + 1) ≤ β ^ s :=
    (le_of_lt hS₀).trans (hpow10.trans hpowβ)
  have hthreshold :
      (h : ℝ) + 1 ≤ (8 / 9 : ℝ) * β ^ s := by
    nlinarith
  have hdom := signedValue_top_dominance β (s : ℤ) σ hβ hσ htop
  have hdom' :
      (8 / 9 : ℝ) * β ^ s ≤ |signedValue β (s : ℤ) σ| := by
    simpa only [zpow_natCast] using hdom
  have htriangle :
      |signedValue β (s : ℤ) σ| ≤
        |(h : ℝ) + signedValue β (s : ℤ) σ| + (h : ℝ) := by
    calc
      |signedValue β (s : ℤ) σ| =
          |((h : ℝ) + signedValue β (s : ℤ) σ) - (h : ℝ)| := by
            congr 1
            ring
      _ ≤ |(h : ℝ) + signedValue β (s : ℤ) σ| + |(h : ℝ)| :=
        abs_sub _ _
      _ = _ := by simp
  nlinarith [hdom', htriangle, hthreshold]

/-- Removing a zero leading digit shifts the upper exponent down by one
and reindexes the remaining signed sequence. -/
private theorem signedValue_shift_zero_head
    (β : ℝ) (s : ℕ) (σ : ℕ → ℤ)
    (hβ : 10 < β) (hσ : IsSigned σ) (hzero : σ 0 = 0) :
    signedValue β (s : ℤ) σ =
      signedValue β ((s : ℤ) - 1) (fun j => σ (j + 1)) := by
  have hsplit :
      signedValue β (s : ℤ) σ =
        (∑ j ∈ Finset.range 1, signedTerm β (s : ℤ) σ j) +
          ∑' j : ℕ, signedTerm β (s : ℤ) σ (j + 1) := by
    dsimp [signedValue]
    exact (signedTerm_summable β (s : ℤ) σ hβ hσ).sum_add_tsum_nat_add 1 |>.symm
  have hfirst :
      (∑ j ∈ Finset.range 1, signedTerm β (s : ℤ) σ j) = 0 := by
    simp [signedTerm, hzero]
  have htail :
      (∑' j : ℕ, signedTerm β (s : ℤ) σ (j + 1)) =
        ∑' j : ℕ, signedTerm β ((s : ℤ) - 1)
          (fun k => σ (k + 1)) j := by
    apply tsum_congr
    intro j
    simp only [signedTerm]
    have he :
        (s : ℤ) - ((j + 1 : ℕ) : ℤ) =
          ((s : ℤ) - 1) - (j : ℤ) := by
      push_cast
      omega
    rw [he]
  calc
    signedValue β (s : ℤ) σ =
        (∑ j ∈ Finset.range 1, signedTerm β (s : ℤ) σ j) +
          ∑' j : ℕ, signedTerm β (s : ℤ) σ (j + 1) := hsplit
    _ = ∑' j : ℕ, signedTerm β (s : ℤ) σ (j + 1) := by
      rw [hfirst, zero_add]
    _ = signedValue β ((s : ℤ) - 1) (fun j => σ (j + 1)) := by
      rw [htail]
      rfl

/-- Finite positive-top separation, together with the deterministic
large-top and nonpositive-top bounds, implies full relative separation.
Leading zero digits are removed by shifting the signed sequence. -/
theorem relativeSeparation_of_finitePositiveTopGap
    (β : ℝ) (hβ : 10 < β)
    (hgap : FinitePositiveTopGap β) :
    RelativeSeparation β := by
  intro h hh
  obtain ⟨Slarge, _hSlarge, hlarge⟩ :=
    signedValue_large_top_distance_uniform β h hβ hh
  obtain ⟨δ, hδ, hfinite⟩ := hgap h hh Slarge
  refine ⟨min δ (8 / 9), lt_min hδ (by norm_num), ?_⟩
  intro s σ hσ
  have hnat :
      ∀ n : ℕ, ∀ τ : ℕ → ℤ, IsSigned τ →
        min δ (8 / 9) ≤ |(h : ℝ) + signedValue β (n : ℤ) τ| := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro τ hτ
      by_cases hnzero : n = 0
      · subst n
        exact (min_le_right _ _).trans
          (signedValue_nonpos_distance β 0 τ h hβ hτ hh (by omega))
      · have hnpos : 1 ≤ n := by omega
        by_cases hsmall : n < Slarge
        · exact (min_le_left _ _).trans
            (hfinite n hnpos hsmall τ hτ)
        · by_cases hzero : τ 0 = 0
          · have hτ' : IsSigned (fun j => τ (j + 1)) := fun j => hτ (j + 1)
            have hshift := signedValue_shift_zero_head β n τ hβ hτ hzero
            have hcast : (n : ℤ) - 1 = ((n - 1 : ℕ) : ℤ) := by omega
            rw [hcast] at hshift
            rw [hshift]
            exact ih (n - 1) (by omega) (fun j => τ (j + 1)) hτ'
          · have hbig : Slarge ≤ n := le_of_not_gt hsmall
            have hdom := hlarge n hbig τ hτ hzero
            exact (min_le_right _ _).trans
              ((by norm_num : (8 / 9 : ℝ) ≤ 1).trans hdom)
  cases s with
  | ofNat n =>
      exact hnat n σ hσ
  | negSucc n =>
      exact (min_le_right _ _).trans
        (signedValue_nonpos_distance β (Int.negSucc n) σ h hβ hσ hh (by omega))

/-- An almost-everywhere finite-top estimate on the interval implies
the metric relative-separation property. -/
theorem metric_relative_separation_of_ae_finitePositiveTopGap
    (hgood : ∀ᵐ β ∂(volume.restrict G),
      β ∈ G ∧ FinitePositiveTopGap β) :
    MetricRelativeSeparation := by
  filter_upwards [hgood] with β hβ
  rcases hβ.1 with ⟨hlo, _hhi⟩
  exact relativeSeparation_of_finitePositiveTopGap β hlo hβ.2

end Wall1949
end Agafonov

#print axioms Agafonov.Wall1949.relativeSeparation_of_finitePositiveTopGap
#print axioms Agafonov.Wall1949.metric_relative_separation_of_ae_finitePositiveTopGap
