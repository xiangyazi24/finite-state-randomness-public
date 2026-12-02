import Agafonov.Wall1949.WallOVMetricStatements
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Finite signed polynomials in Wall’s integer-difference estimate

Finite signed truncations are identified with their convergent signed
expansions when the digits vanish above the truncation.  Their leading
digit gives the two-sided size estimate used in the metric argument.
-/

namespace Agafonov
namespace Wall1949

open MeasureTheory
open scoped BigOperators

private theorem signedValue_eq_signedSum_of_zero_tail
    (β : ℝ) (s L : ℕ) (σ : ℕ → ℤ)
    (hβ : 10 < β) (hσ : IsSigned σ)
    (hzero : ∀ j, L < j → σ j = 0) :
    signedValue β (s : ℤ) σ = signedSum β (s : ℤ) σ L := by
  have hs := signedTerm_summable β (s : ℤ) σ hβ hσ
  have htailFun :
      (fun j : ℕ => signedTerm β (s : ℤ) σ (j + (L + 1))) = 0 := by
    funext j
    simp [signedTerm, hzero (j + (L + 1)) (by omega)]
  have hdecomp :
      signedValue β (s : ℤ) σ =
        signedSum β (s : ℤ) σ L +
          ∑' j : ℕ, signedTerm β (s : ℤ) σ (j + (L + 1)) := by
    dsimp [signedValue, signedSum]
    exact (hs.sum_add_tsum_nat_add (L + 1)).symm
  calc
    signedValue β (s : ℤ) σ =
        signedSum β (s : ℤ) σ L +
          ∑' j : ℕ, signedTerm β (s : ℤ) σ (j + (L + 1)) := hdecomp
    _ = signedSum β (s : ℤ) σ L := by
      rw [show (fun j : ℕ =>
        signedTerm β (s : ℤ) σ (j + (L + 1))) = 0 from htailFun]
      change signedSum β (s : ℤ) σ L + (∑' _j : ℕ, (0 : ℝ)) = _
      rw [tsum_zero, add_zero]

private theorem signedValue_eq_truncationFunction_of_zero_tail
    (β : ℝ) (s L : ℕ) (σ : ℕ → ℤ)
    (hβ : 10 < β) (hσ : IsSigned σ)
    (hzero : ∀ j, L < j → σ j = 0) :
    signedValue β (s : ℤ) σ =
      signedTruncationFunction 0 s L σ β := by
  rw [signedValue_eq_signedSum_of_zero_tail β s L σ hβ hσ hzero]
  simp [signedSum, signedTerm, signedTruncationFunction]

/-- The derivative formula for a signed truncation with no constant term.
Wall (1949), integer-difference metric estimate. -/
theorem finiteSignedTruncation_derivative
    (J : ℕ) (σ : ℕ → ℤ) (t : ℝ)
    (hJ : 0 < J) (ht : 10 < t) :
    deriv (signedTruncationFunction 0 J (J - 1) σ) t =
      ∑ j ∈ Finset.range J,
        (σ j : ℝ) * ((J : ℝ) - (j : ℝ)) *
          t ^ ((J : ℤ) - (j : ℤ) - 1) := by
  simpa only [Nat.sub_add_cancel (by omega : 1 ≤ J)] using
    deriv_signedTruncationFunction 0 J (J - 1) σ t ht

/-- A finite signed truncation with a nonzero leading digit has size
comparable to its leading power on the interval (10, 11).
Wall (1949), integer-difference metric estimate. -/
theorem finiteSignedTruncation_top_bounds
    (β : ℝ) (J : ℕ) (σ : ℕ → ℤ)
    (hβ : 10 < β) (hJ : 0 < J)
    (hσ : IsSigned σ) (htop : σ 0 ≠ 0)
    (hzero : ∀ j, J ≤ j → σ j = 0) :
    (8 / 9 : ℝ) * β ^ J ≤
        |signedTruncationFunction 0 J (J - 1) σ β| ∧
      |signedTruncationFunction 0 J (J - 1) σ β| ≤
        (10 / 9 : ℝ) * β ^ J := by
  have hzero' : ∀ j, J - 1 < j → σ j = 0 := by
    intro j hj
    exact hzero j (by omega)
  have hEq :
      signedValue β (J : ℤ) σ =
        signedTruncationFunction 0 J (J - 1) σ β :=
    signedValue_eq_truncationFunction_of_zero_tail
      β J (J - 1) σ hβ hσ hzero'
  have hlow := signedValue_top_dominance β (J : ℤ) σ hβ hσ htop
  rw [hEq] at hlow
  have hlow' :
      (8 / 9 : ℝ) * β ^ J ≤
        |signedTruncationFunction 0 J (J - 1) σ β| := by
    simpa only [zpow_natCast] using hlow
  have hnorm := signedValue_norm_le β (J : ℤ) σ hβ hσ
  have hβpos : 0 < β := by linarith
  have hinv : β⁻¹ ≤ (1 / 10 : ℝ) := by
    calc
      β⁻¹ ≤ (10 : ℝ)⁻¹ :=
        (inv_le_inv₀ hβpos (by norm_num : (0 : ℝ) < 10)).2 (by linarith)
      _ = 1 / 10 := by norm_num
  have hden : (9 / 10 : ℝ) ≤ 1 - β⁻¹ := by
    linarith
  have hfactor : (1 - β⁻¹)⁻¹ ≤ (10 / 9 : ℝ) := by
    calc
      (1 - β⁻¹)⁻¹ ≤ (9 / 10 : ℝ)⁻¹ :=
        (inv_le_inv₀ (by linarith : 0 < 1 - β⁻¹)
          (by norm_num : (0 : ℝ) < 9 / 10)).2 hden
      _ = 10 / 9 := by norm_num
  have hpow : 0 ≤ β ^ (J : ℤ) := (zpow_pos hβpos _).le
  have hhigh :
      |signedTruncationFunction 0 J (J - 1) σ β| ≤
        (10 / 9 : ℝ) * β ^ J := by
    calc
      |signedTruncationFunction 0 J (J - 1) σ β| =
          ‖signedValue β (J : ℤ) σ‖ := by
            rw [← hEq, Real.norm_eq_abs]
      _ ≤ β ^ (J : ℤ) * (1 - β⁻¹)⁻¹ := hnorm
      _ ≤ β ^ (J : ℤ) * (10 / 9 : ℝ) :=
        mul_le_mul_of_nonneg_left hfactor hpow
      _ = (10 / 9 : ℝ) * β ^ J := by
        rw [zpow_natCast]
        ring
  exact ⟨hlow', hhigh⟩

end Wall1949
end Agafonov

#print axioms Agafonov.Wall1949.finiteSignedTruncation_derivative
#print axioms Agafonov.Wall1949.finiteSignedTruncation_top_bounds
