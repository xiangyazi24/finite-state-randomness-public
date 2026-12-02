import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Signed expansions in Wall's 1949 A2 estimate

This file proves the deterministic estimates for signed expansions
used in the higher-harmonic part of the Wall 1949 argument.
-/

namespace Agafonov
namespace Wall1949

open scoped BigOperators

/-- The allowed signed digit sequences. -/
def IsSigned (σ : ℕ → ℤ) : Prop :=
  ∀ j, σ j = -1 ∨ σ j = 0 ∨ σ j = 1

/-- One term of a signed expansion, with an integer exponent. -/
noncomputable def signedTerm (β : ℝ) (s : ℤ) (σ : ℕ → ℤ) (j : ℕ) : ℝ :=
  (σ j : ℝ) * β ^ (s - (j : ℤ))

/-- The signed expansion truncated after digit L. -/
noncomputable def signedSum (β : ℝ) (s : ℤ) (σ : ℕ → ℤ) (L : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (L + 1), signedTerm β s σ j

/-- The infinite signed expansion. -/
noncomputable def signedValue (β : ℝ) (s : ℤ) (σ : ℕ → ℤ) : ℝ :=
  ∑' j : ℕ, signedTerm β s σ j

private theorem zpow_sub_nat_eq_geometric
    (β : ℝ) (s : ℤ) (j : ℕ) (hβ : β ≠ 0) :
    β ^ (s - (j : ℤ)) = β ^ s * (β⁻¹) ^ j := by
  rw [sub_eq_add_neg, zpow_add₀ hβ, zpow_neg, zpow_natCast, ← inv_pow]

private theorem signedTerm_norm_le
    (β : ℝ) (s : ℤ) (σ : ℕ → ℤ)
    (hβ : 10 < β) (hσ : IsSigned σ) (j : ℕ) :
    ‖signedTerm β s σ j‖ ≤ β ^ s * (β⁻¹) ^ j := by
  have hβpos : 0 < β := by linarith
  have hcoef : |(σ j : ℝ)| ≤ 1 := by
    rcases hσ j with h | h | h <;> simp [h]
  have hp : 0 < β ^ (s - (j : ℤ)) := zpow_pos hβpos _
  calc
    ‖signedTerm β s σ j‖ =
        |(σ j : ℝ)| * β ^ (s - (j : ℤ)) := by
          rw [Real.norm_eq_abs, signedTerm, abs_mul, abs_of_pos hp]
    _ ≤ 1 * β ^ (s - (j : ℤ)) :=
      mul_le_mul_of_nonneg_right hcoef hp.le
    _ = β ^ s * (β⁻¹) ^ j := by
      rw [one_mul, zpow_sub_nat_eq_geometric β s j hβpos.ne']
      
/-- The signed series is absolutely summable whenever beta exceeds ten. -/
theorem signedTerm_summable
    (β : ℝ) (s : ℤ) (σ : ℕ → ℤ)
    (hβ : 10 < β) (hσ : IsSigned σ) :
    Summable (fun j : ℕ => signedTerm β s σ j) := by
  have hβpos : 0 < β := by linarith
  have hq0 : 0 ≤ β⁻¹ := inv_nonneg.mpr hβpos.le
  have hq1 : β⁻¹ < 1 := by
    rw [inv_eq_one_div]
    exact (div_lt_iff₀ hβpos).2 (by linarith)
  have hg : Summable (fun j : ℕ => β ^ s * (β⁻¹) ^ j) :=
    (summable_geometric_of_lt_one hq0 hq1).mul_left (β ^ s)
  exact hg.of_norm_bounded (fun j => signedTerm_norm_le β s σ hβ hσ j)

/-- The partial sums converge to the infinite signed value. -/
theorem signedTerm_hasSum
    (β : ℝ) (s : ℤ) (σ : ℕ → ℤ)
    (hβ : 10 < β) (hσ : IsSigned σ) :
    HasSum (fun j : ℕ => signedTerm β s σ j) (signedValue β s σ) :=
  (signedTerm_summable β s σ hβ hσ).hasSum

/-- The absolute value of the infinite signed expansion is bounded
by the corresponding geometric series. -/
theorem signedValue_norm_le
    (β : ℝ) (s : ℤ) (σ : ℕ → ℤ)
    (hβ : 10 < β) (hσ : IsSigned σ) :
    ‖signedValue β s σ‖ ≤
      β ^ s * (1 - β⁻¹)⁻¹ := by
  have hβpos : 0 < β := by linarith
  have hq0 : 0 ≤ β⁻¹ := inv_nonneg.mpr hβpos.le
  have hq1 : β⁻¹ < 1 := by
    rw [inv_eq_one_div]
    exact (div_lt_iff₀ hβpos).2 (by linarith)
  have hs := signedTerm_summable β s σ hβ hσ
  have hgeo : Summable (fun j : ℕ => β ^ s * (β⁻¹) ^ j) :=
    (summable_geometric_of_lt_one hq0 hq1).mul_left (β ^ s)
  have hbound (j : ℕ) :
      ‖signedTerm β s σ j‖ ≤ β ^ s * (β⁻¹) ^ j :=
    signedTerm_norm_le β s σ hβ hσ j
  have hnorm : Summable (fun j : ℕ => ‖signedTerm β s σ j‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hbound hgeo
  calc
    ‖signedValue β s σ‖ ≤
        ∑' j : ℕ, ‖signedTerm β s σ j‖ :=
      norm_tsum_le_tsum_norm hnorm
    _ ≤ ∑' j : ℕ, β ^ s * (β⁻¹) ^ j :=
      Summable.tsum_le_tsum hbound hnorm hgeo
    _ = β ^ s * (1 - β⁻¹)⁻¹ := by
      rw [tsum_mul_left, tsum_geometric_of_lt_one hq0 hq1]

/-- The tail after digit L has the exact geometric majorant.
In particular, the tail is beta^(s-L)/(beta-1), not
beta^(s-L-1)/(beta-1). -/
theorem signedValue_tail_bound
    (β : ℝ) (s : ℤ) (σ : ℕ → ℤ) (L : ℕ)
    (hβ : 10 < β) (hσ : IsSigned σ) :
    ‖signedValue β s σ - signedSum β s σ L‖ ≤
      β ^ s * (β⁻¹) ^ (L + 1) * (1 - β⁻¹)⁻¹ := by
  have hβpos : 0 < β := by linarith
  have hq0 : 0 ≤ β⁻¹ := inv_nonneg.mpr hβpos.le
  have hq1 : β⁻¹ < 1 := by
    rw [inv_eq_one_div]
    exact (div_lt_iff₀ hβpos).2 (by linarith)
  have hs := signedTerm_summable β s σ hβ hσ
  have hgeoTail :
      Summable (fun j : ℕ => β ^ s * (β⁻¹) ^ (j + (L + 1))) := by
    simpa [pow_add, mul_assoc, mul_comm, mul_left_comm] using
      (summable_geometric_of_lt_one hq0 hq1).mul_left
        (β ^ s * (β⁻¹) ^ (L + 1))
  have hcomp (j : ℕ) :
      ‖signedTerm β s σ (j + (L + 1))‖ ≤
        β ^ s * (β⁻¹) ^ (j + (L + 1)) :=
    signedTerm_norm_le β s σ hβ hσ (j + (L + 1))
  have hnormTail :
      Summable (fun j : ℕ =>
        ‖signedTerm β s σ (j + (L + 1))‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hcomp hgeoTail
  have hdecomp :
      signedValue β s σ =
        signedSum β s σ L +
          ∑' j : ℕ, signedTerm β s σ (j + (L + 1)) := by
    dsimp [signedValue, signedSum]
    exact (hs.sum_add_tsum_nat_add (L + 1)).symm
  have heq :
      signedValue β s σ - signedSum β s σ L =
        ∑' j : ℕ, signedTerm β s σ (j + (L + 1)) := by
    rw [hdecomp]
    ring
  have hEval :
      (∑' j : ℕ, β ^ s * (β⁻¹) ^ (j + (L + 1))) =
        β ^ s * (β⁻¹) ^ (L + 1) * (1 - β⁻¹)⁻¹ := by
    calc
      _ = ∑' j : ℕ,
          (β ^ s * (β⁻¹) ^ (L + 1)) * (β⁻¹) ^ j := by
            apply tsum_congr
            intro j
            rw [pow_add]
            ring
      _ = β ^ s * (β⁻¹) ^ (L + 1) *
          ∑' j : ℕ, (β⁻¹) ^ j := by
            rw [tsum_mul_left]
      _ = _ := by rw [tsum_geometric_of_lt_one hq0 hq1]
  calc
    ‖signedValue β s σ - signedSum β s σ L‖ =
        ‖∑' j : ℕ, signedTerm β s σ (j + (L + 1))‖ := by rw [heq]
    _ ≤ ∑' j : ℕ, ‖signedTerm β s σ (j + (L + 1))‖ :=
      norm_tsum_le_tsum_norm hnormTail
    _ ≤ ∑' j : ℕ, β ^ s * (β⁻¹) ^ (j + (L + 1)) :=
      Summable.tsum_le_tsum hcomp hnormTail hgeoTail
    _ = β ^ s * (β⁻¹) ^ (L + 1) * (1 - β⁻¹)⁻¹ := hEval

/-- A nonzero leading digit dominates all lower signed digits. -/
theorem signedValue_top_dominance
    (β : ℝ) (s : ℤ) (σ : ℕ → ℤ)
    (hβ : 10 < β) (hσ : IsSigned σ) (hTop : σ 0 ≠ 0) :
    (8 / 9 : ℝ) * β ^ s ≤ |signedValue β s σ| := by
  have hβpos : 0 < β := by linarith
  have hTop' : σ 0 = -1 ∨ σ 0 = 1 := by
    rcases hσ 0 with hneg | hzero | hpos
    · exact Or.inl hneg
    · exact (hTop hzero).elim
    · exact Or.inr hpos
  have hsum0 : signedSum β s σ 0 = (σ 0 : ℝ) * β ^ s := by
    simp [signedSum, signedTerm]
  have hsumNorm : ‖signedSum β s σ 0‖ = β ^ s := by
    rw [hsum0]
    rcases hTop' with h1 | h1 <;>
      simp [h1, Real.norm_eq_abs, abs_of_pos hβpos]
  have htriangle :
      β ^ s ≤ |signedValue β s σ| +
        ‖signedValue β s σ - signedSum β s σ 0‖ := by
    calc
      β ^ s = ‖signedSum β s σ 0‖ := hsumNorm.symm
      _ ≤ ‖signedValue β s σ‖ +
          ‖signedValue β s σ - signedSum β s σ 0‖ := by
        calc
          ‖signedSum β s σ 0‖ =
              ‖signedValue β s σ -
                (signedValue β s σ - signedSum β s σ 0)‖ := by
                  congr 1
                  ring
          _ ≤ _ := norm_sub_le _ _
      _ = |signedValue β s σ| +
          ‖signedValue β s σ - signedSum β s σ 0‖ := by
        rw [Real.norm_eq_abs]
  have htail0 :
      ‖signedValue β s σ - signedSum β s σ 0‖ ≤
        β ^ s / (β - 1) := by
    have h := signedValue_tail_bound β s σ 0 hβ hσ
    have heq :
        β ^ s * (β⁻¹) ^ (0 + 1) * (1 - β⁻¹)⁻¹ =
          β ^ s / (β - 1) := by
      have hb1 : β - 1 ≠ 0 := (sub_pos.mpr (by linarith : 1 < β)).ne'
      rw [eq_div_iff hb1]
      have hinv : (1 - β⁻¹) * β = β - 1 := by
        rw [sub_mul, inv_mul_cancel₀ hβpos.ne', one_mul]
      have hne : (1 - β⁻¹) ≠ 0 := by
        intro h0
        rw [h0, zero_mul] at hinv
        exact hb1 hinv.symm
      calc β ^ s * (β⁻¹) ^ (0 + 1) * (1 - β⁻¹)⁻¹ * (β - 1)
          = β ^ s * β⁻¹ * (1 - β⁻¹)⁻¹ * ((1 - β⁻¹) * β) := by
            rw [hinv]
            simp
        _ = β ^ s * (β⁻¹ * β) * ((1 - β⁻¹)⁻¹ * (1 - β⁻¹)) := by ring
        _ = β ^ s := by
            rw [inv_mul_cancel₀ hβpos.ne', inv_mul_cancel₀ hne]
            ring
    simp only [Nat.zero_add, pow_one] at h
    rw [show β ^ s * β⁻¹ * (1 - β⁻¹)⁻¹ = β ^ s / (β - 1) from by
      simpa only [Nat.zero_add, pow_one] using heq] at h
    exact h
  have hden : 0 < β - 1 := by linarith
  have hfrac : 1 / (β - 1) ≤ (1 / 9 : ℝ) := by
    apply (div_le_iff₀ hden).2
    nlinarith
  have hcoef : (8 / 9 : ℝ) ≤ 1 - 1 / (β - 1) := by
    linarith
  have hpow : 0 ≤ β ^ s := (zpow_pos hβpos s).le
  have hmul :
      (8 / 9 : ℝ) * β ^ s ≤ β ^ s - β ^ s / (β - 1) := by
    calc
      (8 / 9 : ℝ) * β ^ s ≤
          β ^ s * (1 - 1 / (β - 1)) := by
        have := mul_le_mul_of_nonneg_left hcoef hpow
        linarith
      _ = β ^ s - β ^ s / (β - 1) := by ring
  nlinarith [htriangle, htail0, hmul]

private theorem zpow_le_one_of_nonpos
    (β : ℝ) (hβ : 1 ≤ β) (s : ℤ) (hs : s ≤ 0) :
    β ^ s ≤ 1 :=
  zpow_le_one_of_nonpos₀ hβ hs

/-- If the top exponent is nonpositive, the entire signed value is
bounded by the sum of the negative geometric tail. -/
theorem signedValue_nonpos_abs_bound
    (β : ℝ) (s : ℤ) (σ : ℕ → ℤ)
    (hβ : 10 < β) (hσ : IsSigned σ) (hs : s ≤ 0) :
    |signedValue β s σ| ≤ β / (β - 1) := by
  have hβpos : 0 < β := by linarith
  have hβone : 1 ≤ β := by linarith
  have hq0 : 0 ≤ β⁻¹ := inv_nonneg.mpr hβpos.le
  have hq1 : β⁻¹ < 1 := by
    rw [inv_eq_one_div]
    exact (div_lt_iff₀ hβpos).2 (by linarith)
  have hpow : β ^ s ≤ 1 :=
    zpow_le_one_of_nonpos β hβone s hs
  have hfactor : (1 - β⁻¹)⁻¹ = β / (β - 1) := by
    have hb1 : β - 1 ≠ 0 := (sub_pos.mpr (by linarith : 1 < β)).ne'
    field_simp [ne_of_gt hβpos, hb1]
  have hnorm := signedValue_norm_le β s σ hβ hσ
  calc
    |signedValue β s σ| = ‖signedValue β s σ‖ := (Real.norm_eq_abs _).symm
    _ ≤ β ^ s * (1 - β⁻¹)⁻¹ := hnorm
    _ ≤ 1 * (1 - β⁻¹)⁻¹ :=
      mul_le_mul_of_nonneg_right hpow
        (inv_nonneg.mpr (sub_nonneg.mpr hq1.le))
    _ = β / (β - 1) := by rw [hfactor]; ring

/-- For a nonpositive top exponent, the distance from every integer
h at least two is uniformly bounded below by eight ninths. -/
theorem signedValue_nonpos_distance
    (β : ℝ) (s : ℤ) (σ : ℕ → ℤ) (h : ℕ)
    (hβ : 10 < β) (hσ : IsSigned σ)
    (hh : 2 ≤ h) (hs : s ≤ 0) :
    (8 / 9 : ℝ) ≤ |(h : ℝ) + signedValue β s σ| := by
  have hval := signedValue_nonpos_abs_bound β s σ hβ hσ hs
  have hden : 0 < β - 1 := by linarith
  have hfrac : β / (β - 1) ≤ (10 / 9 : ℝ) := by
    apply (div_le_iff₀ hden).2
    nlinarith
  have htriangle :
      (h : ℝ) ≤ |(h : ℝ) + signedValue β s σ| +
        |signedValue β s σ| := by
    calc
      (h : ℝ) = |(h : ℝ)| := by simp
      _ = |((h : ℝ) + signedValue β s σ) -
            signedValue β s σ| := by congr 1; ring
      _ ≤ |(h : ℝ) + signedValue β s σ| +
            |signedValue β s σ| := abs_sub _ _
  have hhR : (2 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh
  nlinarith

/-- For each h, all sufficiently large positive actual top exponents
give distance at least one, uniformly over all signed digit streams.
The cutoff is chosen using the lower endpoint ten only. -/
theorem signedValue_large_top_distance
    (β : ℝ) (h : ℕ) (σ : ℕ → ℤ)
    (hβ : 10 < β) (hσ : IsSigned σ) (hh : 2 ≤ h)
    (hTop : σ 0 ≠ 0) :
    ∃ S0 : ℕ, ∀ s : ℕ, S0 ≤ s →
      1 ≤ |(h : ℝ) + signedValue β (s : ℤ) σ| := by
  obtain ⟨S0, hS0⟩ :=
    pow_unbounded_of_one_lt
      ((9 / 8 : ℝ) * ((h : ℝ) + 1))
      (by norm_num : (1 : ℝ) < 10)
  have hS0pos : 0 < S0 := by
    by_contra hz
    have hzero : S0 = 0 := by omega
    subst S0
    have hhR : (2 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh
    rw [pow_zero] at hS0
    nlinarith
  have hpow10 : (10 : ℝ) ^ S0 ≤ β ^ S0 := by
    gcongr
  have hβone : 1 ≤ β := by linarith
  refine ⟨S0, ?_⟩
  intro s hs
  have hspos : 1 ≤ s := by omega
  have hpowβ : β ^ S0 ≤ β ^ s := by
    gcongr
  have hlarge :
      (9 / 8 : ℝ) * ((h : ℝ) + 1) ≤ β ^ s :=
    (le_of_lt hS0).trans (hpow10.trans hpowβ)
  have hthreshold :
      (h : ℝ) + 1 ≤ (8 / 9 : ℝ) * β ^ s := by
    nlinarith
  have hdom := signedValue_top_dominance β (s : ℤ) σ hβ hσ hTop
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

/-- The finite truncation used in the derivative estimate of Wall's
A2 argument. -/
noncomputable def signedTruncationFunction
    (h s L : ℕ) (σ : ℕ → ℤ) (t : ℝ) : ℝ :=
  (h : ℝ) +
    ∑ j ∈ Finset.range (L + 1),
      (σ j : ℝ) * t ^ ((s : ℤ) - (j : ℤ))

/-- The derivative of a finite signed truncation is the termwise
integer-power derivative. -/
theorem deriv_signedTruncationFunction
    (h s L : ℕ) (σ : ℕ → ℤ) (t : ℝ) (ht : 10 < t) :
    deriv (signedTruncationFunction h s L σ) t =
      ∑ j ∈ Finset.range (L + 1),
        (σ j : ℝ) * ((s : ℝ) - (j : ℝ)) *
          t ^ ((s : ℤ) - (j : ℤ) - 1) := by
  have ht0 : t ≠ 0 := ne_of_gt (lt_trans (by norm_num) ht)
  have hsum :
      HasDerivAt
        (fun u : ℝ =>
          ∑ j ∈ Finset.range (L + 1),
            (σ j : ℝ) * u ^ ((s : ℤ) - (j : ℤ)))
        (∑ j ∈ Finset.range (L + 1),
          (σ j : ℝ) * ((s : ℝ) - (j : ℝ)) *
            t ^ ((s : ℤ) - (j : ℤ) - 1)) t := by
    have hterm : ∀ j ∈ Finset.range (L + 1),
        HasDerivAt (fun u : ℝ => (σ j : ℝ) * u ^ ((s : ℤ) - (j : ℤ)))
          ((σ j : ℝ) * ((s : ℝ) - (j : ℝ)) *
            t ^ ((s : ℤ) - (j : ℤ) - 1)) t := by
      intro j hj
      have h1 := HasDerivAt.const_mul (σ j : ℝ)
        (hasDerivAt_zpow ((s : ℤ) - (j : ℤ)) t (Or.inl ht0))
      exact h1.congr_deriv (by push_cast; ring)
    exact HasDerivAt.fun_sum hterm
  have hconst : HasDerivAt (fun _ : ℝ => (h : ℝ)) 0 t :=
    hasDerivAt_const t (h : ℝ)
  have hfun : HasDerivAt (signedTruncationFunction h s L σ)
      (0 + ∑ j ∈ Finset.range (L + 1),
        (σ j : ℝ) * ((s : ℝ) - (j : ℝ)) *
          t ^ ((s : ℤ) - (j : ℤ) - 1)) t := by
    unfold signedTruncationFunction
    exact hconst.add hsum
  rw [hfun.deriv, zero_add]

end Wall1949
end Agafonov

#print axioms Agafonov.Wall1949.signedTerm_summable
#print axioms Agafonov.Wall1949.signedTerm_hasSum
#print axioms Agafonov.Wall1949.signedValue_norm_le
#print axioms Agafonov.Wall1949.signedValue_tail_bound
#print axioms Agafonov.Wall1949.signedValue_top_dominance
#print axioms Agafonov.Wall1949.signedValue_nonpos_abs_bound
#print axioms Agafonov.Wall1949.signedValue_nonpos_distance
#print axioms Agafonov.Wall1949.signedValue_large_top_distance
#print axioms Agafonov.Wall1949.deriv_signedTruncationFunction
