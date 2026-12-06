module
public import Agafonov.Algthermo.Heads.FlagGridUniform
public import Agafonov.Algthermo.Heads.FlagDensityWindows
public import Agafonov.Algthermo.Heads.FlagPhaseContacts
@[expose] public section

/-!
# Summable simultaneous lag bounds on the flagged source

The dyadic copy phases of *Selection-based multi-head Kamae–Weiss*
(§3.7.2) use polynomial backward windows and lag bands. The
number of candidate intervals grows exponentially in the phase
index, while the chosen residue-tail exponent dominates it.
-/

namespace Agafonov.Algthermo.Heads

open Algthermo Filter MeasureTheory Topology
open scoped BigOperators ENNReal Classical

noncomputable section

/-- Width of the short flag density windows. -/
def flagDensityWidth (j : ℕ) : ℕ := 192*(j+1)

/-- Number of preceding set flags defining the anchor of a source interval. -/
def flagLagRank (j : ℕ) : ℕ := 2*(j+1)^6+2

/-- Backward window length that contains the anchor on the short-density event. -/
def flagLagWindow (j : ℕ) : ℕ := 4*flagLagRank j+flagDensityWidth j

/-- Half-width for comparing a trailer with the anchor's physical delay. -/
def flagLagWidth (j : ℕ) : ℕ := 10*(j+7)^2+2*flagDensityWidth j+10

/-- The backward window grows at most as the sixth power of the phase. -/
theorem flagLagWindow_upper (j : ℕ) : flagLagWindow j ≤ 208*(j+1)^6 := by
  have h₁ : j+1 ≤ (j+1)^6 := by
    simpa only [pow_one] using
      (Nat.pow_le_pow_right (show 0 < j+1 by omega) (by decide : 1 ≤ 6))
  have h₂ : 1 ≤ (j+1)^6 := by
    have hpos : 0 < (j+1)^6 := by positivity
    omega
  unfold flagLagWindow flagLagRank flagDensityWidth
  omega

private theorem poly_div_dyadic_zero (p : ℕ) :
    Tendsto (fun j : ℕ => ((j : ℝ)+1)^p/(2 : ℝ)^j) atTop (𝓝 0) := by
  have hs : Summable (fun j : ℕ => (j : ℝ)^p*((1/2 : ℝ)^j)) :=
    summable_pow_mul_geometric_of_norm_lt_one p (by norm_num [Real.norm_eq_abs])
  have h := (summable_nat_add_iff (f := fun j : ℕ => (j : ℝ)^p*((1/2 : ℝ)^j)) 1).mpr hs
  have ht := h.tendsto_atTop_zero.const_mul 2
  convert ht using 1
  · funext j
    rw [Nat.cast_add,Nat.cast_one,pow_succ,div_eq_mul_inv,← inv_pow]
    ring
  · ring

private theorem flagLagWindow_eventually_small :
    ∀ᶠ j : ℕ in atTop, flagLagWindow j ≤ 2^j-1 := by
  filter_upwards [(tendsto_order.1 (poly_div_dyadic_zero 6)).2 (1/416) (by norm_num),
    eventually_ge_atTop (1 : ℕ)] with j hj hj₁
  have ha := (div_lt_iff₀ (by positivity : 0 < (2 : ℝ)^j)).mp hj
  have hW := flagLagWindow_upper j
  have hW' : (flagLagWindow j : ℝ) ≤ 208*((j : ℝ)+1)^6 := by exact_mod_cast hW
  have hpow : (1 : ℝ) ≤ (2 : ℝ)^j := one_le_pow₀ (by norm_num)
  have hreal : (flagLagWindow j : ℝ) < (2 : ℝ)^j := by linarith only [ha,hW',hpow]
  have hn : flagLagWindow j < (2 : ℕ)^j := by exact_mod_cast hreal
  omega

private theorem probability_polynomial_factor (j : ℕ) :
    (((2^(j+6) : ℕ)+1 : ℕ) : ℝ)^2 * (((2*flagLagWindow j+1 : ℕ) : ℝ)) *
      (flagLagWindow j : ℝ) * (2 : ℝ)^(-(30*((j : ℝ)+1))) ≤
      (65^2*417*208 : ℝ)*((j : ℝ)+1)^12*((1/2 : ℝ)^j) := by
  let A := ((j : ℝ)+1)^6
  let E := (2 : ℝ)^j
  have hA : 1 ≤ A := one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) j])
  have hE : 1 ≤ E := one_le_pow₀ (by norm_num)
  have hW : (flagLagWindow j : ℝ) ≤ 208*A := by
    dsimp only [A]
    exact_mod_cast flagLagWindow_upper j
  have hB : (((2^(j+6) : ℕ)+1 : ℕ) : ℝ) ≤ 65*E := by
    push_cast
    rw [pow_add]
    norm_num
    linarith only [hE]
  have hZ : (↑(2*flagLagWindow j+1 : ℕ) : ℝ) ≤ 417*A := by
    push_cast
    linarith only [hW,hA]
  have htail : (2 : ℝ)^(-(30*((j : ℝ)+1))) ≤ ((1/2 : ℝ)^j)^3 := by
    rw [← pow_mul,show (1/2 : ℝ) = 2⁻¹ by norm_num,inv_pow,
      ← Real.rpow_natCast,← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    push_cast
    linarith
  calc
    _ ≤ (65*E)^2*(417*A)*(208*A)*((1/2 : ℝ)^j)^3 := by gcongr
    _ = _ := by
      dsimp [A,E]
      rw [show (1/2 : ℝ) = (2 : ℝ)⁻¹ by norm_num,inv_pow]
      have hx : (2 : ℝ)^j ≠ 0 := by positivity
      field_simp

private theorem flagScale_summable :
    (∑' j : ℕ, (((2^(j+6) : ℕ)+1 : ℕ) : ℝ≥0∞)^2 *
      ((2*flagLagWindow j+1 : ℕ) : ℝ≥0∞) * (flagLagWindow j : ℝ≥0∞) *
      ENNReal.ofReal ((2 : ℝ)^(-(30*((j : ℝ)+1))))) ≠ ∞ := by
  have hb : Summable (fun j : ℕ =>
      (65^2*417*208 : ℝ)*((j : ℝ)+1)^12*((1/2 : ℝ)^j)) := by
    have hs : Summable (fun j : ℕ => (j : ℝ)^12*((1/2 : ℝ)^j)) :=
      summable_pow_mul_geometric_of_norm_lt_one 12 (by norm_num [Real.norm_eq_abs])
    have h := (summable_nat_add_iff (f := fun j : ℕ => (j : ℝ)^12*((1/2 : ℝ)^j)) 1).mpr hs
    exact (h.mul_left (2*(65^2*417*208 : ℝ))).congr (fun j => by
      rw [Nat.cast_add,Nat.cast_one,pow_succ]
      ring)
  apply ne_top_of_le_ne_top hb.tsum_ofReal_ne_top
  apply tsum_le_tsum
  intro j
  have h := ENNReal.ofReal_le_ofReal (probability_polynomial_factor j)
  rwa [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_pow (by positivity),
    ENNReal.ofReal_natCast,ENNReal.ofReal_natCast,ENNReal.ofReal_natCast] at h

/-- The complete collection of short density and local lag counts
holds on the same flagged source almost surely at all late scales. -/
theorem flagScales_ae :
    ∀ᵐ x ∂(fairRootLaw FlagCopyRoots), ∀ᶠ j : ℕ in atTop,
      flagLagWindow j ≤ 2^j-1 ∧
      (∀ a, a+flagDensityWidth j ≤ 2^(j+6) → flagDensityWidth j ≤
        4*(retained (fun v => copyFlags x v = 1) (a+flagDensityWidth j)-
           retained (fun v => copyFlags x v = 1) a)) ∧
      ∀ a L z, a+L ≤ 2^(j+6) → z ≤ 2*flagLagWindow j → flagLagWindow j ≤ flagBlockStart a →
        (((Finset.Ico a (a+L)).filter (fun b =>
          backwardFlagBand (copyFlags x) (flagBlockStart b) (flagLagRank j)
            (flagLagWindow j) z (4*flagLagWidth j))).card : ℝ) ≤
          2*((4*flagLagWidth j : ℕ) / Real.sqrt (flagLagRank j : ℝ))*(L : ℝ) +
            (flagLagWindow j : ℝ)*(30*((j : ℝ)+1)) := by
  have hinj : Function.Injective (Sum.inl : ℕ → FlagCopyRoots) := fun _ _ h => Sum.inl.inj h
  have hd := fairFlags_ae_short_density (Sum.inl : ℕ → FlagCopyRoots) hinj 6
  have hg := flagGrid_ae_uniform (Sum.inl : ℕ → FlagCopyRoots) hinj flagBlockStart
    flagBlockStart_strictMono (fun j => 2^(j+6)) (fun j => 2*flagLagWindow j)
    flagLagWindow flagLagRank (fun j => 4*flagLagWidth j) (by intro j; unfold flagLagWindow flagDensityWidth; positivity)
    (by intro j; unfold flagLagRank; positivity) (fun j => 30*((j : ℝ)+1)) flagScale_summable
  filter_upwards [hd,hg] with x hdx hgx
  filter_upwards [flagLagWindow_eventually_small,hdx,hgx] with j h₁ h₂ h₃
  exact ⟨h₁,h₂,h₃⟩

end
end Agafonov.Algthermo.Heads
