module
public import Agafonov.Algthermo.Heads.SelectorGeometricScales
public import Agafonov.Algthermo.Heads.FairRootCylinders
public import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
@[expose] public section

/-!
# Summable exceptional events on geometric stages

The physical-stage tests of *Selection-based multi-head
Kamae–Weiss* (§3.14.15) have either a quadratic exponential tail
or a dyadic threshold tail, multiplied by a finite
configuration envelope. Initial stages can be omitted.
-/

namespace Agafonov.Algthermo.Heads

open Filter Topology MeasureTheory
open scoped ENNReal Classical

private theorem selectorEventually_ae_notMem (E : ℕ → Set (ℕ → Fin 2))
    (f : ℕ → ℝ) (hf : Summable f)
    (h : ∀ᶠ j in atTop, fairRootLaw ℕ (E j) ≤ ENNReal.ofReal (f j)) :
    ∀ᵐ raw ∂(fairRootLaw ℕ), ∀ᶠ j in atTop, raw ∉ E j := by
  obtain ⟨J,hJ⟩ := eventually_atTop.mp h
  let F (j : ℕ) := E (j+J)
  have H : Summable (fun j : ℕ => f (j+J)) := (summable_nat_add_iff J).mpr hf
  have hsum : (∑' j, fairRootLaw ℕ (F j)) ≠ ∞ := ne_top_of_le_ne_top H.tsum_ofReal_ne_top
    (tsum_le_tsum (fun j => hJ (j+J) (Nat.le_add_left _ _)))
  filter_upwards [ae_eventually_notMem (μ := fairRootLaw ℕ) hsum] with raw hraw
  obtain ⟨n,hn⟩ := eventually_atTop.mp hraw
  filter_upwards [eventually_ge_atTop (n+J)] with j hj
  have H := hn (j-J) (by omega)
  change raw ∉ E (j-J+J) at H
  rwa [Nat.sub_add_cancel (by omega)] at H

/-- Configuration envelopes with quadratic exponential tails
exclude the bad stages almost surely. -/
theorem selectorStage_expQuad_ae (b e : ℕ) (hb : 2 ≤ b) (γ : ℝ) (hγ : 0 < γ)
    (C : ℕ) (E : ℕ → Set (ℕ → Fin 2))
    (h : ∀ᶠ j in atTop, fairRootLaw ℕ (E j) ≤
      (C : ℝ≥0∞)*(selectorPhysicalStageRoot b j : ℝ≥0∞)^e*
        ENNReal.ofReal (Real.exp (-γ*((j : ℝ)+1)^2))) :
    ∀ᵐ raw ∂(fairRootLaw ℕ), ∀ᶠ j in atTop, raw ∉ E j := by
  apply selectorEventually_ae_notMem E
    (fun j => (C : ℝ)*((b : ℝ)^(e*(j+1))*Real.exp (-γ*((j : ℝ)+1)^2)))
    ((selectorStage_expQuad_summable b e (by omega) γ hγ).mul_left (C : ℝ))
  filter_upwards [h] with j hj
  apply hj.trans
  rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_natCast,ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_pow (by positivity),ENNReal.ofReal_natCast]
  unfold selectorPhysicalStageRoot
  push_cast
  rw [← pow_mul,mul_comm e (j+1),mul_assoc]

/-- The common dyadic threshold dominates any fixed configuration
envelope of the chosen exponent almost surely. -/
theorem selectorStage_threshold_ae (b e : ℕ) (hb : 2 ≤ b)
    (C : ℕ) (E : ℕ → Set (ℕ → Fin 2))
    (h : ∀ᶠ j in atTop, fairRootLaw ℕ (E j) ≤
      (C : ℝ≥0∞)*(selectorPhysicalStageRoot b j : ℝ≥0∞)^e*
        ENNReal.ofReal ((2 : ℝ)^(-selectorPhysicalStageExponent b e j))) :
    ∀ᵐ raw ∂(fairRootLaw ℕ), ∀ᶠ j in atTop, raw ∉ E j := by
  apply selectorEventually_ae_notMem E
    (fun j => (C : ℝ)*((b : ℝ)^(e*(j+1))*(2 : ℝ)^(-selectorPhysicalStageExponent b e j)))
    ((selectorStage_threshold_summable b e hb).mul_left (C : ℝ))
  filter_upwards [h] with j hj
  apply hj.trans
  rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_natCast,ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_pow (by positivity),ENNReal.ofReal_natCast]
  unfold selectorPhysicalStageRoot
  push_cast
  rw [← pow_mul,mul_comm e (j+1),mul_assoc]

/-- The three tails in the paired test can be combined before
the almost-sure argument. -/
theorem selectorStage_threeTails_ae (b e : ℕ) (hb : 2 ≤ b) (γ δ : ℝ)
    (hγ : 0 < γ) (hδ : 0 < δ) (C : ℕ) (E : ℕ → Set (ℕ → Fin 2))
    (h : ∀ᶠ j in atTop, fairRootLaw ℕ (E j) ≤
      (C : ℝ≥0∞)*(selectorPhysicalStageRoot b j : ℝ≥0∞)^e*
        (ENNReal.ofReal ((2 : ℝ)^(-selectorPhysicalStageExponent b e j))+
          ENNReal.ofReal (Real.exp (-γ*((j : ℝ)+1)^2))+
          ENNReal.ofReal (Real.exp (-δ*((j : ℝ)+1)^2)))) :
    ∀ᵐ raw ∂(fairRootLaw ℕ), ∀ᶠ j in atTop, raw ∉ E j := by
  let f (j : ℕ) := (C : ℝ)*((b : ℝ)^(e*(j+1))*((2 : ℝ)^(-selectorPhysicalStageExponent b e j)+
    Real.exp (-γ*((j : ℝ)+1)^2)+Real.exp (-δ*((j : ℝ)+1)^2)))
  have hf : Summable f := by
    have H := (((selectorStage_threshold_summable b e hb).add
      (selectorStage_expQuad_summable b e (by omega) γ hγ)).add
      (selectorStage_expQuad_summable b e (by omega) δ hδ)).mul_left (C : ℝ)
    exact H.congr (fun j => by unfold f; ring)
  apply selectorEventually_ae_notMem E f hf
  filter_upwards [h] with j hj
  apply hj.trans
  unfold f
  rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_natCast,
    ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_pow (by positivity),ENNReal.ofReal_natCast,
    ENNReal.ofReal_add (by positivity) (by positivity),ENNReal.ofReal_add (by positivity) (by positivity)]
  unfold selectorPhysicalStageRoot
  push_cast
  rw [← pow_mul,mul_comm e (j+1),mul_assoc]

end Agafonov.Algthermo.Heads
