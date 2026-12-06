module
public import Agafonov.Algthermo.Heads.SquareBlockRates
public import Mathlib.Basic.Countable.Basic
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
@[expose] public section

/-!
# Countable intersection over finite adaptive machines

The almost-sure conclusions in the three-head separation (§7.4) and
selection-based multi-head Kamae–Weiss (§§3.7, 3.10, 3.14) must use one
tape for all rational finite-state gambles. A countable family of positive
rate tolerances suffices.
-/

namespace Agafonov.Algthermo.Heads

open Algthermo Filter MeasureTheory Multihead

/-- The finite transition table and the rational betting table determine
a machine, so the family at fixed state and head counts is countable. -/
theorem adaptiveGambler_countable (q k : ℕ) :
    Countable (AdaptiveMultiheadGambler (Fin 2) (Fin q) k) := by
  let encode (G : AdaptiveMultiheadGambler (Fin 2) (Fin q) k) := (G.start, G.step, G.bet)
  apply Function.Injective.countable (f := encode)
  intro G H he
  cases G
  cases H
  simp only [encode, Prod.mk.injEq] at he
  obtain ⟨rfl, rfl, rfl⟩ := he
  rfl

/-- Per-machine almost-sure bounds on positive square-block gains give
full adaptive dimension almost surely at the specified head count. -/
theorem ae_dimensionNormal_of_square_log_gains {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (x : Ω → ℕ → Fin 2) {h : ℕ} (hh : 0 < h)
    (hgain : ∀ q (G : AdaptiveMultiheadGambler (Fin 2) (Fin q) (h - 1)),
      (∀ s b, 0 < G.bet s b) → ∀ m : ℕ, ∀ᵐ ω ∂μ, ∀ᶠ k : ℕ in atTop,
        Real.log (G.finiteNormalizedCapital (prefixList (x ω) ((k+1)*(k+1)))) ≤
          Real.log (G.finiteNormalizedCapital (prefixList (x ω) (k*k))) +
            (1 / ((m : ℝ) + 1)) * (2*(k : ℝ)+1)) :
    ∀ᵐ ω ∂μ, DimensionNormal h (x ω) := by
  have hs : ∀ᵐ ω ∂μ, ∀ q (G : AdaptiveMultiheadGambler (Fin 2) (Fin q) (h - 1)),
      (∀ s b, 0 < G.bet s b) → ∀ m : ℕ, ∀ᶠ k : ℕ in atTop,
        Real.log (G.finiteNormalizedCapital (prefixList (x ω) ((k+1)*(k+1)))) ≤
          Real.log (G.finiteNormalizedCapital (prefixList (x ω) (k*k))) +
            (1 / ((m : ℝ) + 1)) * (2*(k : ℝ)+1) := by
    apply ae_all_iff.mpr
    intro q
    let := adaptiveGambler_countable q (h-1)
    apply ae_all_iff.mpr
    intro G
    by_cases hp : ∀ s b, 0 < G.bet s b
    · filter_upwards [ae_all_iff.mpr (hgain q G hp)] with ω hω
      exact fun _ => hω
    · exact ae_of_all μ (fun _ h' => (hp h').elim)
  filter_upwards [hs] with ω hω
  apply dimensionNormal_of_square_log_gains hh
  intro q G hpos a ha
  obtain ⟨m,hm⟩ := exists_nat_one_div_lt ha
  filter_upwards [hω q G hpos m] with k hk
  have hp : (0 : ℝ) ≤ 2*(k : ℝ)+1 := by positivity
  exact hk.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right hm.le hp))

end Agafonov.Algthermo.Heads
