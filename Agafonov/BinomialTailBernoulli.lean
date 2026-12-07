module
public import Agafonov.BinomialTail
public import Agafonov.WeightedOccupationAlmostSure
@[expose] public section

/-!
# HLMS Lemmas 7.5, 7.6 and Theorem 7.7 for the Bernoulli product measure

`Agafonov.BinomialTail` proves these statements for every measure with the Bernoulli
prefix law. Here they are stated for the actual product measure `α.bernoulli`.
-/

namespace Agafonov.HLMSBinomialTail

open MeasureTheory Filter Real
open scoped Topology

variable {b : ℕ}

/-- The Bernoulli product measure has the Bernoulli prefix law. -/
theorem hasPrefixLaw_bernoulli (α : LetterDistribution b) : HasPrefixLaw α α.bernoulli :=
  fun n P _ => α.bernoulli_prefix_predicate n P

/-- HLMS Lemma 7.5 for `α.bernoulli`. -/
theorem bernoulli_window_deviation_le (α : LetterDistribution b) (c : Fin b)
    (hc0 : 0 < α.prob c) (hc1 : α.prob c < 1) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      α.bernoulli
          {x | (n : ℝ) * ε < |(count c (fun i : Fin ⌊(n : ℝ) / α.prob c⌋₊ => x i) : ℝ) - n|} ≤
        ENNReal.ofReal (((⌊(n : ℝ) / α.prob c⌋₊ : ℝ) + 1) *
          exp (-(n * ε ^ 2 * α.prob c / 4))) :=
  measure_window_deviation_le α (hasPrefixLaw_bernoulli α) c hc0 hc1 hε

/-- HLMS Lemma 7.6 for `α.bernoulli`: the constant `C` does not depend on `m`. -/
theorem bernoulli_deviation_le (α : LetterDistribution b) (c : Fin b)
    (hc0 : 0 < α.prob c) (hc1 : α.prob c < 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ C > 0, ∀ᶠ m : ℕ in atTop,
      α.bernoulli
          {x | (m : ℝ) * ε < |(count c (fun i : Fin m => x i) : ℝ) - m * α.prob c|} ≤
        ENNReal.ofReal (m * (1 + C) ^ (-(m : ℝ))) :=
  measure_deviation_le α (hasPrefixLaw_bernoulli α) c hc0 hc1 hε

/-- HLMS Theorem 7.7 (strong law), by the route through Lemma 7.6, for `α.bernoulli`. -/
theorem bernoulli_ae_tendsto_count_div (α : LetterDistribution b) (c : Fin b)
    (hc0 : 0 < α.prob c) (hc1 : α.prob c < 1) :
    ∀ᵐ x ∂α.bernoulli,
      Tendsto (fun m : ℕ => (count c (fun i : Fin m => x i) : ℝ) / m) atTop
        (𝓝 (α.prob c)) :=
  ae_tendsto_count_div α (hasPrefixLaw_bernoulli α) c hc0 hc1

end Agafonov.HLMSBinomialTail
