import Agafonov.BlockDivergence
import Agafonov.NivenBlocking
import Mathlib.Data.Rat.Cast.Defs

/-!
# Rationality of empirical block coordinates

Every coordinate of an empirical law on aligned blocks is a natural
block count divided by the positive integer number of sampled blocks.
Consequently each coordinate is rational.

Huang–Lutz–Mayordomo–Stull, “Asymptotic divergences and strong
dichotomy,” Observation 1, PDF p. 4, lines 416–449.
-/

namespace Agafonov

/-- Each coordinate of an empirical aligned-block law is rational.
The numerator is the number of occurrences of that block among the
first n + 1 sampled aligned blocks. ADSD-TIT, Observation 1,
PDF p. 4, lines 416–449. -/
theorem empiricalBlockLaw_prob_rational {b : ℕ}
    (S : ℕ → Fin b) (k n : ℕ)
    (i : Fin (Fintype.card (Fin k → Fin b))) :
    ∃ q : ℚ, (q : ℝ) = (empiricalBlockLaw S k n).prob i := by
  refine ⟨(stepBlockCount S
    (List.ofFn (blockWordEquiv b k i)) k 0 (n + 1) : ℚ) /
      (n + 1 : ℚ), ?_⟩
  simp [empiricalBlockLaw]

#print axioms Agafonov.empiricalBlockLaw_prob_rational

end Agafonov
