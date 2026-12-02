import Agafonov.ADSDRelativeBlockKL
import Mathlib.Data.ENNReal.Inv
import Mathlib.Order.LiminfLimsup

/-!
# Lower paired block divergence

This module formalizes the lower paired divergence carriers from Huang, Lutz, Mayordomo,
and Stull, *Asymptotic divergences and strong dichotomy*, Section II-B, PDF p. 4,
lines 493–518. The paired KL is directional: the empirical block law of `S` is
compared with the empirical block law of `T`. The global carrier takes the supremum
over positive block lengths after normalization by the length.
-/

namespace Agafonov

open Filter Topology
open scoped BigOperators ENNReal

noncomputable section

/-- The lower paired divergence at a fixed block length, namely the limit inferior
of the KL divergence from the empirical block law of `S` to that of `T`.
This is item (1) of the paired definition in ADSD, Section II-B, PDF p. 4,
lines 493–502. -/
def relativeLowerBlockDivergence {b : ℕ}
    (S T : ℕ → Fin b) (k : ℕ) : ℝ≥0∞ :=
  liminf (relativeBlockKL S T k) atTop

/-- The global lower paired divergence, the supremum of the normalized lower
block divergences over all positive block lengths. This is item (3) of the paired
definition in ADSD, Section II-B, PDF p. 4, lines 511–514. -/
def relativeLowerDivergence {b : ℕ}
    (S T : ℕ → Fin b) : ℝ≥0∞ :=
  ⨆ j : ℕ, relativeLowerBlockDivergence S T (j + 1) / (j + 1 : ℕ)

/-- The global lower paired divergence is at most the global upper paired
divergence. At each positive length this is `liminf ≤ limsup`; division by the
length and taking the supremum preserve the inequality. This compares paired
items (1)–(4) in ADSD, Section II-B, PDF p. 4, lines 493–518. -/
theorem relativeLowerDivergence_le_relativeUpperDivergence {b : ℕ}
    (S T : ℕ → Fin b) :
    relativeLowerDivergence S T ≤ relativeUpperDivergence S T := by
  apply iSup_le
  intro j
  exact (ENNReal.div_le_div_right
    (show relativeLowerBlockDivergence S T (j + 1) ≤
      relativeUpperBlockDivergence S T (j + 1) from liminf_le_limsup)
    (j + 1 : ℕ)).trans
      (le_iSup (fun j : ℕ =>
        relativeUpperBlockDivergence S T (j + 1) / (j + 1 : ℕ)) j)

end
end Agafonov

#print axioms Agafonov.relativeLowerDivergence_le_relativeUpperDivergence
