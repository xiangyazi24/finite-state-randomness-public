import Agafonov.ADSDRelativeNormality

/-!
# The aligned empirical block-law limit

Huang, Lutz, Mayordomo, and Stull, Asymptotic Divergences and Strong
Dichotomy, Section II, Equation (8).

The paper's empirical block law is aligned, not sliding: for a word w
of length l, its n-th coordinate is the number of occurrences at
positions 0, l, 2l, ..., (n-1)l in the prefix of length n*l, divided
by n. In the repository this is represented by empiricalBlockLaw,
whose implementation uses stepBlockCount with step l and offset 0.
Its index n is shifted so that empiricalBlockLaw T l n counts n+1
complete blocks and avoids an empty-prefix convention.

The product target is LetterDistribution.blockLaw α l. The compiled
equivalence ADSD_isWeightedNormal_iff_normalAt identifies sliding
weighted normality with these aligned coordinate limits, so Equation
(8) is a direct application of that result.
-/

namespace Agafonov

open Filter Topology

/-- Equation (8): if T is weighted-normal for α, then at every positive
block length l the aligned empirical frequency of each length-l word w
(n+1 complete non-overlapping blocks) converges to its product
probability α.wordMass w. -/
theorem ADSD_empiricalBlockLaw_word_tendsto {b : ℕ}
    (α : LetterDistribution b) (T : ℕ → Fin b)
    (hT : IsWeightedNormal α T)
    (l : ℕ) (hl : 0 < l) (w : Fin l → Fin b) :
    Tendsto
      (fun n : ℕ =>
        (empiricalBlockLaw T l n).prob ((blockWordEquiv b l).symm w))
      atTop (𝓝 (α.wordMass (List.ofFn w))) := by
  have h := (ADSD_isWeightedNormal_iff_normalAt α T).mp hT l hl
    ((blockWordEquiv b l).symm w)
  simpa only [LetterDistribution.blockLaw, Equiv.apply_symm_apply] using h

end Agafonov

#print axioms Agafonov.ADSD_empiricalBlockLaw_word_tendsto
