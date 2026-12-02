import Agafonov.BlockDivergence
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Equation (25) in the proof of Lemma V.1

The compiled definition is
`lowerDivergence x α = ⨆ k, lowerBlockDivergence x α (k+1) / (k+1)`,
where `lowerBlockDivergence x α k = liminf (blockKL x α k) atTop`.
Thus every extended-real threshold strictly below the lower divergence is
eventually exceeded by the normalized empirical block divergence at one
fixed positive block length. The empirical index `n` counts the first
`n+1` complete aligned blocks.
-/

namespace Agafonov

open Filter Topology
open scoped ENNReal

/-- ADSD Equation (25), in the proof of Lemma V.1: a strict threshold below
the lower divergence is eventually exceeded at one selected positive block
length. -/
theorem ADSD_lowerDivergence_selection_eventually {b : ℕ}
    (x : ℕ → Fin b) (α : LetterDistribution b)
    (t : ℝ≥0∞) (ht : t < lowerDivergence x α) :
    ∃ k : ℕ, 0 < k ∧
      ∀ᶠ n in atTop, t < blockKL x α k n / (k : ℕ) := by
  obtain ⟨j, hj⟩ := lt_iSup_iff.mp ht
  have hlim :
      t * ((j + 1 : ℕ) : ℝ≥0∞) <
        lowerBlockDivergence x α (j + 1) := by
    exact (ENNReal.lt_div_iff_mul_lt
      (Or.inl (by simp)) (Or.inl (by simp))).mp hj
  have he : ∀ᶠ n in atTop,
      t * ((j + 1 : ℕ) : ℝ≥0∞) < blockKL x α (j + 1) n :=
    eventually_lt_of_lt_liminf hlim
  refine ⟨j + 1, Nat.succ_pos _, ?_⟩
  exact he.mono fun n hn =>
    (ENNReal.lt_div_iff_mul_lt
      (Or.inl (by simp)) (Or.inl (by simp))).mpr hn

/-- The infinitely-often form of Equation (25), obtained because every
cofinite subset of the natural numbers is unbounded. -/
theorem ADSD_lowerDivergence_selection_frequently {b : ℕ}
    (x : ℕ → Fin b) (α : LetterDistribution b)
    (t : ℝ≥0∞) (ht : t < lowerDivergence x α) :
    ∃ k : ℕ, 0 < k ∧
      ∃ᶠ n in atTop, t < blockKL x α k n / (k : ℕ) := by
  obtain ⟨k, hk, he⟩ :=
    ADSD_lowerDivergence_selection_eventually x α t ht
  refine ⟨k, hk, ?_⟩
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp he
  apply frequently_atTop.mpr
  intro M
  refine ⟨max M N, le_max_left _ _, ?_⟩
  exact hN _ (le_max_right _ _)

end Agafonov

#print axioms Agafonov.ADSD_lowerDivergence_selection_eventually
#print axioms Agafonov.ADSD_lowerDivergence_selection_frequently
