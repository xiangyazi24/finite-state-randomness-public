import Agafonov.Kamae1973.LimitProfiles
import Mathlib.Data.Finset.Card

/-!
# Finite counts and rank splicing

This module defines finite counting functions, full and relative density-zero
properties, and the rank-based splice of two sequences.  The rank identities
are the elementary indexing facts used in Kamae (1973), Lemma 2.1, p. 124.
-/

namespace Agafonov.Kamae1973

open Filter Topology
open scoped BigOperators

/-- The number of elements of `E` strictly below `N`, as used for the
finite-density conventions in Kamae (1973), pp. 121–124. -/
noncomputable def countBelow (E : Set ℕ) (N : ℕ) : ℕ := by
  classical
  exact ((Finset.range N).filter (fun i => i ∈ E)).card

/-- A set has density zero when its count below `N`, divided by `N`,
converges to zero.  This is the full-sequence density convention used in
Kamae (1973), pp. 121–124. -/
def HasDensityZero (E : Set ℕ) : Prop :=
  Filter.Tendsto
    (fun N : ℕ => (countBelow E N : ℝ) / (N : ℝ))
    Filter.atTop (𝓝 0)

/-- A set has density zero along `S` when the normalized count converges to
zero on the filter restricting cutoffs to `S`.  This is the relative-density
convention used in Kamae (1973), Theorem 1, p. 125. -/
def HasDensityZeroAlong (E S : Set ℕ) : Prop :=
  Filter.Tendsto
    (fun N : ℕ => (countBelow E N : ℝ) / (N : ℝ))
    (Filter.atTop ⊓ Filter.principal S) (𝓝 0)

/-- A sequence is stochastic with limit block family `μ` when its empirical
block laws converge along all cutoffs.  This is the full-sequence case of
Kamae's stochasticity convention, pp. 121–124. -/
def IsStochasticTo {C : Type*} [Fintype C] [DecidableEq C]
    (x : ℕ → C) (μ : BlockFamily C) : Prop :=
  IsLimitProfile x Set.univ μ

/-- Enlarging the cutoff cannot decrease the number of elements counted
below it. -/
theorem countBelow_mono (E : Set ℕ) {M N : ℕ} (h : M ≤ N) :
    countBelow E M ≤ countBelow E N := by
  classical
  unfold countBelow
  apply Finset.card_le_card
  intro i hi
  rcases Finset.mem_filter.mp hi with ⟨hiM, hiE⟩
  exact Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr ((Finset.mem_range.mp hiM).trans_le h), hiE⟩

/-- The counts of a set and its complement partition every finite initial
interval. -/
theorem countBelow_compl (D : Set ℕ) (N : ℕ) :
    countBelow D N + countBelow (Dᶜ) N = N := by
  classical
  simpa [countBelow] using
    (Finset.card_filter_add_card_filter_not
      (s := Finset.range N) (p := fun i : ℕ => i ∈ D))

/-- The zero-based rank of an index in `D`, measured by the number of
elements of `D` strictly preceding it.  This is the rank convention in
Kamae (1973), Lemma 2.1, p. 124. -/
noncomputable def spliceRank (D : Set ℕ) (i : ℕ) : ℕ :=
  countBelow D i

/-- Splice `s₁` on the positions in `D` and `s₂` on its complement, using
the zero-based ranks in the two parts.  This is the rank splice used in
Kamae (1973), Lemma 2.1, p. 124. -/
noncomputable def spliceSequence {C : Type*}
    (s₁ s₂ : ℕ → C) (D : Set ℕ) (i : ℕ) : C := by
  classical
  exact if i ∈ D then s₁ (spliceRank D i)
    else s₂ (i - spliceRank D i)

/-- At a position belonging to `D`, its splice rank is a valid index among
the elements of `D` below the next cutoff. -/
theorem spliceRank_mem_D (D : Set ℕ) {i : ℕ} (hi : i ∈ D) :
    spliceRank D i < countBelow D (i + 1) := by
  have hcount : countBelow D (i + 1) = countBelow D i + 1 := by
    unfold countBelow
    rw [Finset.range_add_one, Finset.filter_insert, if_pos hi]
    exact Finset.card_insert_of_notMem (by simp)
  unfold spliceRank
  rw [hcount]
  exact Nat.lt_succ_self _

/-- At a position outside `D`, the complementary splice rank is a valid
index among the elements of `Dᶜ` below the next cutoff. -/
theorem spliceRank_mem_compl (D : Set ℕ) {i : ℕ} (hi : i ∉ D) :
    i - spliceRank D i < countBelow (Dᶜ) (i + 1) := by
  have hi' : i ∈ Dᶜ := hi
  have hrank : countBelow (Dᶜ) i < countBelow (Dᶜ) (i + 1) := by
    exact spliceRank_mem_D Dᶜ hi'
  have hsum := countBelow_compl D i
  have hcount : i - countBelow D i = countBelow (Dᶜ) i := by
    omega
  change i - countBelow D i < countBelow (Dᶜ) (i + 1)
  rw [hcount]
  exact hrank

end Agafonov.Kamae1973

#print axioms Agafonov.Kamae1973.countBelow_mono
#print axioms Agafonov.Kamae1973.countBelow_compl
#print axioms Agafonov.Kamae1973.spliceRank_mem_D
#print axioms Agafonov.Kamae1973.spliceRank_mem_compl
