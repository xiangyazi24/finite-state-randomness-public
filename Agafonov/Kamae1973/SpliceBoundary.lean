import Agafonov.Kamae1973.SpliceDefinitions
import Mathlib.Topology.Algebra.Order.Field

/-!
# Transition boundaries of a splicing set

If the exits from a set D (positions in D whose successor is not in D) have
density zero, then so do its entrances, because entrances and exits
alternate. Consequently, for every window length r, the starts of windows
that meet a change of color have density zero. These are the boundary
estimates in the proof of Kamae (1973), Lemma 2.1, p. 124.
-/

namespace Agafonov
namespace Kamae1973

open Filter Topology
open scoped BigOperators

private def leavingBoundary (D : Set ℕ) : Set ℕ :=
  {i : ℕ | i ∈ D ∧ i + 1 ∉ D}

private def enteringBoundary (D : Set ℕ) : Set ℕ :=
  {i : ℕ | i ∉ D ∧ i + 1 ∈ D}

private theorem countBelow_succ_of_mem {E : Set ℕ} {N : ℕ} (h : N ∈ E) :
    countBelow E (N + 1) = countBelow E N + 1 := by
  unfold countBelow
  rw [Finset.range_add_one, Finset.filter_insert, if_pos h,
    Finset.card_insert_of_notMem (by simp)]

private theorem countBelow_succ_of_not_mem {E : Set ℕ} {N : ℕ} (h : N ∉ E) :
    countBelow E (N + 1) = countBelow E N := by
  unfold countBelow
  rw [Finset.range_add_one, Finset.filter_insert, if_neg h]

private theorem countBelow_succ_le (E : Set ℕ) (N : ℕ) :
    countBelow E (N + 1) ≤ countBelow E N + 1 := by
  by_cases h : N ∈ E
  · rw [countBelow_succ_of_mem h]
  · rw [countBelow_succ_of_not_mem h]
    exact Nat.le_succ _

private theorem countBelow_add_le (E : Set ℕ) (N j : ℕ) :
    countBelow E (N + j) ≤ countBelow E N + j := by
  induction j with
  | zero => exact le_rfl
  | succ j ih =>
      calc
        countBelow E (N + (j + 1)) = countBelow E ((N + j) + 1) := rfl
        _ ≤ countBelow E (N + j) + 1 := countBelow_succ_le E (N + j)
        _ ≤ countBelow E N + (j + 1) := by omega

private theorem countBelow_subset (E F : Set ℕ) (hEF : E ⊆ F)
    (N : ℕ) :
    countBelow E N ≤ countBelow F N := by
  classical
  unfold countBelow
  apply Finset.card_le_card
  intro i hi
  rcases Finset.mem_filter.mp hi with ⟨hiN, hiE⟩
  exact Finset.mem_filter.mpr ⟨hiN, hEF hiE⟩

private theorem countBelow_union_le (E F : Set ℕ) (N : ℕ) :
    countBelow (E ∪ F) N ≤ countBelow E N + countBelow F N := by
  induction N with
  | zero => simp [countBelow]
  | succ N ih =>
      by_cases hE : N ∈ E
      · have hEF : N ∈ E ∪ F := Or.inl hE
        rw [countBelow_succ_of_mem hEF, countBelow_succ_of_mem hE]
        have := countBelow_succ_le F N
        have := Nat.le_add_right (countBelow F N) 0
        by_cases hF : N ∈ F
        · rw [countBelow_succ_of_mem hF]; omega
        · rw [countBelow_succ_of_not_mem hF]; omega
      · by_cases hF : N ∈ F
        · have hEF : N ∈ E ∪ F := Or.inr hF
          rw [countBelow_succ_of_mem hEF, countBelow_succ_of_not_mem hE,
            countBelow_succ_of_mem hF]
          omega
        · have hEF : N ∉ E ∪ F := fun h => h.elim hE hF
          rw [countBelow_succ_of_not_mem hEF, countBelow_succ_of_not_mem hE,
            countBelow_succ_of_not_mem hF]
          exact ih

private theorem densityZero_of_subset
    (E F : Set ℕ) (hEF : E ⊆ F) (hF : HasDensityZero F) :
    HasDensityZero E := by
  change Filter.Tendsto
    (fun N : ℕ => (countBelow E N : ℝ) / (N : ℝ))
    Filter.atTop (𝓝 0)
  change Filter.Tendsto
    (fun N : ℕ => (countBelow F N : ℝ) / (N : ℝ))
    Filter.atTop (𝓝 0) at hF
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le
    tendsto_const_nhds hF ?_ ?_
  · intro N
    exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  · intro N
    have hcount := countBelow_subset E F hEF N
    have hcast : (countBelow E N : ℝ) ≤ (countBelow F N : ℝ) := by
      exact_mod_cast hcount
    exact div_le_div_of_nonneg_right hcast (Nat.cast_nonneg N)

private theorem densityZero_union
    (E F : Set ℕ) (hE : HasDensityZero E) (hF : HasDensityZero F) :
    HasDensityZero (E ∪ F) := by
  change Filter.Tendsto
    (fun N : ℕ => (countBelow (E ∪ F) N : ℝ) / (N : ℝ))
    Filter.atTop (𝓝 0)
  change Filter.Tendsto
    (fun N : ℕ => (countBelow E N : ℝ) / (N : ℝ))
    Filter.atTop (𝓝 0) at hE
  change Filter.Tendsto
    (fun N : ℕ => (countBelow F N : ℝ) / (N : ℝ))
    Filter.atTop (𝓝 0) at hF
  have hsum :
      Filter.Tendsto
        (fun N : ℕ =>
          (countBelow E N : ℝ) / (N : ℝ) +
            (countBelow F N : ℝ) / (N : ℝ))
        Filter.atTop (𝓝 0) := by
    simpa using hE.add hF
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le
    tendsto_const_nhds hsum ?_ ?_
  · intro N
    exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  · intro N
    have hcount := countBelow_union_le E F N
    have hcast :
        (countBelow (E ∪ F) N : ℝ) ≤
          (countBelow E N : ℝ) + (countBelow F N : ℝ) := by
      exact_mod_cast hcount
    calc
      (countBelow (E ∪ F) N : ℝ) / (N : ℝ) ≤
          ((countBelow E N : ℝ) + (countBelow F N : ℝ)) / (N : ℝ) :=
        div_le_div_of_nonneg_right hcast (Nat.cast_nonneg N)
      _ = (countBelow E N : ℝ) / (N : ℝ) +
          (countBelow F N : ℝ) / (N : ℝ) := by rw [add_div]

private theorem invNat_tendsto_zero :
    Filter.Tendsto (fun N : ℕ => (1 : ℝ) / (N : ℝ))
      Filter.atTop (𝓝 0) := by
  exact tendsto_one_div_atTop_nhds_zero_nat

/-- Entrances into D and exits from D alternate: below N there is at most one
more entrance than exits, and no more entrances than exits when N lies
outside D. -/
private theorem entering_le_leaving (D : Set ℕ) (N : ℕ) :
    countBelow (enteringBoundary D) N ≤ countBelow (leavingBoundary D) N + 1 ∧
      (N ∉ D → countBelow (enteringBoundary D) N ≤
        countBelow (leavingBoundary D) N) := by
  induction N with
  | zero => simp [countBelow]
  | succ N ih =>
      obtain ⟨ih₁, ih₂⟩ := ih
      by_cases h₀ : N ∈ D <;> by_cases h₁ : N + 1 ∈ D
      · have he : N ∉ enteringBoundary D := fun h => h.1 h₀
        have hl : N ∉ leavingBoundary D := fun h => h.2 h₁
        rw [countBelow_succ_of_not_mem he, countBelow_succ_of_not_mem hl]
        exact ⟨ih₁, fun h => absurd h₁ h⟩
      · have he : N ∉ enteringBoundary D := fun h => h.1 h₀
        have hl : N ∈ leavingBoundary D := ⟨h₀, h₁⟩
        rw [countBelow_succ_of_not_mem he, countBelow_succ_of_mem hl]
        exact ⟨by omega, fun _ => by omega⟩
      · have he : N ∈ enteringBoundary D := ⟨h₀, h₁⟩
        have hl : N ∉ leavingBoundary D := fun h => h₀ h.1
        rw [countBelow_succ_of_mem he, countBelow_succ_of_not_mem hl]
        exact ⟨by have := ih₂ h₀; omega, fun h => absurd h₁ h⟩
      · have he : N ∉ enteringBoundary D := fun h => h₁ h.2
        have hl : N ∉ leavingBoundary D := fun h => h₀ h.1
        rw [countBelow_succ_of_not_mem he, countBelow_succ_of_not_mem hl]
        exact ⟨ih₁, fun _ => ih₂ h₀⟩

private theorem incoming_le_outgoing_add_one
    (D : Set ℕ) (N : ℕ) :
    countBelow (enteringBoundary D) N ≤
      countBelow (leavingBoundary D) N + 1 :=
  (entering_le_leaving D N).1

/-- A set of exits from D and a set of entrances into D differ in every
initial segment by at most one. Consequently, zero density of exits implies
zero density of entrances (Kamae 1973, Lemma 2.1, p. 124). -/
theorem boundary_density_balances
    (D : Set ℕ)
    (hD : HasDensityZero {i : ℕ | i ∈ D ∧ i + 1 ∉ D}) :
    HasDensityZero {i : ℕ | i ∉ D ∧ i + 1 ∈ D} := by
  change Filter.Tendsto
    (fun N : ℕ => (countBelow (leavingBoundary D) N : ℝ) / (N : ℝ))
    Filter.atTop (𝓝 0) at hD
  change Filter.Tendsto
    (fun N : ℕ => (countBelow (enteringBoundary D) N : ℝ) / (N : ℝ))
    Filter.atTop (𝓝 0)
  have hupper :
      Filter.Tendsto
        (fun N : ℕ =>
          (countBelow (leavingBoundary D) N : ℝ) / (N : ℝ) +
            (1 : ℝ) / (N : ℝ))
        Filter.atTop (𝓝 0) := by
    simpa using hD.add invNat_tendsto_zero
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le
    tendsto_const_nhds hupper ?_ ?_
  · intro N
    exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  · intro N
    have hcount := incoming_le_outgoing_add_one D N
    have hcast :
        (countBelow (enteringBoundary D) N : ℝ) ≤
          (countBelow (leavingBoundary D) N : ℝ) + 1 := by
      exact_mod_cast hcount
    calc
      (countBelow (enteringBoundary D) N : ℝ) / (N : ℝ) ≤
          ((countBelow (leavingBoundary D) N : ℝ) + 1) / (N : ℝ) :=
        div_le_div_of_nonneg_right hcast (Nat.cast_nonneg N)
      _ = (countBelow (leavingBoundary D) N : ℝ) / (N : ℝ) +
          (1 : ℝ) / (N : ℝ) := by rw [add_div]

/-- Indices at which membership in D changes between adjacent positions.
The two possible orientations are both included (Kamae 1973, Lemma 2.1,
pp. 124–125). -/
def colorTransitionSet (D : Set ℕ) : Set ℕ :=
  {j : ℕ | (j ∈ D) ≠ (j + 1 ∈ D)}

/-- A start is exceptional for a window of length r when that window contains
an adjacent color transition (Kamae 1973, Lemma 2.1, p. 124). -/
def exceptionalStart (D : Set ℕ) (r i : ℕ) : Prop :=
  ∃ j < r - 1, i + j ∈ colorTransitionSet D

/-- The finite set of exceptional starts below N. -/
noncomputable def exceptionalStarts (D : Set ℕ) (r N : ℕ) :
    Finset ℕ := by
  classical
  exact (Finset.range N).filter (fun i => exceptionalStart D r i)

private theorem transition_subset_boundaries (D : Set ℕ) :
    colorTransitionSet D ⊆ enteringBoundary D ∪ leavingBoundary D := by
  intro i hi
  change (i ∈ D) ≠ (i + 1 ∈ D) at hi
  change i ∈ enteringBoundary D ∨ i ∈ leavingBoundary D
  by_cases h₀ : i ∈ D
  · by_cases h₁ : i + 1 ∈ D
    · have heq : (i ∈ D) = (i + 1 ∈ D) :=
        propext ⟨fun _ => h₁, fun _ => h₀⟩
      exact False.elim (hi heq)
    · exact Or.inr ⟨h₀, h₁⟩
  · by_cases h₁ : i + 1 ∈ D
    · exact Or.inl ⟨h₀, h₁⟩
    · have heq : (i ∈ D) = (i + 1 ∈ D) :=
        propext ⟨fun h => (h₀ h).elim, fun h => (h₁ h).elim⟩
      exact False.elim (hi heq)

private theorem colorTransition_density
    (D : Set ℕ)
    (hD : HasDensityZero (leavingBoundary D)) :
    HasDensityZero (colorTransitionSet D) := by
  have hIn : HasDensityZero (enteringBoundary D) :=
    boundary_density_balances D (by simpa [leavingBoundary] using hD)
  have hBoth :=
    densityZero_union (enteringBoundary D) (leavingBoundary D) hIn hD
  exact densityZero_of_subset
    (colorTransitionSet D) (enteringBoundary D ∪ leavingBoundary D)
    (transition_subset_boundaries D) hBoth

private theorem countBelow_shift_preimage_le
    (T : Set ℕ) (j N : ℕ) :
    countBelow {i : ℕ | i + j ∈ T} N ≤ countBelow T (N + j) := by
  classical
  let starts := (Finset.range N).filter (fun i => i + j ∈ T)
  have hsubset :
      starts.image (fun i => i + j) ⊆
        (Finset.range (N + j)).filter (fun i => i ∈ T) := by
    intro t ht
    rcases Finset.mem_image.mp ht with ⟨i, hi, rfl⟩
    rcases Finset.mem_filter.mp hi with ⟨hiN, hiT⟩
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr
        (Nat.add_lt_add_right (Finset.mem_range.mp hiN) j), hiT⟩
  change starts.card ≤
    ((Finset.range (N + j)).filter (fun i => i ∈ T)).card
  calc
    starts.card = (starts.image (fun i => i + j)).card := by
      rw [Finset.card_image_of_injective _ (by
        intro a b hab
        exact Nat.add_right_cancel hab)]
    _ ≤ ((Finset.range (N + j)).filter (fun i => i ∈ T)).card :=
      Finset.card_le_card hsubset

private theorem exceptionalStarts_card_le
    (D : Set ℕ) (r N : ℕ) :
    (exceptionalStarts D r N).card ≤
      (r - 1) * (countBelow (colorTransitionSet D) N + r) := by
  classical
  let J : Finset ℕ := Finset.range (r - 1)
  let A : ℕ → Finset ℕ :=
    fun j => (Finset.range N).filter
      (fun i => i + j ∈ colorTransitionSet D)
  have hsubset : exceptionalStarts D r N ⊆ J.biUnion A := by
    intro i hi
    change i ∈ (Finset.range N).filter
      (fun i => exceptionalStart D r i) at hi
    rcases Finset.mem_filter.mp hi with ⟨hiN, hstart⟩
    rcases hstart with ⟨j, hj, htransition⟩
    exact Finset.mem_biUnion.mpr
      ⟨j, Finset.mem_range.mpr hj,
        Finset.mem_filter.mpr ⟨hiN, htransition⟩⟩
  calc
    (exceptionalStarts D r N).card ≤ (J.biUnion A).card :=
      Finset.card_le_card hsubset
    _ ≤ ∑ j ∈ J, (A j).card := Finset.card_biUnion_le
    _ ≤ ∑ j ∈ J, (countBelow (colorTransitionSet D) N + r) := by
      apply Finset.sum_le_sum
      intro j hj
      have hjlt : j < r - 1 := Finset.mem_range.mp hj
      calc
        (A j).card =
            countBelow {i : ℕ | i + j ∈ colorTransitionSet D} N := rfl
        _ ≤ countBelow (colorTransitionSet D) (N + j) :=
          countBelow_shift_preimage_le (colorTransitionSet D) j N
        _ ≤ countBelow (colorTransitionSet D) N + j :=
          countBelow_add_le (colorTransitionSet D) N j
        _ ≤ countBelow (colorTransitionSet D) N + r := by omega
    _ = (r - 1) * (countBelow (colorTransitionSet D) N + r) := by
      simp [J, Finset.sum_const]

/-- The number of starts whose length-r window crosses a color transition
is bounded by (r-1) times the number of transitions in a slightly enlarged
initial segment. This is the finite counting estimate in Kamae (1973),
Lemma 2.1, p. 124. -/
private theorem countBelow_exceptionalStart_le
    (D : Set ℕ) (r N : ℕ) :
    countBelow {i : ℕ | exceptionalStart D r i} N ≤
      (r - 1) * (countBelow (colorTransitionSet D) N + r) := by
  change (exceptionalStarts D r N).card ≤
    (r - 1) * (countBelow (colorTransitionSet D) N + r)
  exact exceptionalStarts_card_le D r N

/-- If the 1-to-0 boundary of D has density zero, then all adjacent color
transitions have density zero. A fixed-length window can meet only a bounded
number of transitions, so its exceptional starts also have density zero
(Kamae 1973, Lemma 2.1, p. 124). -/
theorem splice_window_exception_density
    (D : Set ℕ) (r : ℕ) (hr : 0 < r)
    (hD : HasDensityZero {i : ℕ | i ∈ D ∧ i + 1 ∉ D}) :
    HasDensityZero {i : ℕ | exceptionalStart D r i} := by
  have _hr : r ≠ 0 := Nat.ne_of_gt hr
  change HasDensityZero (leavingBoundary D) at hD
  have hT : HasDensityZero (colorTransitionSet D) :=
    colorTransition_density D hD
  change Filter.Tendsto
    (fun N : ℕ =>
      (countBelow {i : ℕ | exceptionalStart D r i} N : ℝ) / (N : ℝ))
    Filter.atTop (𝓝 0)
  change Filter.Tendsto
    (fun N : ℕ =>
      (countBelow (colorTransitionSet D) N : ℝ) / (N : ℝ))
    Filter.atTop (𝓝 0) at hT
  have hscaled :
      Filter.Tendsto
        (fun N : ℕ => (r : ℝ) / (N : ℝ))
        Filter.atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using
      (Filter.Tendsto.const_mul (r : ℝ) invNat_tendsto_zero)
  have hupper :
      Filter.Tendsto
        (fun N : ℕ =>
          ((r - 1 : ℕ) : ℝ) *
            ((countBelow (colorTransitionSet D) N : ℝ) / (N : ℝ) +
              (r : ℝ) / (N : ℝ)))
        Filter.atTop (𝓝 0) := by
    simpa using
      (Filter.Tendsto.const_mul ((r - 1 : ℕ) : ℝ) (hT.add hscaled))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le
    tendsto_const_nhds hupper ?_ ?_
  · intro N
    exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  · intro N
    have hcount := countBelow_exceptionalStart_le D r N
    have hcast :
        (countBelow {i : ℕ | exceptionalStart D r i} N : ℝ) ≤
          ((r - 1 : ℕ) : ℝ) *
            ((countBelow (colorTransitionSet D) N : ℝ) + (r : ℝ)) := by
      exact_mod_cast hcount
    calc
      (countBelow {i : ℕ | exceptionalStart D r i} N : ℝ) / (N : ℝ) ≤
          (((r - 1 : ℕ) : ℝ) *
            ((countBelow (colorTransitionSet D) N : ℝ) + (r : ℝ))) /
              (N : ℝ) :=
        div_le_div_of_nonneg_right hcast (Nat.cast_nonneg N)
      _ = ((r - 1 : ℕ) : ℝ) *
          ((countBelow (colorTransitionSet D) N : ℝ) / (N : ℝ) +
            (r : ℝ) / (N : ℝ)) := by
        rw [mul_add, add_div]
        ring

end Kamae1973
end Agafonov

#print axioms Agafonov.Kamae1973.boundary_density_balances
#print axioms Agafonov.Kamae1973.splice_window_exception_density
