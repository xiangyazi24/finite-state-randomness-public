import Agafonov.Kamae1973.SpliceCountEstimate
import Agafonov.Kamae1973.LimitProfiles

/-!
# Lemma 2.1: rank splicing preserves stochasticity

Kamae (1973), Lemma 2.1, p. 124: if `s₁` and `s₂` are stochastic with the same
limit block family and the set `D` of positions taken from `s₁` has a
density-zero set of boundary points, then the rank splice of `s₁` on `D` and
`s₂` on the complement is stochastic with that family.

The proof compares the word count of the splice with the counts of the two
sources at their ranks (`splice_wordCount_error`). The two ranks are
subprefixes of the ambient cutoff whose lengths need not tend to infinity, so
the source counts are controlled uniformly over all subprefixes
(`stochastic_count_uniform_subprefix`); the exceptional windows meeting a
color change have density zero (`splice_window_exception_density`).
-/

namespace Agafonov.Kamae1973

open Filter Topology

private theorem countBelow_le_self (E : Set ℕ) (N : ℕ) :
    countBelow E N ≤ N := by
  classical
  unfold countBelow
  exact (Finset.card_filter_le _ _).trans (Finset.card_range N).le

private theorem abs_count_sub_le_of_frequency {c p δ m : ℝ} (hm : 0 < m)
    (h : |c / m - p| < δ) : |c - m * p| ≤ δ * m := by
  have heq : c - m * p = m * (c / m - p) := by
    field_simp
  rw [heq, abs_mul, abs_of_pos hm, mul_comm δ m]
  exact mul_le_mul_of_nonneg_left h.le hm.le

/-- A stochastic sequence controls the count of a fixed word uniformly over
every subprefix of an ambient cutoff `N`, with error `ε * N`; this includes
subprefixes whose lengths stay bounded. Kamae (1973), Lemma 2.1, p. 124. -/
theorem stochastic_count_uniform_subprefix
    {C : Type*} [Fintype C] [DecidableEq C]
    (x : ℕ → C) (μ : BlockFamily C)
    (h : IsStochasticTo x μ)
    (k : ℕ) (u : Fin k → C) :
    ∀ ε : ℝ, 0 < ε →
      ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ m ≤ N,
        |(wordCount x (List.ofFn u) m : ℝ) -
          (m : ℝ) * μ.law k u| ≤ ε * (N : ℝ) := by
  intro ε hε
  have hlim := h.2 k u
  rw [Filter.principal_univ, inf_top_eq] at hlim
  obtain ⟨M, hM⟩ := Metric.tendsto_atTop.1 hlim ε hε
  obtain ⟨N₁, hN₁⟩ := exists_nat_gt (2 * (M : ℝ) / ε)
  have hp : 0 ≤ μ.law k u := μ.nonneg k u
  have hpone : μ.law k u ≤ 1 := by
    classical
    rw [← μ.normalized k]
    exact Finset.single_le_sum (fun v _ => μ.nonneg k v) (Finset.mem_univ u)
  refine ⟨max M N₁, fun N hN m hm => ?_⟩
  have hMN : M ≤ N := le_trans (le_max_left _ _) hN
  have hN₁N : (N₁ : ℝ) ≤ N := by exact_mod_cast le_trans (le_max_right _ _) hN
  have hmN : (m : ℝ) ≤ N := by exact_mod_cast hm
  have hc0 : (0 : ℝ) ≤ wordCount x (List.ofFn u) m := Nat.cast_nonneg _
  have hcm : (wordCount x (List.ofFn u) m : ℝ) ≤ m := by
    have hwm : wordCount x (List.ofFn u) m ≤ m := by
      unfold wordCount
      exact List.countP_le_length.trans (List.length_range).le
    exact_mod_cast hwm
  have hmp : (m : ℝ) * μ.law k u ≤ m :=
    mul_le_of_le_one_right (Nat.cast_nonneg m) hpone
  have hmp0 : 0 ≤ (m : ℝ) * μ.law k u := mul_nonneg (Nat.cast_nonneg m) hp
  rcases Nat.eq_zero_or_pos m with hm0 | hmpos
  · subst hm0
    have hw : wordCount x (List.ofFn u) 0 = 0 := by simp [wordCount]
    rw [hw]
    simp only [Nat.cast_zero, zero_mul, sub_self, abs_zero]
    exact mul_nonneg hε.le (Nat.cast_nonneg N)
  by_cases hmM : M ≤ m
  · have hd := hM m hmM
    rw [Real.dist_eq] at hd
    have hb := abs_count_sub_le_of_frequency (by exact_mod_cast hmpos) hd
    exact hb.trans (mul_le_mul_of_nonneg_left hmN hε.le)
  · have hmM' : (m : ℝ) ≤ M := by exact_mod_cast (Nat.lt_of_not_le hmM).le
    have h2M : 2 * (M : ℝ) ≤ ε * N := by
      have := (div_lt_iff₀ hε).1 hN₁
      nlinarith
    rw [abs_le]
    constructor <;> linarith

/-- Lemma 2.1 of Kamae (1973), p. 124: the rank splice of two sequences
stochastic with the same block family, along a set whose leaving boundary
has density zero, is stochastic with that family. -/
theorem splice_preserves_stochastic
    {C : Type*} [Fintype C] [DecidableEq C]
    (s₁ s₂ : ℕ → C) (μ : BlockFamily C)
    (h₁ : IsStochasticTo s₁ μ) (h₂ : IsStochasticTo s₂ μ)
    (D : Set ℕ)
    (hboundary : HasDensityZero
      {i : ℕ | i ∈ D ∧ i + 1 ∉ D}) :
    IsStochasticTo (spliceSequence s₁ s₂ D) μ := by
  classical
  refine ⟨Set.infinite_univ, fun k u => ?_⟩
  rw [Filter.principal_univ, inf_top_eq, Metric.tendsto_atTop]
  intro ε hε
  have hε4 : 0 < ε / 4 := by positivity
  have hE : HasDensityZero {i : ℕ | exceptionalStart D (k + 1) i} :=
    splice_window_exception_density D (k + 1) (Nat.succ_pos k) hboundary
  obtain ⟨N₁, hN₁⟩ := stochastic_count_uniform_subprefix s₁ μ h₁ k u (ε / 4) hε4
  obtain ⟨N₂, hN₂⟩ := stochastic_count_uniform_subprefix s₂ μ h₂ k u (ε / 4) hε4
  obtain ⟨N₃, hN₃⟩ := Metric.tendsto_atTop.1 hE (ε / 4) hε4
  refine ⟨max (max N₁ N₂) (max N₃ 1), fun N hN => ?_⟩
  have hN1 : N₁ ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN
  have hN2 : N₂ ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN
  have hN3 : N₃ ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN
  have hNpos : (0 : ℝ) < N := by
    have : 1 ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hN
    exact_mod_cast this
  set a := countBelow D N with ha_def
  have ha : a ≤ N := countBelow_le_self D N
  have h1 := hN₁ N hN1 a ha
  have h2 := hN₂ N hN2 (N - a) (Nat.sub_le N a)
  have hsplit := splice_wordCount_error s₁ s₂ D (List.ofFn u) N
  rw [List.length_ofFn] at hsplit
  have hsplitR :
      |(wordCount (spliceSequence s₁ s₂ D) (List.ofFn u) N : ℝ) -
        (wordCount s₁ (List.ofFn u) a : ℝ) -
        (wordCount s₂ (List.ofFn u) (N - a) : ℝ)| ≤
        ((exceptionalStarts D k N).card : ℝ) := by
    exact_mod_cast hsplit
  have hexc : (exceptionalStarts D k N).card ≤
      countBelow {i : ℕ | exceptionalStart D (k + 1) i} N := by
    unfold countBelow exceptionalStarts
    apply Finset.card_le_card
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_range, Set.mem_setOf_eq] at hi ⊢
    obtain ⟨hiN, j, hj, hjt⟩ := hi
    exact ⟨hiN, j, by omega, hjt⟩
  have h3 := hN₃ N hN3
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity), div_lt_iff₀ hNpos] at h3
  have hexcR : ((exceptionalStarts D k N).card : ℝ) < ε / 4 * N :=
    lt_of_le_of_lt (by exact_mod_cast hexc) h3
  have hsum : (a : ℝ) + ((N - a : ℕ) : ℝ) = N := by
    rw [Nat.cast_sub ha]; ring
  have htotal :
      |(wordCount (spliceSequence s₁ s₂ D) (List.ofFn u) N : ℝ) -
        (N : ℝ) * μ.law k u| < ε / 4 * N + ε / 4 * N + ε / 4 * N := by
    have heq :
        (wordCount (spliceSequence s₁ s₂ D) (List.ofFn u) N : ℝ) -
            (N : ℝ) * μ.law k u =
          ((wordCount (spliceSequence s₁ s₂ D) (List.ofFn u) N : ℝ) -
            (wordCount s₁ (List.ofFn u) a : ℝ) -
            (wordCount s₂ (List.ofFn u) (N - a) : ℝ)) +
          ((wordCount s₁ (List.ofFn u) a : ℝ) - (a : ℝ) * μ.law k u) +
          ((wordCount s₂ (List.ofFn u) (N - a) : ℝ) -
            ((N - a : ℕ) : ℝ) * μ.law k u) := by
      rw [← hsum]; ring
    rw [heq]
    exact lt_of_le_of_lt (abs_add_three _ _ _) (by linarith)
  change |(wordCount (spliceSequence s₁ s₂ D) (List.ofFn u) N : ℝ) / N -
    μ.law k u| < ε
  have hfrac :
      (wordCount (spliceSequence s₁ s₂ D) (List.ofFn u) N : ℝ) / N - μ.law k u =
        ((wordCount (spliceSequence s₁ s₂ D) (List.ofFn u) N : ℝ) -
          (N : ℝ) * μ.law k u) / N := by
    field_simp
  rw [hfrac, abs_div, abs_of_pos hNpos, div_lt_iff₀ hNpos]
  linarith

end Agafonov.Kamae1973

#print axioms Agafonov.Kamae1973.stochastic_count_uniform_subprefix
#print axioms Agafonov.Kamae1973.splice_preserves_stochastic
