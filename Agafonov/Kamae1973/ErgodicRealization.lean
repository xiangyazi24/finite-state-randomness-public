import Agafonov.Kamae1973.DiagonalConcatenation

/-!
# Theorem 1: diagonal realization of an ergodic limit profile

Kamae (1973), Theorem 1 (§3.4 of the proof plan): if `μ` is ergodic and is
the limit profile of `s` along `S`, then some sequence `β` is stochastic to
`μ` along all cutoffs and agrees with `s` outside a set of density zero along
`S`.

The fixed-accuracy approximations of `ErgodicApproximation`, with accuracy
`1 / (j + 1)` on words of length at most `j + 1`, are pasted along cut points
`M m` in `S` that grow fast enough and lie past the accuracy thresholds. A
cutoff in `[M (m + 1), M (m + 2)]` sees the current and the previous
approximation on their segments, and an initial part of relative size at most
`1 / (m + 2)`; the errors there are at most `(2 k + 5) / (m + 2)` for word
counts and `3 / (m + 2)` for disagreements.
-/

namespace Agafonov.Kamae1973

open Filter Topology

private theorem countBelow_le_cutoff (E : Set ℕ) (N : ℕ) : countBelow E N ≤ N := by
  classical
  unfold countBelow
  exact (Finset.card_filter_le _ _).trans (by simp)

/-- A disagreement ratio below `ε` is a count below `N ε`. -/
private theorem count_le_of_ratio (E : Set ℕ) (N : ℕ) (ε : ℝ)
    (h : (countBelow E N : ℝ) / (N : ℝ) < ε) :
    (countBelow E N : ℝ) ≤ (N : ℝ) * ε := by
  rcases Nat.eq_zero_or_pos N with hN | hN
  · subst hN
    simp [countBelow]
  · have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
    rw [div_lt_iff₀ hNpos] at h
    linarith

/-- Disagreement count of the pasted sequence at a cutoff of `S` in
`[M (m + 1), M (m + 2)]`. -/
private theorem diagonal_disagreement_error {C : Type*}
    (s : ℕ → C) (γ : ℕ → ℕ → C) {M : ℕ → ℕ} (hM : StrictMono M) (S : Set ℕ)
    (hdis : ∀ m N, M m ≤ N → N ∈ S →
      (countBelow {i | s i ≠ γ (m + 1) i} N : ℝ) ≤ (N : ℝ) / ((m : ℝ) + 2))
    (hS : ∀ m, M m ∈ S)
    (hgrow : ∀ m, (m + 2) * (M m + 1) ≤ M (m + 1))
    (m N : ℕ) (hNS : N ∈ S) (h1 : M (m + 1) ≤ N) (h2 : N ≤ M (m + 1 + 1)) :
    (countBelow {i | s i ≠ diagonalPaste hM γ i} N : ℝ) ≤
      3 * ((N : ℝ) / ((m : ℝ) + 2)) := by
  have hmm : M m ≤ M (m + 1) := hM.monotone (Nat.le_succ m)
  have e1 : (countBelow {i | s i ≠ diagonalPaste hM γ i} N : ℝ) ≤
      (countBelow {i | s i ≠ diagonalPaste hM γ i} (M (m + 1)) : ℝ) +
        (countBelow {i | s i ≠ γ (m + 1 + 1) i} N : ℝ) := by
    exact_mod_cast diagonalPaste_disagreement_le hM γ s (m + 1) N h1 h2
  have e2 : (countBelow {i | s i ≠ diagonalPaste hM γ i} (M (m + 1)) : ℝ) ≤
      (countBelow {i | s i ≠ diagonalPaste hM γ i} (M m) : ℝ) +
        (countBelow {i | s i ≠ γ (m + 1) i} (M (m + 1)) : ℝ) := by
    exact_mod_cast diagonalPaste_disagreement_le hM γ s m (M (m + 1)) hmm le_rfl
  have e3 : (countBelow {i | s i ≠ diagonalPaste hM γ i} (M m) : ℝ) ≤ ((M m : ℕ) : ℝ) := by
    exact_mod_cast countBelow_le_cutoff _ _
  have d1 := hdis (m + 1) N h1 hNS
  have d2 := hdis m (M (m + 1)) hmm (hS (m + 1))
  have hd : (0 : ℝ) < (m : ℝ) + 2 := by positivity
  have hgR : ((m : ℝ) + 2) * (((M m : ℕ) : ℝ) + 1) ≤ ((M (m + 1) : ℕ) : ℝ) := by
    exact_mod_cast hgrow m
  have hNR : ((M (m + 1) : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast h1
  have hN0 : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg _
  have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg _
  have hq1 : ((M m : ℕ) : ℝ) ≤ (N : ℝ) / ((m : ℝ) + 2) := by
    rw [le_div_iff₀ hd]
    linarith
  have hq2 : (N : ℝ) / (((m + 1 : ℕ) : ℝ) + 2) ≤ (N : ℝ) / ((m : ℝ) + 2) :=
    div_le_div_of_nonneg_left hN0 hd (by push_cast; linarith)
  have hq4 : ((M (m + 1) : ℕ) : ℝ) / ((m : ℝ) + 2) ≤ (N : ℝ) / ((m : ℝ) + 2) :=
    div_le_div_of_nonneg_right hNR hd.le
  linarith

/-- Kamae (1973), Theorem 1: an ergodic limit profile of `s` along `S` is the
limit law of a stochastic sequence that agrees with `s` outside a set of
density zero along `S`. -/
theorem ergodic_limit_realized_near
    {C : Type*} [Fintype C] [DecidableEq C]
    (s : ℕ → C) (S : Set ℕ) (μ : BlockFamily C)
    (hprofile : IsLimitProfile s S μ)
    (herg : IsErgodicBlockFamily μ) :
    ∃ β : ℕ → C,
      IsStochasticTo β μ ∧
      HasDensityZeroAlong {i : ℕ | s i ≠ β i} S := by
  classical
  obtain ⟨A⟩ : Nonempty (∀ j : ℕ,
      FixedAccuracyApproximation s S μ (j + 1) (1 / ((j : ℝ) + 1))) :=
    ⟨fun j => Classical.choice (exists_fixed_accuracy_approximation s S μ hprofile
      herg (j + 1) (1 / ((j : ℝ) + 1)) (Nat.succ_pos j) (by positivity))⟩
  obtain ⟨γ, hγ⟩ : ∃ γ : ℕ → ℕ → C, ∀ j, γ j = (A j).γ := ⟨fun j => (A j).γ, fun _ => rfl⟩
  have hR : ∀ j : ℕ, ∃ R : ℕ, ∀ N ≥ R, ∀ k ≤ j + 1, ∀ u : Fin k → C,
      |empiricalLaw (γ j) N k u - μ.law k u| < 1 / ((j : ℝ) + 1) := by
    intro j
    rw [hγ j]
    exact eventually_atTop.1 (A j).block_accuracy_eventually
  choose R hR using hR
  have hT : ∀ j : ℕ, ∃ T : ℕ, ∀ N ≥ T, N ∈ S →
      (countBelow {i | s i ≠ γ j i} N : ℝ) / (N : ℝ) < 1 / ((j : ℝ) + 1) := by
    intro j
    rw [hγ j]
    have hbdd : IsBoundedUnder (· ≤ ·) (atTop ⊓ 𝓟 S)
        (fun N : ℕ => (countBelow {i | s i ≠ (A j).γ i} N : ℝ) / (N : ℝ)) := by
      refine isBoundedUnder_of ⟨1, fun N => ?_⟩
      rcases Nat.eq_zero_or_pos N with hN | hN
      · subst hN
        simp
      · have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
        rw [div_le_one hNpos]
        exact_mod_cast countBelow_le_cutoff _ N
    exact eventually_atTop.1 (eventually_inf_principal.1
      (eventually_lt_of_limsup_lt (A j).disagreement_limsup_lt hbdd))
  choose T hT using hT
  obtain ⟨M, hM0, hMs⟩ : ∃ M : ℕ → ℕ, (M 0 ∈ S ∧ R 1 + T 1 < M 0) ∧
      ∀ m, M (m + 1) ∈ S ∧
        (m + 2) * (M m + 1) + R (m + 2) + T (m + 2) < M (m + 1) :=
    ⟨diagonalCuts hprofile.1 (fun m Mm => (m + 2) * (Mm + 1) + R (m + 2) + T (m + 2))
        (R 1 + T 1),
      diagonalCuts_zero _ _ _, fun m => diagonalCuts_succ _ _ _ m⟩
  have hgrow : ∀ m, (m + 2) * (M m + 1) ≤ M (m + 1) := fun m =>
    ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)).trans (hMs m).2.le
  have hMS : ∀ m, M m ∈ S := fun m => by
    cases m with
    | zero => exact hM0.1
    | succ m => exact (hMs m).1
  have hMRT : ∀ m, R (m + 1) ≤ M m ∧ T (m + 1) ≤ M m := fun m => by
    cases m with
    | zero =>
      exact ⟨le_of_lt (lt_of_le_of_lt (Nat.le_add_right _ _) hM0.2),
        le_of_lt (lt_of_le_of_lt (Nat.le_add_left _ _) hM0.2)⟩
    | succ m =>
      have h := (hMs m).2
      exact ⟨le_of_lt (lt_of_le_of_lt
          ((Nat.le_add_left _ _).trans (Nat.le_add_right _ _)) h),
        le_of_lt (lt_of_le_of_lt (Nat.le_add_left _ _) h)⟩
  have hMmono : StrictMono M := by
    refine strictMono_nat_of_lt_succ (fun m => ?_)
    have h := Nat.le_mul_of_pos_left (M m + 1) (by omega : 0 < m + 2)
    calc M m < M m + 1 := Nat.lt_succ_self _
      _ ≤ (m + 2) * (M m + 1) := h
      _ ≤ M (m + 1) := hgrow m
  have hacc : ∀ m N, M m ≤ N → ∀ k ≤ m + 2, ∀ u : Fin k → C,
      |(wordCount (γ (m + 1)) (List.ofFn u) N : ℝ) - (N : ℝ) * μ.law k u| ≤
        (N : ℝ) / ((m : ℝ) + 2) := by
    intro m N hN k hk u
    have h := hR (m + 1) N ((hMRT m).1.trans hN) k hk u
    have h' := count_error_of_empirical (γ (m + 1)) u N (μ.law k u) _ h
    have heq : (N : ℝ) * (1 / (((m + 1 : ℕ) : ℝ) + 1)) = (N : ℝ) / ((m : ℝ) + 2) := by
      push_cast
      ring
    rwa [heq] at h'
  have hdis : ∀ m N, M m ≤ N → N ∈ S →
      (countBelow {i | s i ≠ γ (m + 1) i} N : ℝ) ≤ (N : ℝ) / ((m : ℝ) + 2) := by
    intro m N hN hNS
    have h := hT (m + 1) N ((hMRT m).2.trans hN) hNS
    have h' := count_le_of_ratio _ N _ h
    have heq : (N : ℝ) * (1 / (((m + 1 : ℕ) : ℝ) + 1)) = (N : ℝ) / ((m : ℝ) + 2) := by
      push_cast
      ring
    rwa [heq] at h'
  have hMpos : ∀ m, 0 < M m := fun m => by
    cases m with
    | zero => exact lt_of_le_of_lt (Nat.zero_le _) hM0.2
    | succ m => exact lt_of_le_of_lt (Nat.zero_le _) (hMs m).2
  refine ⟨diagonalPaste hMmono γ, ⟨Set.infinite_univ, fun k u => ?_⟩, ?_⟩
  · have h0 : Tendsto (fun N : ℕ => empiricalLaw (diagonalPaste hMmono γ) N k u - μ.law k u)
        (atTop ⊓ 𝓟 Set.univ) (𝓝 0) := by
      refine tendsto_zero_of_segment_bound hMmono Set.univ _ (2 * (k : ℝ) + 5)
        (by positivity) k (fun m N hm h1 h2 _ => ?_)
      have hNpos : (0 : ℝ) < N := by
        have := hMpos (m + 1)
        exact_mod_cast (show 0 < N by omega)
      have hE := diagonal_block_error μ γ hMmono Set.univ (fun m N h _ => hacc m N h)
        (fun _ => Set.mem_univ _) hgrow m N k u (by omega) (Set.mem_univ N) h1 h2.le
      have heq : empiricalLaw (diagonalPaste hMmono γ) N k u - μ.law k u =
          ((wordCount (diagonalPaste hMmono γ) (List.ofFn u) N : ℝ) -
            (N : ℝ) * μ.law k u) / (N : ℝ) := by
        unfold empiricalLaw
        field_simp
      rw [heq, abs_div, abs_of_pos hNpos, div_le_iff₀ hNpos]
      calc _ ≤ (2 * (k : ℝ) + 5) * ((N : ℝ) / ((m : ℝ) + 2)) := hE
        _ = (2 * (k : ℝ) + 5) / ((m : ℝ) + 2) * (N : ℝ) := by ring
    have := h0.add_const (μ.law k u)
    simp only [sub_add_cancel, zero_add] at this
    exact this
  · refine tendsto_zero_of_segment_bound hMmono S _ 3 (by norm_num) 0
      (fun m N _ h1 h2 hNS => ?_)
    have hNpos : (0 : ℝ) < N := by
      have := hMpos (m + 1)
      exact_mod_cast (show 0 < N by omega)
    have hE := diagonal_disagreement_error s γ hMmono S hdis hMS hgrow m N hNS h1 h2.le
    rw [abs_of_nonneg (by positivity), div_le_iff₀ hNpos]
    calc _ ≤ 3 * ((N : ℝ) / ((m : ℝ) + 2)) := hE
      _ = 3 / ((m : ℝ) + 2) * (N : ℝ) := by ring

end Agafonov.Kamae1973

#print axioms Agafonov.Kamae1973.ergodic_limit_realized_near
