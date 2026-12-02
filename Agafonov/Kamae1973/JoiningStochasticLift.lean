import Agafonov.Kamae1973.JoiningRealization
import Agafonov.Kamae1973.ErgodicRealization
import Agafonov.Kamae1973.MarginalProfiles
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Ergodic first-marginal joining lift

Kamae (1973), Theorem 2, strengthened clause (§4.3 of the proof plan): when
the first marginal of the joining `ν` is ergodic, the lift of `β` can be
chosen with a first coordinate that is stochastic to that marginal.

The lift of the nonergodic clause has first coordinate with limit profile the
first marginal along `S`; Theorem 1 replaces it by a stochastic sequence that
differs from it on a set of density zero along `S`. A change on such a set
does not move any limit profile along `S`, which is
`isLimitProfile_of_densityZero_change` below.
-/

namespace Agafonov.Kamae1973

open Filter Topology

/-- Counting below `N + j` adds at most `j` to the count below `N`. -/
private theorem countBelow_add_le (E : Set ℕ) (N j : ℕ) :
    countBelow E (N + j) ≤ countBelow E N + j := by
  classical
  induction j with
  | zero => simp
  | succ j ih =>
    have h1 : countBelow E (N + j + 1) ≤ countBelow E (N + j) + 1 := by
      unfold countBelow
      rw [Finset.range_add_one, Finset.filter_insert]
      split_ifs
      · convert Finset.card_insert_le _ _
      · exact Nat.le_succ _
    rw [← add_assoc]
    omega

/-- The starts below `N` whose length-`k` windows in `x` and `y` differ number
at most `k` times the count of disagreements below `N + k`. -/
private theorem window_change_card_le {C : Type*} [DecidableEq C]
    (x y : ℕ → C) (k N : ℕ) :
    ((Finset.range N).filter (fun i => wordAt x i k ≠ wordAt y i k)).card ≤
      k * (countBelow {i | x i ≠ y i} N + k) := by
  classical
  have hsub : (Finset.range N).filter (fun i => wordAt x i k ≠ wordAt y i k) ⊆
      (Finset.range k).biUnion
        (fun j => (Finset.range N).filter (fun i => x (i + j) ≠ y (i + j))) := by
    intro i hi
    rw [Finset.mem_filter] at hi
    rw [Finset.mem_biUnion]
    by_contra hcon
    apply hi.2
    funext j
    by_contra hne
    exact hcon ⟨j, Finset.mem_range.2 j.2, Finset.mem_filter.2 ⟨hi.1, hne⟩⟩
  have hpiece : ∀ j ∈ Finset.range k,
      ((Finset.range N).filter (fun i => x (i + j) ≠ y (i + j))).card ≤
        countBelow {i | x i ≠ y i} N + k := by
    intro j hj
    have hjk : j ≤ k := (Finset.mem_range.1 hj).le
    have hinj : ((Finset.range N).filter (fun i => x (i + j) ≠ y (i + j))).card ≤
        countBelow {i | x i ≠ y i} (N + j) := by
      unfold countBelow
      refine Finset.card_le_card_of_injOn (fun i => i + j) ?_ ?_
      · intro i hi
        rw [Finset.coe_filter, Set.mem_setOf_eq, Finset.mem_range] at hi
        rw [Finset.coe_filter, Set.mem_setOf_eq, Finset.mem_range]
        exact ⟨Nat.add_lt_add_right hi.1 j, hi.2⟩
      · intro a _ b _ hab
        simpa using hab
    have := countBelow_add_le {i | x i ≠ y i} N j
    omega
  calc _ ≤ _ := Finset.card_le_card hsub
    _ ≤ ∑ j ∈ Finset.range k,
          ((Finset.range N).filter (fun i => x (i + j) ≠ y (i + j))).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ _j ∈ Finset.range k, (countBelow {i | x i ≠ y i} N + k) :=
        Finset.sum_le_sum hpiece
    _ = k * (countBelow {i | x i ≠ y i} N + k) := by
        rw [Finset.sum_const, Finset.card_range, smul_eq_mul]

/-- The word counts of `x` and `y` below `N` differ by at most the number of
starts whose windows differ. -/
private theorem wordCount_change_le {C : Type*} [DecidableEq C]
    (x y : ℕ → C) {k : ℕ} (u : Fin k → C) (N : ℕ) :
    wordCount y (List.ofFn u) N ≤ wordCount x (List.ofFn u) N +
      ((Finset.range N).filter (fun i => wordAt x i k ≠ wordAt y i k)).card := by
  classical
  rw [wordCount_ofFn_eq_card, wordCount_ofFn_eq_card]
  refine (Finset.card_le_card ?_).trans (Finset.card_union_le _ _)
  intro i hi
  rw [Finset.mem_filter] at hi
  rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
  by_cases h : wordAt x i k = wordAt y i k
  · exact Or.inl ⟨hi.1, h.trans hi.2⟩
  · exact Or.inr ⟨hi.1, h⟩

/-- Changing a sequence on a set of density zero along `S` does not change
its limit profile along `S` (Kamae 1973, proof of Theorem 2, p. 129). -/
theorem isLimitProfile_of_densityZero_change
    {C : Type*} [Fintype C] [DecidableEq C]
    (x y : ℕ → C) (S : Set ℕ) (μ : BlockFamily C)
    (hx : IsLimitProfile x S μ)
    (hD : HasDensityZeroAlong {i | x i ≠ y i} S) :
    IsLimitProfile y S μ := by
  classical
  refine ⟨hx.1, fun k u => ?_⟩
  have hbound : ∀ N : ℕ, |empiricalLaw y N k u - empiricalLaw x N k u| ≤
      (k : ℝ) * ((countBelow {i | x i ≠ y i} N : ℝ) / (N : ℝ)) +
        (k : ℝ) * (k : ℝ) / (N : ℝ) := by
    intro N
    have hc := window_change_card_le x y k N
    have hyx := wordCount_change_le x y u N
    have hxy := wordCount_change_le y x u N
    have hsymm : ((Finset.range N).filter (fun i => wordAt y i k ≠ wordAt x i k)) =
        ((Finset.range N).filter (fun i => wordAt x i k ≠ wordAt y i k)) :=
      Finset.filter_congr (fun _ _ => ne_comm)
    rw [hsymm] at hxy
    have hcnt : |(wordCount y (List.ofFn u) N : ℝ) - (wordCount x (List.ofFn u) N : ℝ)| ≤
        (k : ℝ) * (countBelow {i | x i ≠ y i} N : ℝ) + (k : ℝ) * (k : ℝ) := by
      have hcR : (((Finset.range N).filter
          (fun i => wordAt x i k ≠ wordAt y i k)).card : ℝ) ≤
          (k : ℝ) * (countBelow {i | x i ≠ y i} N : ℝ) + (k : ℝ) * (k : ℝ) := by
        have := (Nat.cast_le (α := ℝ)).2 hc
        push_cast at this
        linarith
      have h1 := (Nat.cast_le (α := ℝ)).2 hyx
      have h2 := (Nat.cast_le (α := ℝ)).2 hxy
      push_cast at h1 h2
      rw [abs_le]
      constructor <;> linarith
    unfold empiricalLaw
    rcases Nat.eq_zero_or_pos N with hN | hN
    · subst hN
      simp
    · have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
      rw [← sub_div, abs_div, abs_of_pos hNpos, mul_div_assoc', ← add_div]
      exact div_le_div_of_nonneg_right hcnt hNpos.le
  have hzero : Tendsto (fun N : ℕ =>
      (k : ℝ) * ((countBelow {i | x i ≠ y i} N : ℝ) / (N : ℝ)) +
        (k : ℝ) * (k : ℝ) / (N : ℝ)) (atTop ⊓ 𝓟 S) (𝓝 0) := by
    have h1 : Tendsto (fun N : ℕ => (k : ℝ) * (k : ℝ) / (N : ℝ))
        (atTop ⊓ 𝓟 S) (𝓝 0) :=
      (tendsto_const_div_atTop_nhds_zero_nat _).mono_left inf_le_left
    simpa using (hD.const_mul (k : ℝ)).add h1
  have hdiff : Tendsto (fun N : ℕ => empiricalLaw y N k u - empiricalLaw x N k u)
      (atTop ⊓ 𝓟 S) (𝓝 0) :=
    squeeze_zero_norm (fun N => by rw [Real.norm_eq_abs]; exact hbound N) hzero
  simpa using (hx.2 k u).add hdiff

/-- Kamae (1973), Theorem 2, strengthened clause: when the first marginal of
the joining is ergodic, the lift can be chosen with a first coordinate that is
stochastic to that marginal. -/
theorem joining_lift_along_stochastic
    {A C : Type*} [Fintype A] [Fintype C]
    [DecidableEq A] [DecidableEq C]
    (ν : BlockFamily (A × C)) (β : ℕ → C) (S : Set ℕ)
    (hβ : IsLimitProfile β S (secondMarginal ν))
    (herg : IsErgodicBlockFamily (firstMarginal ν)) :
    ∃ α : ℕ → A,
      IsStochasticTo α (firstMarginal ν) ∧
      IsLimitProfile (fun i => (α i, β i)) S ν := by
  obtain ⟨α', hα'⟩ := joining_lift_along ν β S hβ
  have h1 := (pair_limit_implies_marginals α' β S ν hα').1
  obtain ⟨α, hαst, hD⟩ := ergodic_limit_realized_near α' S (firstMarginal ν) h1 herg
  refine ⟨α, hαst, ?_⟩
  refine isLimitProfile_of_densityZero_change (fun i => (α' i, β i)) (fun i => (α i, β i))
    S ν hα' ?_
  have hset : {i | (α' i, β i) ≠ (α i, β i)} = {i | α' i ≠ α i} := by
    ext i
    simp [Prod.ext_iff]
  rw [hset]
  exact hD

end Agafonov.Kamae1973

#print axioms Agafonov.Kamae1973.isLimitProfile_of_densityZero_change
#print axioms Agafonov.Kamae1973.joining_lift_along_stochastic
