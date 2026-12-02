import Agafonov.Kamae1973.JoiningMarginals
import Agafonov.Kamae1973.LimitProfiles

/-!
# Marginalization of empirical joining profiles

Convergence of every finite joint block law implies convergence of each
coordinate marginal block law.  The proof uses the finite partition of
joint words by their first or second coordinate and continuity of finite
sums.  This is the one-way marginalization step in Kamae (1973), Theorem 2,
§4.3, p. 129.
-/

namespace Agafonov.Kamae1973

open Filter Topology
open scoped BigOperators

private def hitAt {C : Type*} [DecidableEq C]
    (x : ℕ → C) {n : ℕ} (u : Fin n → C) (i : ℕ) : ℕ :=
  if prefixList (fun j => x (i + j)) n = List.ofFn u then 1 else 0

private theorem wordCount_ofFn_succ {C : Type*} [DecidableEq C]
    (x : ℕ → C) {n : ℕ} (u : Fin n → C) (N : ℕ) :
    wordCount x (List.ofFn u) (N + 1) =
      wordCount x (List.ofFn u) N + hitAt x u N := by
  simp [wordCount, List.range_succ, hitAt, prefixList, eq_comm]

private def pairHitAt {A C : Type*} [DecidableEq A] [DecidableEq C]
    (α : ℕ → A) (β : ℕ → C) {n : ℕ}
    (u : Fin n → A) (v : Fin n → C) (i : ℕ) : ℕ :=
  if prefixList (fun j => (α (i + j), β (i + j))) n =
      List.ofFn (fun j => (u j, v j)) then 1 else 0

private theorem pairPrefix_iff {A C : Type*}
    (α : ℕ → A) (β : ℕ → C) {n : ℕ}
    (u : Fin n → A) (v : Fin n → C) (i : ℕ) :
    prefixList (fun j => (α (i + j), β (i + j))) n =
        List.ofFn (fun j => (u j, v j)) ↔
      (prefixList (fun j => α (i + j)) n = List.ofFn u) ∧
        (prefixList (fun j => β (i + j)) n = List.ofFn v) := by
  change
    List.ofFn (fun j : Fin n => (α (i + j), β (i + j))) =
        List.ofFn (fun j => (u j, v j)) ↔
      (List.ofFn (fun j : Fin n => α (i + j)) = List.ofFn u) ∧
        (List.ofFn (fun j : Fin n => β (i + j)) = List.ofFn v)
  simp only [List.ofFn_inj]
  constructor
  · intro h
    exact
      ⟨funext fun j => congrArg Prod.fst (congrFun h j),
        funext fun j => congrArg Prod.snd (congrFun h j)⟩
  · rintro ⟨hu, hv⟩
    funext j
    exact Prod.ext (congrFun hu j) (congrFun hv j)

private theorem sum_pairHitAt_left
    {A C : Type*} [Fintype C] [DecidableEq A] [DecidableEq C]
    (α : ℕ → A) (β : ℕ → C) {n : ℕ}
    (u : Fin n → A) (i : ℕ) :
    (∑ v : Fin n → C, pairHitAt α β u v i) = hitAt α u i := by
  classical
  simp only [pairHitAt, pairPrefix_iff]
  by_cases hα : prefixList (fun j => α (i + j)) n = List.ofFn u
  · let v₀ : Fin n → C := fun j => β (i + j)
    have hv₀ : prefixList (fun j => β (i + j)) n = List.ofFn v₀ := rfl
    have hv (v : Fin n → C) :
        (prefixList (fun j => β (i + j)) n = List.ofFn v) ↔ v = v₀ := by
      rw [hv₀, List.ofFn_inj]
      exact eq_comm
    simp [hitAt, hα, hv]
  · simp [hitAt, hα]

private theorem sum_pairHitAt_right
    {A C : Type*} [Fintype A] [DecidableEq A] [DecidableEq C]
    (α : ℕ → A) (β : ℕ → C) {n : ℕ}
    (v : Fin n → C) (i : ℕ) :
    (∑ u : Fin n → A, pairHitAt α β u v i) = hitAt β v i := by
  classical
  simp only [pairHitAt, pairPrefix_iff]
  by_cases hβ : prefixList (fun j => β (i + j)) n = List.ofFn v
  · let u₀ : Fin n → A := fun j => α (i + j)
    have hu₀ : prefixList (fun j => α (i + j)) n = List.ofFn u₀ := rfl
    have hu (u : Fin n → A) :
        (prefixList (fun j => α (i + j)) n = List.ofFn u) ↔ u = u₀ := by
      rw [hu₀, List.ofFn_inj]
      exact eq_comm
    simp [hitAt, hβ, hu]
  · simp [hitAt, hβ]

private theorem wordCount_pair_sum_left
    {A C : Type*} [Fintype C] [DecidableEq A] [DecidableEq C]
    (α : ℕ → A) (β : ℕ → C) {n : ℕ}
    (u : Fin n → A) (N : ℕ) :
    (∑ v : Fin n → C,
      wordCount (fun i => (α i, β i))
        (List.ofFn (fun j => (u j, v j))) N) =
      wordCount α (List.ofFn u) N := by
  classical
  induction N with
  | zero =>
      simp [wordCount]
  | succ N ih =>
      calc
        (∑ v : Fin n → C,
            wordCount (fun i => (α i, β i))
              (List.ofFn (fun j => (u j, v j))) (N + 1)) =
            ∑ v : Fin n → C,
              (wordCount (fun i => (α i, β i))
                (List.ofFn (fun j => (u j, v j))) N +
                pairHitAt α β u v N) := by
          apply Finset.sum_congr rfl
          intro v _
          exact wordCount_ofFn_succ (fun i => (α i, β i))
            (fun j => (u j, v j)) N
        _ = wordCount α (List.ofFn u) N + hitAt α u N := by
          rw [Finset.sum_add_distrib, ih, sum_pairHitAt_left]
        _ = wordCount α (List.ofFn u) (N + 1) :=
          (wordCount_ofFn_succ α u N).symm

private theorem wordCount_pair_sum_right
    {A C : Type*} [Fintype A] [DecidableEq A] [DecidableEq C]
    (α : ℕ → A) (β : ℕ → C) {n : ℕ}
    (v : Fin n → C) (N : ℕ) :
    (∑ u : Fin n → A,
      wordCount (fun i => (α i, β i))
        (List.ofFn (fun j => (u j, v j))) N) =
      wordCount β (List.ofFn v) N := by
  classical
  induction N with
  | zero =>
      simp [wordCount]
  | succ N ih =>
      calc
        (∑ u : Fin n → A,
            wordCount (fun i => (α i, β i))
              (List.ofFn (fun j => (u j, v j))) (N + 1)) =
            ∑ u : Fin n → A,
              (wordCount (fun i => (α i, β i))
                (List.ofFn (fun j => (u j, v j))) N +
                pairHitAt α β u v N) := by
          apply Finset.sum_congr rfl
          intro u _
          exact wordCount_ofFn_succ (fun i => (α i, β i))
            (fun j => (u j, v j)) N
        _ = wordCount β (List.ofFn v) N + hitAt β v N := by
          rw [Finset.sum_add_distrib, ih, sum_pairHitAt_right]
        _ = wordCount β (List.ofFn v) (N + 1) :=
          (wordCount_ofFn_succ β v N).symm

private theorem empiricalLaw_pair_sum_left
    {A C : Type*} [Fintype C] [DecidableEq A] [DecidableEq C]
    (α : ℕ → A) (β : ℕ → C) (N n : ℕ) (u : Fin n → A) :
    empiricalLaw α N n u =
      ∑ v : Fin n → C,
        empiricalLaw (fun i => (α i, β i)) N n
          (fun j => (u j, v j)) := by
  classical
  simp only [empiricalLaw, div_eq_mul_inv]
  rw [← Finset.sum_mul, ← Nat.cast_sum, wordCount_pair_sum_left]

private theorem empiricalLaw_pair_sum_right
    {A C : Type*} [Fintype A] [DecidableEq A] [DecidableEq C]
    (α : ℕ → A) (β : ℕ → C) (N n : ℕ) (v : Fin n → C) :
    empiricalLaw β N n v =
      ∑ u : Fin n → A,
        empiricalLaw (fun i => (α i, β i)) N n
          (fun j => (u j, v j)) := by
  classical
  simp only [empiricalLaw, div_eq_mul_inv]
  rw [← Finset.sum_mul, ← Nat.cast_sum, wordCount_pair_sum_right]

/-- Joint empirical convergence implies convergence of both coordinate
marginals.  This is the one-way marginalization implication in Kamae (1973),
Theorem 2, §4.3, p. 129. -/
theorem pair_limit_implies_marginals
    {A C : Type*} [Fintype A] [Fintype C]
    [DecidableEq A] [DecidableEq C]
    (α : ℕ → A) (β : ℕ → C) (S : Set ℕ)
    (ν : BlockFamily (A × C)) :
    IsLimitProfile (fun i => (α i, β i)) S ν →
      IsLimitProfile α S (firstMarginal ν) ∧
      IsLimitProfile β S (secondMarginal ν) := by
  intro hpair
  constructor
  · refine ⟨hpair.1, ?_⟩
    intro n u
    have hsum :
        Tendsto
          (fun N : ℕ => ∑ v : Fin n → C,
            empiricalLaw (fun i => (α i, β i)) N n
              (fun j => (u j, v j)))
          (atTop ⊓ Filter.principal S)
          (nhds (∑ v : Fin n → C,
            ν.law n (fun j => (u j, v j)))) :=
      tendsto_finsetSum (Finset.univ : Finset (Fin n → C))
        (fun v _ => hpair.2 n (fun j => (u j, v j)))
    have htarget :
        (∑ v : Fin n → C, ν.law n (fun j => (u j, v j))) =
          (firstMarginal ν).law n u := by
      rw [firstMarginal_law]
      rfl
    rw [htarget] at hsum
    have heq :
        (fun N : ℕ => empiricalLaw α N n u) =
          (fun N : ℕ => ∑ v : Fin n → C,
            empiricalLaw (fun i => (α i, β i)) N n
              (fun j => (u j, v j))) := by
      funext N
      exact empiricalLaw_pair_sum_left α β N n u
    rw [heq]
    exact hsum
  · refine ⟨hpair.1, ?_⟩
    intro n v
    have hsum :
        Tendsto
          (fun N : ℕ => ∑ u : Fin n → A,
            empiricalLaw (fun i => (α i, β i)) N n
              (fun j => (u j, v j)))
          (atTop ⊓ Filter.principal S)
          (nhds (∑ u : Fin n → A,
            ν.law n (fun j => (u j, v j)))) :=
      tendsto_finsetSum (Finset.univ : Finset (Fin n → A))
        (fun u _ => hpair.2 n (fun j => (u j, v j)))
    have htarget :
        (∑ u : Fin n → A, ν.law n (fun j => (u j, v j))) =
          (secondMarginal ν).law n v := by
      rw [secondMarginal_law]
      rfl
    rw [htarget] at hsum
    have heq :
        (fun N : ℕ => empiricalLaw β N n v) =
          (fun N : ℕ => ∑ u : Fin n → A,
            empiricalLaw (fun i => (α i, β i)) N n
              (fun j => (u j, v j))) := by
      funext N
      exact empiricalLaw_pair_sum_right α β N n v
    rw [heq]
    exact hsum

end Agafonov.Kamae1973

#print axioms Agafonov.Kamae1973.pair_limit_implies_marginals
