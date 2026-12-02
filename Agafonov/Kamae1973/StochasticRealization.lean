import Agafonov.Kamae1973.JoiningRealization
import Agafonov.Kamae1973.JoiningMarginals

/-!
# Kakutani's generic-point corollary

Kamae (1973), Corollary to Theorem 2, §4.4 of the proof plan: every
consistent, normalized, shift-invariant block family `μ` on a finite
alphabet is the limit law of some sequence along all cutoffs.

The proof joins `μ` with the one-letter alphabet `Unit`. The constant
sequence has the trivial second marginal as its limit profile along all
cutoffs, so the nonergodic clause of Theorem 2 lifts it to a pair sequence
with limit profile the joining; its first coordinate is stochastic to the
first marginal, which is `μ`.
-/

namespace Agafonov.Kamae1973

open Filter Topology

/-- The joining of `μ` with the one-letter alphabet: the law of a pair word
is the `μ`-law of its first coordinates. -/
noncomputable def unitJoining {C : Type*} [Fintype C] (μ : BlockFamily C) :
    BlockFamily (C × Unit) where
  law n w := μ.law n (fun i => (w i).1)
  nonneg n w := μ.nonneg n _
  normalized n := by
    rw [← μ.normalized n]
    exact Fintype.sum_equiv
      (Equiv.arrowCongr (Equiv.refl (Fin n)) (Equiv.prodPUnit C)) _ _
      (fun _ => rfl)
  prefix_consistent n w := by
    rw [Fintype.sum_prod_type, ← μ.prefix_consistent n]
    refine Finset.sum_congr rfl (fun c _ => ?_)
    rw [Fintype.sum_unique]
    congr 1
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp
    · simp
  shift_invariant n w := by
    rw [Fintype.sum_prod_type, ← μ.shift_invariant n]
    refine Finset.sum_congr rfl (fun c _ => ?_)
    rw [Fintype.sum_unique]
    congr 1
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp
    · simp

/-- The first marginal of `unitJoining μ` is `μ`. -/
theorem firstMarginal_unitJoining_law {C : Type*} [Fintype C]
    (μ : BlockFamily C) (n : ℕ) (u : Fin n → C) :
    (firstMarginal (unitJoining μ)).law n u = μ.law n u := by
  rw [firstMarginal_law]
  unfold BlockFamily.fst
  rw [Fintype.sum_unique]
  rfl

/-- The second marginal of `unitJoining μ` gives every `Unit` word mass one. -/
theorem secondMarginal_unitJoining_law {C : Type*} [Fintype C]
    (μ : BlockFamily C) (n : ℕ) (v : Fin n → Unit) :
    (secondMarginal (unitJoining μ)).law n v = 1 := by
  rw [secondMarginal_law, ← μ.normalized n]
  rfl

/-- The constant `Unit` sequence has the second marginal of `unitJoining μ`
as its limit profile along all cutoffs. -/
theorem unit_limitProfile {C : Type*} [Fintype C] (μ : BlockFamily C) :
    IsLimitProfile (fun _ : ℕ => ()) Set.univ (secondMarginal (unitJoining μ)) := by
  refine ⟨Set.infinite_univ, fun n w => ?_⟩
  rw [secondMarginal_unitJoining_law]
  refine tendsto_const_nhds.congr' ?_
  have hev : ∀ᶠ N : ℕ in atTop ⊓ 𝓟 Set.univ, 1 ≤ N :=
    (eventually_ge_atTop 1).filter_mono inf_le_left
  filter_upwards [hev] with N hN
  have hcount : wordCount (fun _ : ℕ => ()) (List.ofFn w) N = N := by
    unfold wordCount
    rw [List.countP_eq_length.2 (fun i _ => ?_), List.length_range]
    rw [decide_eq_true_iff, List.length_ofFn]
    exact List.ext_get (by simp [prefixList]) (fun _ _ _ => rfl)
  unfold empiricalLaw
  rw [hcount, div_self (by exact_mod_cast (by omega : N ≠ 0))]

/-- Kakutani's corollary from a joining lift of the constant `Unit`
sequence. -/
theorem stochastic_of_unit_lift {C : Type*} [Fintype C] [DecidableEq C]
    (μ : BlockFamily C) (α : ℕ → C)
    (hα : IsLimitProfile (fun i => (α i, ())) Set.univ (unitJoining μ)) :
    IsStochasticTo α μ := by
  have h := (pair_limit_implies_marginals α (fun _ => ()) Set.univ
    (unitJoining μ) hα).1
  refine ⟨h.1, fun n w => ?_⟩
  have := h.2 n w
  rwa [firstMarginal_unitJoining_law] at this

/-- Kamae (1973), Corollary to Theorem 2 (Kakutani): every consistent,
normalized, shift-invariant block family on a finite alphabet is the limit
law of some sequence along all cutoffs. -/
theorem exists_stochastic_realization
    {C : Type*} [Fintype C] [DecidableEq C]
    (μ : BlockFamily C) :
    ∃ x : ℕ → C, IsStochasticTo x μ := by
  obtain ⟨α, hα⟩ := joining_lift_along (unitJoining μ) (fun _ => ()) Set.univ
    (unit_limitProfile μ)
  exact ⟨α, stochastic_of_unit_lift μ α hα⟩

end Agafonov.Kamae1973

#print axioms Agafonov.Kamae1973.exists_stochastic_realization
