module
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Topology.Algebra.InfiniteSum.Real
@[expose] public section

/-!
# Limits of first-entrance sums

The first-entrance summation used in the proof of Theorem A in
*Gibbs-generic likelihood ratios*, §3. A uniform summable majorant
controls the moving upper limit in the finite sums.
-/

namespace Agafonov.Algthermo.StorageGibbs

open Filter Topology
open scoped BigOperators

/-- Pointwise limits can pass through the triangular sum of
nonnegative entrance contributions bounded by a summable majorant. -/
theorem entranceSum_tendsto (a : ℕ → ℕ → ℝ) (g L : ℕ → ℝ)
    (hg : Summable g) (ha₀ : ∀ n t, 0 ≤ a n t) (ha₁ : ∀ n t, a n t ≤ g t)
    (hL : ∀ t, Tendsto (fun n => a n t) atTop (𝓝 (L t))) :
    Tendsto (fun n => ∑ t ∈ Finset.range (n+1), a n t)
      atTop (𝓝 (∑' t, L t)) := by
  have hL₀ (t : ℕ) : 0 ≤ L t := ge_of_tendsto (hL t) (Eventually.of_forall fun n => ha₀ n t)
  have hL₁ (t : ℕ) : L t ≤ g t := le_of_tendsto (hL t) (Eventually.of_forall fun n => ha₁ n t)
  have hsum : Summable L := Summable.of_nonneg_of_le hL₀ hL₁ hg
  have hg₀ (t : ℕ) : 0 ≤ g t := (ha₀ 0 t).trans (ha₁ 0 t)
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp hg.hasSum.tendsto_sum_nat (ε/2) (by positivity)
  have htail : (∑' t, g (t+K)) < ε / 2 := by
    have h := hK K le_rfl
    rw [Real.dist_eq] at h
    have he := hg.sum_add_tsum_nat_add K
    have h' := (abs_lt.mp h).1
    linarith only [he, h']
  have htailL₀ : 0 ≤ ∑' t, L (t+K) := tsum_nonneg (fun t => hL₀ _)
  have htailL : (∑' t, L (t+K)) ≤ ∑' t, g (t+K) :=
    ((summable_nat_add_iff K).mpr hsum).tsum_le_tsum (fun t => hL₁ _)
      ((summable_nat_add_iff K).mpr hg)
  have hfinite := tendsto_finsetSum (Finset.range K) (fun t _ => hL t)
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hfinite (ε/2) (by positivity)
  refine ⟨max N K, fun n hn => ?_⟩
  let s := n+1-K
  have hNK : K ≤ n+1 := (le_max_right N K).trans (hn.trans (Nat.le_succ _))
  have hcut : n+1 = K+s := (Nat.add_sub_of_le hNK).symm
  have hsumTail₀ : 0 ≤ ∑ t ∈ Finset.range s, a n (K+t) :=
    Finset.sum_nonneg (fun t _ => ha₀ _ _)
  have hsumTail : (∑ t ∈ Finset.range s, a n (K+t)) ≤ ∑' t, g (t+K) := by
    calc
      _ ≤ ∑ t ∈ Finset.range s, g (t+K) := Finset.sum_le_sum fun t _ => by
        rw [Nat.add_comm t K]
        exact ha₁ _ _
      _ ≤ _ := ((summable_nat_add_iff K).mpr hg).sum_le_tsum _ (fun _ _ => hg₀ _)
  have hfinite' := hN n ((le_max_left _ _).trans hn)
  rw [Real.dist_eq] at hfinite' ⊢
  rw [hcut, Finset.sum_range_add, ← hsum.sum_add_tsum_nat_add K]
  apply abs_lt.mpr
  have hF := abs_lt.mp hfinite'
  constructor <;> linarith only [hF.1, hF.2, htail, htailL₀, htailL, hsumTail₀, hsumTail]

end Agafonov.Algthermo.StorageGibbs
