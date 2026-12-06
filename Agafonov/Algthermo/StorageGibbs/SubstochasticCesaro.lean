module
public import Agafonov.Algthermo.StorageGibbs.TransientMass
@[expose] public section

/-!
# Cesàro bounds for a substochastic hidden transition

The discriminator in *Gibbs-generic likelihood ratios*, §3, needs
a uniform upper mean for finite blocks. Every Cesàro accumulation
row is a stationary subprobability row, so a bound for all stationary
subprobability rows transfers to the block means.
-/

namespace Agafonov.Algthermo.StorageGibbs

open Filter Topology
open scoped BigOperators Matrix

noncomputable section

variable {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
  (hA : ∀ i j, 0 ≤ A i j) (hRow : ∀ i, (∑ j, A i j) ≤ 1)

include hA hRow

/-- A substochastic matrix retains its row bound at every power. -/
theorem substochastic_pow_rowSum (n : ℕ) (i : Fin d) : (∑ j, (A^n) i j) ≤ 1 := by
  induction n generalizing i with
  | zero => simp [Matrix.one_apply]
  | succ n ih =>
      rw [pow_succ, ← mul_one (1 : ℝ)]
      exact matrix_rowSum_mul_le (fun i j => Matrix.pow_apply_nonneg hA n i j) ih hRow zero_le_one i

private theorem substochastic_pow_entry_le (n : ℕ) (i j : Fin d) : (A^n) i j ≤ 1 :=
  (Finset.single_le_sum (fun k _ => Matrix.pow_apply_nonneg hA n i k) (Finset.mem_univ j)).trans
    (substochastic_pow_rowSum A hA hRow n i)

/-- The average of substochastic rows stays in the subprobability simplex. -/
theorem substochastic_cesaroRow_bounds (i : Fin d) (n : ℕ) :
    (∀ j, 0 ≤ FiniteMarkov.cesaroRow A i n j) ∧ (∑ j, FiniteMarkov.cesaroRow A i n j) ≤ 1 := by
  constructor
  · intro j
    exact div_nonneg (Finset.sum_nonneg fun k _ => Matrix.pow_apply_nonneg hA k i j) (by positivity)
  · unfold FiniteMarkov.cesaroRow
    rw [← Finset.sum_div, Finset.sum_comm]
    apply (div_le_iff₀ (show 0 < (n : ℝ)+1 by positivity)).mpr
    simpa only [one_mul, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, Nat.cast_add,
      Nat.cast_one] using Finset.sum_le_sum (s := Finset.range (n+1)) (fun k _ =>
        substochastic_pow_rowSum A hA hRow k i)

/-- A strict violation of a stationary score bound eventually disappears
from all the finite Cesàro expectations. -/
theorem substochastic_cesaroRow_eventually_lt (f : Fin d → ℝ) (m : ℝ)
    (hStationary : ∀ v : Fin d → ℝ, (∀ i, 0 ≤ v i) → (∑ i, v i) ≤ 1 →
      v ᵥ* A = v → dotProduct v f ≤ m)
    (ε : ℝ) (hε : 0 < ε) (q : Fin d) :
    ∀ᶠ n : ℕ in atTop, dotProduct (FiniteMarkov.cesaroRow A q n) f < m+ε := by
  by_contra h
  rw [eventually_atTop] at h
  push Not at h
  choose u hu hv using h
  have htU : Tendsto u atTop atTop := tendsto_atTop_mono (fun k => hu k) tendsto_id
  let S : Set (Fin d → ℝ) := {v | ∀ j, v j ∈ Set.Icc 0 1}
  have hS : IsCompact S := isCompact_pi_infinite (fun _ : Fin d => isCompact_Icc)
  have hmem (n : ℕ) : FiniteMarkov.cesaroRow A q (u n) ∈ S := by
    intro j
    obtain ⟨h₀,h₁⟩ := substochastic_cesaroRow_bounds A hA hRow q (u n)
    exact ⟨h₀ j,(Finset.single_le_sum (fun k _ => h₀ k) (Finset.mem_univ j)).trans h₁⟩
  obtain ⟨v,hvS,z,hz,hT⟩ := hS.tendsto_subseq hmem
  have hIndex : Tendsto (fun n => u (z n)) atTop atTop := htU.comp hz.tendsto_atTop
  have hnon (j : Fin d) : 0 ≤ v j := (hvS j).1
  have hsum : (∑ j, v j) ≤ 1 := by
    have h := tendsto_finsetSum Finset.univ (fun j _ => hT.apply_nhds j)
    exact le_of_tendsto' h (fun n => (substochastic_cesaroRow_bounds A hA hRow q _).2)
  have hstat : v ᵥ* A = v := by
    funext j
    have htI := tendsto_finsetSum Finset.univ (fun i _ => (hT.apply_nhds i).mul_const (A i j))
    have hd := htI.sub (hT.apply_nhds j)
    have hzero : Tendsto (fun n : ℕ =>
        (FiniteMarkov.cesaroRow A q n ᵥ* A) j - FiniteMarkov.cesaroRow A q n j) atTop (𝓝 0) := by
      have hi : Tendsto (fun n : ℕ => (1:ℝ)/(n+1)) atTop (𝓝 0) := by
        simpa only [Function.comp_def, Nat.cast_add, Nat.cast_one] using
          (tendsto_const_div_atTop_nhds_zero_nat (1:ℝ)).comp (tendsto_add_atTop_nat 1)
      apply squeeze_zero_norm' (Eventually.of_forall fun n => ?_) hi
      rw [FiniteMarkov.cesaroRow_defect, Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : (0:ℝ) < n+1)]
      apply div_le_div_of_nonneg_right _ (by positivity)
      have he := substochastic_pow_entry_le A hA hRow (n+1) q j
      have hn := Matrix.pow_apply_nonneg hA (n+1) q j
      by_cases hq : q = j
      · rw [Matrix.one_apply, ite_eq_left hq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr he)]
        linarith only [hn]
      · rw [Matrix.one_apply, ite_eq_right hq, sub_zero, abs_of_nonneg hn]
        exact he
    have he := tendsto_nhds_unique hd (hzero.comp hIndex)
    exact sub_eq_zero.mp he
  have hTf := tendsto_finsetSum Finset.univ (fun j _ => (hT.apply_nhds j).mul_const (f j))
  have hbad : m+ε ≤ dotProduct v f :=
    ge_of_tendsto' hTf (fun n => hv (z n))
  linarith only [hbad,hStationary v hnon hsum hstat,hε]

end

end Agafonov.Algthermo.StorageGibbs
