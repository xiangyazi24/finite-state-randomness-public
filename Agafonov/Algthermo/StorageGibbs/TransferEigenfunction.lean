module
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.Algebra.Module.Basic
@[expose] public section

/-!
# A positive transfer eigenfunction from bounded iterates

A normalized transfer operator admits a fixed positive function by
Cesàro averaging its iterates on the constant function. This is the
compactness step in the reverse Gibbs conditional construction for
*Gibbs-generic likelihood ratios*, §2.
-/

namespace Agafonov.Algthermo.StorageGibbs

open Filter Topology
open scoped BigOperators

noncomputable section

/-- A continuous linear operator in the pointwise topology has a positive
fixed function when its iterates on one stay in a fixed positive interval.
Every pointwise multiplicative comparison between two coordinates of
the iterates also holds for the fixed function. -/
theorem transfer_eigenfunction_of_bounded_iterates {X : Type*}
    (L : (X → ℝ) →ₗ[ℝ] (X → ℝ)) (hL : Continuous L)
    (a b : ℝ) (hbound : ∀ n : ℕ, ∀ x : X, a ≤ (L^[n] 1) x ∧ (L^[n] 1) x ≤ b) :
    ∃ h : X → ℝ, L h = h ∧ (∀ x, a ≤ h x ∧ h x ≤ b) ∧
      ∀ x y c, (∀ n : ℕ, (L^[n] 1) x ≤ c * (L^[n] 1) y) → h x ≤ c * h y := by
  let F : ℕ → (X → ℝ) := fun n => L^[n] 1
  let G : ℕ → (X → ℝ) := fun n =>
    ((n+1 : ℕ) : ℝ)⁻¹ • ∑ i ∈ Finset.range (n+1), F i
  let U := Ultrafilter.of (atTop : Filter ℕ)
  have hU : (U : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  let S := {g : X → ℝ | ∀ x, g x ∈ Set.Icc a b}
  have hS : IsCompact S := isCompact_pi_infinite (fun _ => isCompact_Icc)
  have hG (n : ℕ) : G n ∈ S := by
    intro x
    change a ≤ G n x ∧ G n x ≤ b
    simp only [G, Pi.smul_apply, smul_eq_mul, Finset.sum_apply]
    have hN : (0 : ℝ) < (↑(n+1) : ℝ) := by positivity
    constructor
    · have h := Finset.sum_le_sum (s := Finset.range (n+1)) (fun i _ => (hbound i x).1)
      rw [← div_eq_inv_mul]
      apply (le_div_iff₀ hN).mpr
      simpa only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_comm (↑(n+1) : ℝ) a] using h
    · have h := Finset.sum_le_sum (s := Finset.range (n+1)) (fun i _ => (hbound i x).2)
      rw [← div_eq_inv_mul]
      apply (div_le_iff₀ hN).mpr
      simpa only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_comm (↑(n+1) : ℝ) b] using h
  obtain ⟨h, hh, ht⟩ := hS.ultrafilter_le_nhds (U.map G)
    (by
      rw [le_principal_iff]
      change {n : ℕ | G n ∈ S} ∈ (U : Filter ℕ)
      exact Eventually.of_forall hG)
  change Tendsto G (U : Filter ℕ) (𝓝 h) at ht
  have htel (n : ℕ) : L (G n) - G n =
      ((n+1 : ℕ) : ℝ)⁻¹ • (F (n+1)-1) := by
    simp only [G, map_smul, map_sum, ← smul_sub]
    congr 1
    have hf (i : ℕ) : L (F i) = F (i+1) := by simp [F, Function.iterate_succ_apply']
    simp_rw [hf]
    have hsplit := Finset.sum_range_succ' F (n+1)
    rw [Finset.sum_range_succ] at hsplit
    have hfzero : F 0 = 1 := rfl
    rw [hfzero] at hsplit
    have hs : (∑ i ∈ Finset.range (n+1), F (i+1)) =
        (∑ i ∈ Finset.range (n+1), F i) + F (n+1) - 1 := by
      apply eq_sub_iff_add_eq.mpr
      exact hsplit.symm
    rw [hs]
    abel
  have hzero (x : X) : Tendsto (fun n => (L (G n) - G n) x) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => (a-1) / ((n+1 : ℕ) : ℝ)) atTop (𝓝 0) :=
      (tendsto_const_div_atTop_nhds_zero_nat _).comp (tendsto_add_atTop_nat 1)
    have h2 : Tendsto (fun n : ℕ => (b-1) / ((n+1 : ℕ) : ℝ)) atTop (𝓝 0) :=
      (tendsto_const_div_atTop_nhds_zero_nat _).comp (tendsto_add_atTop_nat 1)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le h1 h2 (fun n => ?_) (fun n => ?_)
    · rw [htel, Pi.smul_apply, Pi.sub_apply, Pi.one_apply, smul_eq_mul, ← div_eq_inv_mul]
      exact div_le_div_of_nonneg_right (sub_le_sub_right (hbound (n+1) x).1 _) (Nat.cast_nonneg _)
    · rw [htel, Pi.smul_apply, Pi.sub_apply, Pi.one_apply, smul_eq_mul, ← div_eq_inv_mul]
      exact div_le_div_of_nonneg_right (sub_le_sub_right (hbound (n+1) x).2 _) (Nat.cast_nonneg _)
  have heig : L h = h := by
    funext x
    have hlim := (tendsto_pi_nhds.mp ((hL.tendsto h).comp ht)) x
    have hlim' := (tendsto_pi_nhds.mp ht) x
    have he := tendsto_nhds_unique (hlim.sub hlim') ((hzero x).mono_left hU)
    exact sub_eq_zero.mp he
  refine ⟨h,heig,hh,fun x y c hc => ?_⟩
  refine le_of_tendsto_of_tendsto' ((tendsto_pi_nhds.mp ht) x)
    (((tendsto_pi_nhds.mp ht) y).const_mul c) (fun n => ?_)
  simp only [G, Pi.smul_apply, smul_eq_mul, Finset.sum_apply]
  rw [mul_left_comm c]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => hc i

end

end Agafonov.Algthermo.StorageGibbs
