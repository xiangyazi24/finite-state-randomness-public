import Agafonov.Kamae1973.CylinderAverageMoments
import Agafonov.Kamae1973.CesaroDoubleAverage
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Finite-cylinder mean-ergodic equivalence

A block family satisfies the Cesàro cylinder-correlation criterion of
ergodicity exactly when, for every cylinder, the empirical cylinder frequency
over the first `N` starts converges in mean square to the cylinder mass.
Kamae (1973), §1.1.

Forward: the squared deviation is the double Cesàro mean of the self-pair
masses minus the squared mass (`cylinderL2DeviationSq_eq_pair`), and double
Cesàro means converge with the single ones (`cesaro_double_average_tendsto`).
Backward: the Cesàro mean of the pair masses of `u` and `v`, minus the
product of the masses, is the expectation of the `u`-indicator times the
deviation of the `v`-average (`cylinder_cross_moment`), bounded by the
square root of the squared deviation (weighted Cauchy–Schwarz).
-/

namespace Agafonov.Kamae1973

open Filter Topology

private theorem weighted_cauchy_schwarz {ι : Type*} [Fintype ι]
    (w a b : ι → ℝ) (hw : ∀ i, 0 ≤ w i) :
    (∑ i, w i * (a i * b i)) ^ 2 ≤
      (∑ i, w i * a i ^ 2) * (∑ i, w i * b i ^ 2) := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun i => Real.sqrt (w i) * a i) (fun i => Real.sqrt (w i) * b i)
  have hs : ∀ i, Real.sqrt (w i) * Real.sqrt (w i) = w i :=
    fun i => Real.mul_self_sqrt (hw i)
  have e1 : ∀ i, Real.sqrt (w i) * a i * (Real.sqrt (w i) * b i) =
      w i * (a i * b i) := fun i => by linear_combination (a i * b i) * hs i
  have e2 : ∀ i, (Real.sqrt (w i) * a i) ^ 2 = w i * a i ^ 2 :=
    fun i => by linear_combination (a i ^ 2) * hs i
  have e3 : ∀ i, (Real.sqrt (w i) * b i) ^ 2 = w i * b i ^ 2 :=
    fun i => by linear_combination (b i ^ 2) * hs i
  simp only [e1, e2, e3] at h
  exact h

/-- Kamae (1973), §1.1: the cylinder-correlation criterion of ergodicity is
equivalent to mean-square convergence of every empirical cylinder
frequency. -/
theorem ergodic_corr_iff_mean_ergodic
    {C : Type*} [Fintype C] (μ : BlockFamily C) :
    IsErgodicBlockFamily μ ↔
      ∀ r : ℕ, ∀ u : Fin r → C,
        Filter.Tendsto
          (fun N : ℕ => cylinderL2DeviationSq μ r u N)
          Filter.atTop (𝓝 0) := by
  classical
  constructor
  · intro hμ r u
    have hd := cesaro_double_average_tendsto (fun k => cylinderPairMass μ u u k)
      (μ.law r u * μ.law r u) (hμ r r u u)
    have hlim := hd.sub_const (μ.law r u ^ 2)
    rw [show μ.law r u * μ.law r u - μ.law r u ^ 2 = 0 by ring] at hlim
    refine hlim.congr' (Filter.eventually_atTop.2 ⟨1, fun N hN => ?_⟩)
    exact (cylinderL2DeviationSq_eq_pair μ r u hN).symm
  · intro hdev r s u v
    have hsq := (hdev s v).sqrt
    rw [Real.sqrt_zero] at hsq
    have hbound : ∀ᶠ N : ℕ in atTop,
        ‖(∑ k ∈ Finset.range N, cylinderPairMass μ u v k) / (N : ℝ) -
            μ.law r u * μ.law s v‖ ≤
          Real.sqrt (cylinderL2DeviationSq μ s v N) := by
      refine Filter.eventually_atTop.2 ⟨1, fun N hN => ?_⟩
      rw [Real.norm_eq_abs]
      apply Real.abs_le_sqrt
      have hcross := cylinder_cross_moment μ u v (N := N) hN
      have hmass := cylinder_prefix_indicator_mass μ u (N + s)
      have hext := cylinder_extend_deviation μ r s v N
      have hE : (∑ k ∈ Finset.range N, cylinderPairMass μ u v k) / (N : ℝ) -
            μ.law r u * μ.law s v =
          ∑ w : Fin (r + (N + s)) → C, μ.law (r + (N + s)) w *
            ((if ∀ j : Fin r, w (Fin.castLE (Nat.le_add_right r (N + s)) j) = u j
              then (1 : ℝ) else 0) *
              (cylinderAverageMass s v N
                (fun t => w (Fin.castLE (Nat.le_add_left (N + s) r) t)) -
                μ.law s v)) := by
        rw [← hcross, ← hmass, Finset.sum_mul, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl (fun w _ => ?_)
        ring
      rw [hE, ← hext]
      refine (weighted_cauchy_schwarz _ _ _ (μ.nonneg _)).trans ?_
      have h1 : ∑ w : Fin (r + (N + s)) → C, μ.law (r + (N + s)) w *
          (if ∀ j : Fin r, w (Fin.castLE (Nat.le_add_right r (N + s)) j) = u j
            then (1 : ℝ) else 0) ^ 2 ≤ 1 := by
        refine le_trans (Finset.sum_le_sum (fun w _ => ?_))
          (μ.normalized (r + (N + s))).le
        have hle : (if ∀ j : Fin r, w (Fin.castLE (Nat.le_add_right r (N + s)) j) = u j
            then (1 : ℝ) else 0) ^ 2 ≤ 1 := by
          split_ifs <;> norm_num
        exact mul_le_of_le_one_right (μ.nonneg _ w) hle
      have h2 : 0 ≤ ∑ w : Fin (r + (N + s)) → C, μ.law (r + (N + s)) w *
          (cylinderAverageMass s v N
            (fun t => w (Fin.castLE (Nat.le_add_left (N + s) r) t)) -
            μ.law s v) ^ 2 :=
        Finset.sum_nonneg (fun w _ => mul_nonneg (μ.nonneg _ w) (sq_nonneg _))
      calc _ ≤ 1 * _ := mul_le_mul_of_nonneg_right h1 h2
        _ = _ := one_mul _
    exact tendsto_sub_nhds_zero_iff.mp (squeeze_zero_norm' hbound hsq)

end Agafonov.Kamae1973

#print axioms Agafonov.Kamae1973.ergodic_corr_iff_mean_ergodic
