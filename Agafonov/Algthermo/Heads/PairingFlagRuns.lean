module
public import Agafonov.Algthermo.Heads.FairRootCylinders
public import Agafonov.Algthermo.Heads.PairingClock
public import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
@[expose] public section

/-!
# Dyadic lower bounds for the random pair clock

For the capital growth rate in the adaptive three-head separation
(§4), a union bound excludes long runs of ones on either flag stream.
Each long unsynchronized stretch would require such a run.
-/

namespace Agafonov.Algthermo.Heads

open Filter MeasureTheory
open scoped BigOperators ENNReal Classical

noncomputable section

private theorem fairRoot_longOnes {I : Type*} [DecidableEq I] (a : ℕ → I)
    (ha : Function.Injective a) (N W : ℕ) :
    fairRootLaw I {z | ∃ j ≤ N, ∀ i < W, z (a (j+i)) = 1} ≤
      ((N+1 : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞)⁻¹)^W := by
  let C (j : Fin (N+1)) : Set (I → Fin 2) := {z | ∀ i : Fin W, z (a (j.val+i.val)) = 1}
  have hE : {z | ∃ j ≤ N, ∀ i < W, z (a (j+i)) = 1} = ⋃ j : Fin (N+1), C j := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
    constructor
    · rintro ⟨j,hj,h⟩
      exact ⟨⟨j, by omega⟩,fun i => h i.val i.isLt⟩
    · rintro ⟨j,h⟩
      exact ⟨j.val,Nat.le_of_lt_succ j.isLt,fun i hi => h ⟨i,hi⟩⟩
  have hC (j : Fin (N+1)) : fairRootLaw I (C j) = ((2 : ℝ≥0∞)⁻¹)^W := by
    simpa only [C,Fintype.card_fin] using
      fairRoot_injective_mass (fun i : Fin W => a (j.val+i.val)) (fun _ => 1)
        (fun i k h => Fin.ext (Nat.add_left_cancel (ha h)))
  rw [hE]
  calc
    _ ≤ ∑ j, fairRootLaw I (C j) := measure_iUnion_fintype_le _ _
    _ = _ := by simp only [hC,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]

/-- For large dyadic horizons, every flag start has a zero within a
window of length three times the dyadic exponent plus one. -/
theorem fairRoot_ae_flagZeros {I : Type*} [DecidableEq I] (a : ℕ → I)
    (ha : Function.Injective a) :
    ∀ᵐ z ∂(fairRootLaw I), ∀ᶠ j : ℕ in atTop, ∀ n ≤ 2^j, ∃ i < 3*j+1, z (a (n+i)) = 0 := by
  let μ := fairRootLaw I
  let E (j : ℕ) : Set (I → Fin 2) := {z | ∃ n ≤ 2^j, ∀ i < 3*j+1, z (a (n+i)) = 1}
  have hdom (j : ℕ) : μ (E j) ≤ ENNReal.ofReal ((1/4 : ℝ)^j) := by
    have h := fairRoot_longOnes a ha (2^j) (3*j+1)
    apply h.trans
    have hr : (((2^j+1 : ℕ) : ℝ) * ((2 : ℝ)⁻¹)^(3*j+1)) ≤ (1/4 : ℝ)^j := by
      push_cast
      calc
        _ ≤ (2*(2 : ℝ)^j) * ((2 : ℝ)⁻¹)^(3*j+1) := by
          have hs : (1 : ℝ) ≤ 2^j := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
          exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = (2 : ℝ)^j * (1/8 : ℝ)^j := by
          rw [pow_succ, pow_mul, show ((2 : ℝ)⁻¹)^3 = 1/8 by norm_num]
          ring
        _ = (1/4 : ℝ)^j := by rw [← mul_pow]; norm_num
    have H := ENNReal.ofReal_le_ofReal hr
    rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast,
      ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat] at H
    exact H
  have hs : Summable (fun j : ℕ => (1/4 : ℝ)^j) :=
    summable_geometric_of_norm_lt_one (by norm_num [Real.norm_eq_abs])
  have hsum : (∑' j, μ (E j)) ≠ ∞ :=
    ne_top_of_le_ne_top hs.tsum_ofReal_ne_top (tsum_le_tsum hdom)
  filter_upwards [ae_eventually_notMem (μ := μ) hsum] with z hz
  filter_upwards [hz] with j hj n hn
  by_contra! hnone
  apply hj
  refine ⟨n,hn,fun i hi => ?_⟩
  have hne := hnone i hi
  generalize h : z (a (n+i)) = d at hne ⊢
  fin_cases d <;> simp_all

/-- Each independently addressed flag stream has a zero after every cutoff. -/
theorem fairRoot_ae_arbitrarilyLateFlagZero {I : Type*} [DecidableEq I] (a : ℕ → I)
    (ha : Function.Injective a) :
    ∀ᵐ z ∂(fairRootLaw I), ∀ N, ∃ j, z (a (N+j)) = 0 := by
  filter_upwards [fairRoot_ae_flagZeros a ha] with z hz N
  obtain ⟨J,hJ⟩ := eventually_atTop.mp hz
  let j := max J N
  have hN : N ≤ 2^j := (le_max_right _ _).trans Nat.lt_two_pow_self.le
  obtain ⟨i,_,hi⟩ := hJ j (le_max_left _ _) N hN
  exact ⟨i,hi⟩

/-- Almost every pair of fair flag streams completes at
least `2^j / (3*j+1)` pairs by round `2^j`, eventually in `j`. -/
theorem pairing_ae_dyadic_count {I : Type*} [DecidableEq I] (a b : ℕ → I)
    (ha : Function.Injective a) (hb : Function.Injective b) :
    ∀ᵐ z ∂(fairRootLaw I), ∀ᶠ j : ℕ in atTop,
      2^j/(3*j+1) ≤ (pairingRun (fun n => z (a n)) (fun n => z (b n)) (2^j)).2.2 := by
  filter_upwards [fairRoot_ae_flagZeros a ha,fairRoot_ae_flagZeros b hb] with z hA hB
  filter_upwards [hA,hB] with j hAj hBj
  exact pairingCount_ge_div_of_flag_zeros _ _ _ _ (by omega) hAj hBj

end
end Agafonov.Algthermo.Heads
