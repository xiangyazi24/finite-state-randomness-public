import Agafonov.Algthermo.PressureWordDeficits
import Agafonov.Algthermo.PartitionConcatenation
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Ring

/-!
# Finite tests of negative normal pressure

At nonpositive temperature, supermultiplicativity bounds every
positive-length partition rate by its limit. Consequently a
negative normal temperature bounds the uniform mass of every
finite family of words with a common energy deficit.
-/

namespace Agafonov.Algthermo

open Filter Topology
open scoped BigOperators Classical
noncomputable section

private theorem negativeTest_partition_pos {b : ℕ} (hb : 2 ≤ b)
    (A : List (Fin b) → ℝ) (β : ℝ) (n : ℕ) :
    0 < wordPartition A β n := by
  let u := List.replicate n (⟨0, by omega⟩ : Fin b)
  have hl : u.length = n := List.length_replicate
  have H := wordPartition_ge_word A β u
  rw [hl] at H
  exact (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ)<2) _).trans_le H

/-- At a nonpositive inverse temperature every positive-length
partition rate is a lower bound on the full pressure. -/
theorem negativePressure_ge_finitePartition {b : ℕ} (hb : 2 ≤ b)
    (A : List (Fin b) → ℝ) (hA : IsWordEnergy A)
    (β : ℝ) (hβ : β ≤ 0) (n : ℕ) (hn : 0 < n) :
    pressureAtLength A β n ≤ wordPressure A β := by
  let Z := wordPartition A β
  have hZ (l : ℕ) : 0 < Z l := negativeTest_partition_pos hb A β l
  have hprod (k : ℕ) : (Z n)^k ≤ Z (k*n) := by
    induction k with
    | zero => simp [Z, wordPartition, hA.1]
    | succ k ih =>
        rw [Nat.succ_mul, pow_succ]
        exact (mul_le_mul_of_nonneg_right ih (hZ n).le).trans
          ((partitionProduct b hb A hA β (k*n) n).2 hβ)
  have hmul : Tendsto (fun k : ℕ => k*n) atTop atTop := by
    apply tendsto_atTop.mpr
    intro N
    filter_upwards [eventually_ge_atTop N] with k hk
    exact hk.trans (Nat.le_mul_of_pos_right k hn)
  have hlim := ((energyPressure b hb A hA).1 β).comp hmul
  apply ge_of_tendsto hlim
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with k hk
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hkR : (0 : ℝ) < ((k*n : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (Nat.mul_pos (by omega) hn)
  have H : logBits ((Z n)^k) ≤ logBits (Z (k*n)) :=
    div_le_div_of_nonneg_right
      (Real.log_le_log (pow_pos (hZ n) _) (hprod k))
      (Real.log_pos (by norm_num : (1 : ℝ)<2)).le
  have he : logBits ((Z n)^k) = (k : ℝ)*logBits (Z n) := by
    unfold logBits
    rw [Real.log_pow, mul_div_assoc]
  rw [he] at H
  change logBits (Z n)/(n : ℝ) ≤ logBits (Z (k*n))/((k*n : ℕ) : ℝ)
  apply (le_div_iff₀ hkR).mpr
  calc
    _ = (k : ℝ)*logBits (Z n) := by
      rw [Nat.cast_mul,
        show logBits (Z n)/(n : ℝ)*((k : ℝ)*(n : ℝ)) =
          (logBits (Z n)/(n : ℝ)*(n : ℝ))*(k : ℝ) by ring,
        div_mul_cancel₀ _ hnR.ne']
      ring
    _ ≤ _ := H

private theorem negativeTest_exp_logBits (x : ℝ) (hx : 0 < x) :
    (2 : ℝ)^logBits x = x := by
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ)<2)]
  unfold logBits
  rw [mul_comm, div_mul_cancel₀ _ (Real.log_pos (by norm_num : (1 : ℝ)<2)).ne',
    Real.exp_log hx]

/-- Normality at a nonpositive temperature gives the exact
finite-length partition upper bound at every horizon. -/
theorem negativeNormal_finitePartition {b : ℕ} (hb : 2 ≤ b)
    (A : List (Fin b) → ℝ) (hA : IsWordEnergy A)
    (β : ℝ) (hβ : β ≤ 0) (hN : β ∈ normalTemperatures A)
    (n : ℕ) :
    wordPartition A β n ≤
      (b : ℝ)^n * (2 : ℝ)^(β*uniformMeanEnergy A*(n : ℝ)) := by
  by_cases hn : n = 0
  · subst n
    simp [wordPartition, hA.1]
  · have hnpos : 0 < n := Nat.pos_of_ne_zero hn
    have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hnpos
    have hbR : (0 : ℝ) < b := Nat.cast_pos.mpr (by omega)
    let m := uniformMeanEnergy A
    let Z := wordPartition A β n
    let R := (b : ℝ)^n * (2 : ℝ)^(β*m*(n : ℝ))
    have hP : wordPressure A β = logBits b + β*m := hN
    have hz : 0 < Z := negativeTest_partition_pos hb A β n
    have hp : 0 < (2 : ℝ)^(β*m*(n : ℝ)) :=
      Real.rpow_pos_of_pos (by norm_num) _
    have hr : 0 < R := mul_pos (pow_pos hbR _) hp
    have hl := negativePressure_ge_finitePartition hb A hA β hβ n hnpos
    change logBits Z/(n : ℝ) ≤ wordPressure A β at hl
    rw [hP] at hl
    have hlog : logBits Z ≤ (logBits b+β*m)*(n : ℝ) :=
      (div_le_iff₀ hnR).mp hl
    have he : logBits R = (logBits b+β*m)*(n : ℝ) := by
      dsimp only [R]
      unfold logBits
      rw [Real.log_mul (pow_pos hbR _).ne' hp.ne', Real.log_pow,
        Real.log_rpow (by norm_num : (0 : ℝ)<2), add_div, mul_div_assoc,
        mul_div_cancel_right₀ _ (Real.log_pos (by norm_num : (1 : ℝ)<2)).ne']
      ring
    change Z ≤ R
    calc
      _ = (2 : ℝ)^logBits Z := (negativeTest_exp_logBits Z hz).symm
      _ ≤ (2 : ℝ)^logBits R :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (hlog.trans_eq he.symm)
      _ = _ := negativeTest_exp_logBits R hr

/-- At a negative normal temperature, every family of words with
a shared deficit D has uniform mass at most the corresponding
exponential penalty. There is no loss from finite horizons. -/
theorem negativeNormal_deficitFamily {b : ℕ} (hb : 2 ≤ b)
    (A : List (Fin b) → ℝ) (hA : IsWordEnergy A)
    (β : ℝ) (hβ : β < 0) (hN : β ∈ normalTemperatures A)
    (n : ℕ) (F : Finset (Fin n → Fin b)) (D : ℝ)
    (hF : ∀ w ∈ F, A (List.ofFn w) ≤ uniformMeanEnergy A*(n : ℝ)-D) :
    (F.card : ℝ)/(b : ℝ)^n ≤ (2 : ℝ)^(β*D) := by
  let m := uniformMeanEnergy A
  let z := (2 : ℝ)^(β*(m*(n : ℝ)-D))
  have hz : 0 < z := Real.rpow_pos_of_pos (by norm_num) _
  have hbR : (0 : ℝ) < b := Nat.cast_pos.mpr (by omega)
  have hsum : (F.card : ℝ)*z ≤ wordPartition A β n := by
    calc
      _ = ∑ _w ∈ F, z := by simp
      _ ≤ ∑ w ∈ F, (2 : ℝ)^(β*A (List.ofFn w)) := by
        apply Finset.sum_le_sum
        intro w hw
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
          (mul_le_mul_of_nonpos_left (hF w hw) hβ.le)
      _ ≤ _ := by
        unfold wordPartition
        apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ F)
        intro w _ _
        exact Real.rpow_nonneg (by norm_num) _
  have hcomp : (F.card : ℝ)*z ≤ ((b : ℝ)^n*(2 : ℝ)^(β*D))*z := by
    calc
      _ ≤ wordPartition A β n := hsum
      _ ≤ (b : ℝ)^n*(2 : ℝ)^(β*m*(n : ℝ)) :=
        negativeNormal_finitePartition hb A hA β hβ.le hN n
      _ = _ := by
        have hpow : (2 : ℝ)^(β*m*(n : ℝ)) = (2 : ℝ)^(β*D)*z := by
          dsimp only [z]
          rw [← Real.rpow_add (by norm_num : (0 : ℝ)<2),
            show β*D+β*(m*(n : ℝ)-D) = β*m*(n : ℝ) by ring]
        calc
          (b : ℝ)^n*(2 : ℝ)^(β*m*(n : ℝ)) =
              (b : ℝ)^n*((2 : ℝ)^(β*D)*z) :=
            congrArg (fun t : ℝ => (b : ℝ)^n*t) hpow
          _ = ((b : ℝ)^n*(2 : ℝ)^(β*D))*z :=
            (mul_assoc _ _ _).symm
  have hc : (F.card : ℝ) ≤ (b : ℝ)^n*(2 : ℝ)^(β*D) :=
    le_of_mul_le_mul_right hcomp hz
  exact (div_le_iff₀ (pow_pos hbR _)).mpr (hc.trans_eq (mul_comm _ _))

end
end Agafonov.Algthermo

#print axioms Agafonov.Algthermo.negativePressure_ge_finitePartition
#print axioms Agafonov.Algthermo.negativeNormal_finitePartition
#print axioms Agafonov.Algthermo.negativeNormal_deficitFamily
