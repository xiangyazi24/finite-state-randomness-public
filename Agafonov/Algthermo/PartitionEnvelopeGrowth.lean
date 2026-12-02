import Agafonov.Algthermo.ConnectingPartitionBounds
import Agafonov.Algthermo.PressureLimits
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Partition growth and finite pressure envelopes

A lower Gibbs cylinder bound supplies a uniform exponential upper
bound on partition sums. Summing products over a bounded number of
segments contributes only a polynomial factor to the partition sum.
Consequently such factors do not affect the limiting pressure.
-/

namespace Agafonov.Algthermo

open Filter Topology
open scoped BigOperators Classical

noncomputable section

/-- Summing the lower Gibbs bound gives the exponential upper bound
on the unnormalized partition function, also at length zero. -/
theorem partitionUpper_of_lowerGibbs {b : ℕ}
    (ψ : List (Fin b) → ℝ) (p : ℝ)
    (μ : BlockFamily (Fin b)) (a : ℝ) (ha : 0 < a)
    (hG : ∀ n (w : Fin n → Fin b),
      a * (2 : ℝ)^(-((n : ℝ)*p)) * ψ (List.ofFn w) ≤ μ.law n w) :
    ∃ B : ℝ, 0 < B ∧ ∀ n : ℕ,
      connectingPartition ψ n ≤ B * (2 : ℝ)^((n : ℝ)*p) := by
  refine ⟨a⁻¹, inv_pos.mpr ha, ?_⟩
  intro n
  let t : ℝ := (n : ℝ)*p
  let Z := connectingPartition ψ n
  have ht : 0 < (2 : ℝ)^t := Real.rpow_pos_of_pos (by norm_num) _
  have hs : a * (2 : ℝ)^(-t) * Z ≤ 1 := by
    change a * (2 : ℝ)^(-t) * (∑ w : Fin n → Fin b, ψ (List.ofFn w)) ≤ 1
    rw [Finset.mul_sum, ← μ.normalized n]
    exact Finset.sum_le_sum (fun w _ => hG n w)
  have hcancel : (2 : ℝ)^t * (2 : ℝ)^(-t) = 1 := by
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2), add_neg_cancel, Real.rpow_zero]
  have hscaled : Z*a ≤ (2 : ℝ)^t := by
    calc
      Z*a = (Z*a)*((2 : ℝ)^t * (2 : ℝ)^(-t)) := by rw [hcancel, mul_one]
      _ = (2 : ℝ)^t * (a * (2 : ℝ)^(-t) * Z) := by ring
      _ ≤ (2 : ℝ)^t * 1 := mul_le_mul_of_nonneg_left hs ht.le
      _ = _ := mul_one _
  change Z ≤ a⁻¹ * (2 : ℝ)^t
  calc
    Z ≤ (2 : ℝ)^t / a := (le_div_iff₀ ha).2 hscaled
    _ = _ := by ring

/-- Sum of segment partition products over all length tuples with the
prescribed total length. Zero-length segments allow padding. -/
def partitionTupleSum {I : Type*} [Fintype I]
    (Z : I → ℕ → ℝ) (s n : ℕ) : ℝ :=
  ∑ u : (Fin s → I) × (Fin s → Fin (n+1)),
    if (∑ j : Fin s, (u.2 j).val) = n then
      ∏ j : Fin s, Z (u.1 j) (u.2 j).val
    else 0

/-- The number of segment labels and lengths is polynomial in the
total length when the number of slots is fixed. Every valid product
has the same exponential rate bound, even if that rate is negative. -/
theorem partitionTupleSum_le {I : Type*} [Fintype I]
    (Z : I → ℕ → ℝ) (s n : ℕ) (B r : ℝ) (hB : 0 < B)
    (hZ : ∀ i l, 0 ≤ Z i l)
    (hupper : ∀ i l, Z i l ≤ B*(2 : ℝ)^((l : ℝ)*r)) :
    partitionTupleSum Z s n ≤
      ((Fintype.card I : ℝ)^s * ((n : ℝ)+1)^s) *
        (B^s * (2 : ℝ)^((n : ℝ)*r)) := by
  classical
  let T := (Fin s → I) × (Fin s → Fin (n+1))
  have hprod (u : T) (hu : (∑ j : Fin s, (u.2 j).val) = n) :
      (∏ j : Fin s, Z (u.1 j) (u.2 j).val) ≤
        B^s * (2 : ℝ)^((n : ℝ)*r) := by
    have hsum : (∑ j : Fin s, ((u.2 j).val : ℝ)) = (n : ℝ) := by
      exact_mod_cast hu
    calc
      _ ≤ ∏ j : Fin s, B*(2 : ℝ)^(((u.2 j).val : ℝ)*r) :=
        Finset.prod_le_prod (fun j _ => hZ (u.1 j) (u.2 j).val)
          (fun j _ => hupper (u.1 j) (u.2 j).val)
      _ = _ := by
        rw [Finset.prod_mul_distrib]
        simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        rw [← Real.rpow_sum_of_pos (by norm_num : (0 : ℝ) < 2),
          ← Finset.sum_mul, hsum]
  have hnonneg : 0 ≤ B^s * (2 : ℝ)^((n : ℝ)*r) :=
    mul_nonneg (pow_nonneg hB.le _) (Real.rpow_nonneg (by norm_num) _)
  change (∑ u : T, if (∑ j : Fin s, (u.2 j).val) = n then
    ∏ j : Fin s, Z (u.1 j) (u.2 j).val else 0) ≤ _
  calc
    _ ≤ ∑ _u : T, B^s * (2 : ℝ)^((n : ℝ)*r) := by
      apply Finset.sum_le_sum
      intro u _
      by_cases hu : (∑ j : Fin s, (u.2 j).val) = n
      · rw [if_pos hu]
        exact hprod u hu
      · rw [if_neg hu]
        exact hnonneg
    _ = (Fintype.card T : ℝ) * (B^s * (2 : ℝ)^((n : ℝ)*r)) := by
      simp
    _ = _ := by
      dsimp only [T]
      simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin,
        Nat.cast_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_one]

private theorem partitionEnvelope_pos {b : ℕ} (hb : 2 ≤ b)
    (A : List (Fin b) → ℝ) (β : ℝ) (n : ℕ) :
    0 < wordPartition A β n := by
  classical
  let w : Fin n → Fin b := fun _ => ⟨0, by omega⟩
  have hw : 0 < (2 : ℝ)^(β*A (List.ofFn w)) :=
    Real.rpow_pos_of_pos (by norm_num) _
  have hs : (2 : ℝ)^(β*A (List.ofFn w)) ≤ wordPartition A β n := by
    unfold wordPartition
    exact Finset.single_le_sum
      (s := (Finset.univ : Finset (Fin n → Fin b)))
      (f := fun v => (2 : ℝ)^(β*A (List.ofFn v)))
      (a := w) (fun _ _ => Real.rpow_nonneg (by norm_num) _)
      (Finset.mem_univ w)
  exact hw.trans_le hs

/-- A polynomial prefactor in a partition upper bound does not change
the upper exponential rate. This uses the actual pinned pressure limit. -/
theorem wordPressure_le_of_polynomialPartition {b : ℕ} (hb : 2 ≤ b)
    (A : List (Fin b) → ℝ) (hA : IsWordEnergy A)
    (β r C : ℝ) (K : ℕ) (hC : 0 < C)
    (hupper : ∀ n : ℕ, 0 < n →
      wordPartition A β n ≤ C*((n : ℝ)+1)^K*(2 : ℝ)^((n : ℝ)*r)) :
    wordPressure A β ≤ r := by
  have hlog : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hshift : Tendsto (fun n : ℕ => (n : ℝ)+1) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ)))
  have hbase : Tendsto (fun t : ℝ => Real.log t ^ 1 / ((1 : ℝ)*t + (-1)))
      atTop (𝓝 0) :=
    Real.tendsto_pow_log_div_mul_add_atTop 1 (-1) 1 one_ne_zero
  have hln : Tendsto (fun n : ℕ => Real.log ((n : ℝ)+1)/(n : ℝ)) atTop (𝓝 0) := by
    convert hbase.comp hshift using 1
    funext n
    change Real.log ((n : ℝ)+1)/(n : ℝ) =
      Real.log ((n : ℝ)+1)^1 / ((1 : ℝ)*((n : ℝ)+1)+(-1))
    rw [pow_one, one_mul, add_neg_cancel_right]
  have hinv := tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hc : Tendsto (fun n : ℕ => (Real.log C / Real.log 2)/(n : ℝ))
      atTop (𝓝 0) := by
    simpa only [Function.comp_apply, div_eq_mul_inv, mul_zero] using
      hinv.const_mul (Real.log C / Real.log 2)
  let U (n : ℕ) : ℝ := r + ((Real.log C / Real.log 2)/(n : ℝ) +
    ((K : ℝ)/Real.log 2)*(Real.log ((n : ℝ)+1)/(n : ℝ)))
  have hU : Tendsto U atTop (𝓝 r) := by
    simpa only [U, mul_zero, add_zero] using
      (tendsto_const_nhds (x := r)).add (hc.add (hln.const_mul ((K : ℝ)/Real.log 2)))
  have hfinite : ∀ᶠ n : ℕ in atTop, pressureAtLength A β n ≤ U n := by
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hnplus : 0 < (n : ℝ)+1 := add_pos hnR zero_lt_one
    have hp := Real.log_le_log (partitionEnvelope_pos hb A β n) (hupper n hn)
    rw [Real.log_mul (mul_pos hC (pow_pos hnplus K)).ne'
        (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) _).ne',
      Real.log_mul hC.ne' (pow_pos hnplus K).ne', Real.log_pow,
      Real.log_rpow (by norm_num : (0 : ℝ) < 2)] at hp
    calc
      pressureAtLength A β n ≤
          (Real.log C + (K : ℝ)*Real.log ((n : ℝ)+1) +
            ((n : ℝ)*r)*Real.log 2)/Real.log 2/(n : ℝ) :=
        div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hp hlog.le) hnR.le
      _ = U n := by
        dsimp only [U]
        field_simp [hlog.ne', hnR.ne']
        ring
  exact le_of_tendsto_of_tendsto ((energyPressure b hb A hA).1 β) hU hfinite

/-- A bounded-slot convolution estimate suffices for the pressure
upper bound, with all cardinal and length factors accounted for. -/
theorem wordPressure_le_of_tuplePartition {b : ℕ} (hb : 2 ≤ b)
    (A : List (Fin b) → ℝ) (hA : IsWordEnergy A)
    {I : Type*} [Fintype I] [Nonempty I]
    (Z : I → ℕ → ℝ) (β r C B : ℝ) (s : ℕ) (hC : 0 < C) (hB : 0 < B)
    (hZ : ∀ i l, 0 ≤ Z i l)
    (hbound : ∀ i l, Z i l ≤ B*(2 : ℝ)^((l : ℝ)*r))
    (hcover : ∀ n : ℕ, 0 < n →
      wordPartition A β n ≤ C*partitionTupleSum Z s n) :
    wordPressure A β ≤ r := by
  let K : ℝ := C*(Fintype.card I : ℝ)^s*B^s
  have hI : 0 < (Fintype.card I : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hK : 0 < K := mul_pos (mul_pos hC (pow_pos hI _)) (pow_pos hB _)
  apply wordPressure_le_of_polynomialPartition hb A hA β r K s hK
  intro n hn
  calc
    _ ≤ C*partitionTupleSum Z s n := hcover n hn
    _ ≤ C*(((Fintype.card I : ℝ)^s*((n : ℝ)+1)^s)*
        (B^s*(2 : ℝ)^((n : ℝ)*r))) :=
      mul_le_mul_of_nonneg_left (partitionTupleSum_le Z s n B r hB hZ hbound) hC.le
    _ = _ := by dsimp only [K]; ring

/-- A finite family of lower pressure bounds attains the full pressure
as soon as its common exponential rate bounds the full partition sum
up to a polynomial factor. -/
theorem pressure_attained_of_polynomialPartition {b : ℕ} (hb : 2 ≤ b)
    (A : List (Fin b) → ℝ) (hA : IsWordEnergy A) (β : ℝ)
    {I : Type*} [Fintype I] [Nonempty I] (p : I → ℝ)
    (hle : ∀ i, p i ≤ wordPressure A β)
    (hupper : ∀ r : ℝ, (∀ i, p i ≤ r) →
      ∃ (C : ℝ) (K : ℕ), 0 < C ∧ ∀ n : ℕ, 0 < n →
        wordPartition A β n ≤ C*((n : ℝ)+1)^K*(2 : ℝ)^((n : ℝ)*r)) :
    ∃ i, p i = wordPressure A β := by
  classical
  obtain ⟨i, _, hi⟩ :=
    Finset.exists_max_image (Finset.univ : Finset I) p Finset.univ_nonempty
  obtain ⟨C,K,hC,hbound⟩ := hupper (p i) (fun j => hi j (Finset.mem_univ j))
  exact ⟨i, le_antisymm (hle i)
    (wordPressure_le_of_polynomialPartition hb A hA β (p i) C K hC hbound)⟩

end
end Agafonov.Algthermo

#print axioms Agafonov.Algthermo.partitionUpper_of_lowerGibbs
#print axioms Agafonov.Algthermo.partitionTupleSum_le
#print axioms Agafonov.Algthermo.wordPressure_le_of_polynomialPartition
#print axioms Agafonov.Algthermo.wordPressure_le_of_tuplePartition
#print axioms Agafonov.Algthermo.pressure_attained_of_polynomialPartition
