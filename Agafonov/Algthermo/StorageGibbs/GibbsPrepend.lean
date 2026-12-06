module
public import Agafonov.Algthermo.StorageGibbs.SuppressionEnergy
public import Mathlib.Analysis.SpecificLimits.Normed
@[expose] public section

/-!
# Uniform distortion of prepended Gibbs weights

The normalized transfer operator in *Gibbs-generic likelihood ratios*,
§2. Uniform bounds and variation estimates hold for every finite
prepend word and every future tape.
-/

namespace Agafonov.Algthermo.StorageGibbs

open Algthermo MeasureTheory
open scoped BigOperators

noncomputable section

/-- A finite word followed by a one-sided infinite tape. -/
def prependTape {b : ℕ} (u : List (Fin b)) (x : ℕ → Fin b) (i : ℕ) : Fin b :=
  if hi : i < u.length then u[i]'hi else x (i-u.length)

/-- The cylinder at the length of a prepended word is that word. -/
theorem prefixList_prependTape {b : ℕ} (u : List (Fin b)) (x : ℕ → Fin b) :
    prefixList (prependTape u x) u.length = u := by
  unfold prefixList
  calc
    _ = List.ofFn (fun i : Fin u.length => u.get i) := by
      apply congrArg List.ofFn
      funext i
      exact dite_eq_left i.isLt
    _ = u := List.ofFn_get u

/-- Shifting a prepended tape by the length of the prepended word
recovers its infinite suffix. -/
theorem tapeShift_prependTape {b : ℕ} (u : List (Fin b)) (x : ℕ → Fin b) :
    tapeShift u.length (prependTape u x) = x := by
  funext i
  unfold tapeShift prependTape
  rw [dite_eq_right (by omega : ¬ u.length+i < u.length), Nat.add_sub_cancel_left]

/-- Two equal finite prefixes remain equal after a common word is prepended. -/
theorem prefixList_prependTape_add {b : ℕ} (u : List (Fin b)) (x : ℕ → Fin b) (m : ℕ) :
    prefixList (prependTape u x) (u.length+m) = u ++ prefixList x m := by
  rw [prefix_add, prefixList_prependTape]
  change u ++ prefixList (tapeShift u.length (prependTape u x)) m = _
  rw [tapeShift_prependTape]

/-- The pressure-normalized weight of a prepend word over the given tail. -/
def prependWeight {b : ℕ} (φ : (ℕ → Fin b) → ℝ) (p : ℝ)
    (u : List (Fin b)) (x : ℕ → Fin b) : ℝ :=
  Real.exp ((∑ i ∈ Finset.range u.length, φ (tapeShift i (prependTape u x))) - u.length*p)

/-- The word sum of normalized prepend weights stays between the same
two uniform constants as the cylinder Gibbs estimate. -/
theorem prependWeight_sum_bounds {b : ℕ} {μ : Measure (ℕ → Fin b)} {x : ℕ → Fin b}
    (hx : CylinderGeneric μ x) (φ : (ℕ → Fin b) → ℝ) (p K : ℝ)
    (hK : 1 ≤ K) (h : GibbsCylinderBound μ φ p K) (n : ℕ) (y : ℕ → Fin b) :
    1/K ≤ (∑ w : Fin n → Fin b, prependWeight φ p (List.ofFn w) y) ∧
      (∑ w : Fin n → Fin b, prependWeight φ p (List.ofFn w) y) ≤ K := by
  have hK₀ : 0 < K := zero_lt_one.trans_le hK
  by_cases hn : n = 0
  · subst n
    simp only [prependWeight, List.length_ofFn, Finset.range_zero, Finset.sum_empty,
      Nat.cast_zero, zero_mul, sub_zero, Real.exp_zero, Finset.sum_const,
      Finset.card_univ, Fintype.card_fun, Fintype.card_fin, pow_zero, one_nsmul]
    exact ⟨(div_le_iff₀ hK₀).mpr (by simpa only [one_mul] using hK), hK⟩
  have hend (w : Fin n → Fin b) :
      prependWeight φ p (List.ofFn w) y / K ≤ cylinderProbability μ (List.ofFn w) ∧
      cylinderProbability μ (List.ofFn w) ≤ K * prependWeight φ p (List.ofFn w) y := by
    have h' := h (prependTape (List.ofFn w) y) (List.ofFn w).length (by simpa only [List.length_ofFn] using Nat.pos_of_ne_zero hn)
    simpa only [prefixList_prependTape, prependWeight] using h'
  have hlo := Finset.sum_le_sum (s := Finset.univ) (fun w _ => (hend w).2)
  have hhi := Finset.sum_le_sum (s := Finset.univ) (fun w _ => (hend w).1)
  rw [← Finset.mul_sum, cylinderProbability_sum_of_generic hx n] at hlo
  rw [← Finset.sum_div, cylinderProbability_sum_of_generic hx n] at hhi
  exact ⟨(div_le_iff₀ hK₀).mpr (by simpa only [mul_comm] using hlo),
    (div_le_iff₀ hK₀).mp hhi |>.trans_eq (one_mul _)⟩

private theorem shifted_prefix_eq_of_prefix_eq {b : ℕ} {x y : ℕ → Fin b}
    (m i : ℕ) (hi : i ≤ m) (h : prefixList x m = prefixList y m) :
    prefixList (tapeShift i x) (m-i) = prefixList (tapeShift i y) (m-i) := by
  have hm := Nat.add_sub_of_le hi
  rw [← hm, prefix_add, prefix_add] at h
  have h' := congrArg (List.drop i) h
  have hx : List.drop i (prefixList x i ++ prefixList (tapeShift i x) (m-i)) =
      prefixList (tapeShift i x) (m-i) := by
    conv_lhs => arg 1; rw [← prefix_length x i]
    exact List.drop_left
  have hy : List.drop i (prefixList y i ++ prefixList (tapeShift i y) (m-i)) =
      prefixList (tapeShift i y) (m-i) := by
    conv_lhs => arg 1; rw [← prefix_length y i]
    exact List.drop_left
  exact hx.symm.trans (h'.trans hy)

/-- The variation of the log weight of any prepended word is bounded
geometrically in the length of the common tail prefix, uniformly
over the length of the prepend word. -/
theorem prependWeight_log_variation {b : ℕ} (φ : (ℕ → Fin b) → ℝ) (p C θ : ℝ)
    (hC : 0 ≤ C) (hθ : 0 < θ) (hθ₁ : θ < 1)
    (hvar : ∀ n : ℕ, 0 < n → ∀ x y : ℕ → Fin b, prefixList x n = prefixList y n →
      |φ x - φ y| ≤ C * θ^n)
    (u : List (Fin b)) (m : ℕ) {x y : ℕ → Fin b}
    (hxy : prefixList x m = prefixList y m) :
    |Real.log (prependWeight φ p u x) - Real.log (prependWeight φ p u y)| ≤
      C * (θ^m / (1-θ)) := by
  let n := u.length
  have hagree : prefixList (prependTape u x) (n+m) = prefixList (prependTape u y) (n+m) := by
    simp only [n, prefixList_prependTape_add, hxy]
  have hstep (i : ℕ) (hi : i ∈ Finset.range n) :
      |φ (tapeShift i (prependTape u x)) - φ (tapeShift i (prependTape u y))| ≤
        C * θ^(n+m-i) := by
    have hi' := Finset.mem_range.mp hi
    exact hvar _ (by omega) _ _ (shifted_prefix_eq_of_prefix_eq _ i (by omega) hagree)
  unfold prependWeight
  simp only [Real.log_exp, sub_sub_sub_cancel_right, ← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ i ∈ Finset.range n, |φ (tapeShift i (prependTape u x)) -
        φ (tapeShift i (prependTape u y))| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ Finset.range n, C * θ^(n+m-i) := Finset.sum_le_sum hstep
    _ = ∑ i ∈ Finset.range n, C * θ^(m+(i+1)) := by
      rw [← Finset.sum_range_reflect (fun i => C * θ^(m+(i+1))) n]
      apply Finset.sum_congr rfl
      intro i hi
      congr 2
      have hi' := Finset.mem_range.mp hi
      omega
    _ = (C * θ^m) * ∑ i ∈ Finset.range n, θ^(i+1) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [pow_add, mul_assoc]
    _ ≤ C * (θ^m / (1-θ)) := by
      rw [div_eq_mul_inv, ← mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg hC (pow_nonneg hθ.le _))
      rw [← tsum_geometric_of_lt_one hθ.le hθ₁]
      have hs := (summable_geometric_of_lt_one hθ.le hθ₁).sum_le_tsum
        (Finset.Ico 1 (n+1)) (fun i _ => pow_nonneg hθ.le i)
      simpa only [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel, Nat.add_comm] using hs

end

end Agafonov.Algthermo.StorageGibbs
