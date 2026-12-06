module
public import Agafonov.Algthermo.StorageGibbs.SuppressionEnergy
@[expose] public section

/-!
# A fixed-length tilt for discrimination of hidden laws

An exponential tilt on a fixed word length provides a negative
log-ratio mean in the sliding suppression argument of
*Gibbs-generic likelihood ratios*, §3.
-/

namespace Agafonov.Algthermo.StorageGibbs

open Algthermo MeasureTheory Filter
open scoped BigOperators

/-- A test function subtracts its reference mean from the elementary
upper bound for the mean log-ratio. -/
theorem logRatio_mean_le_tilt {I : Type*} [Fintype I] (P S H : I → ℝ)
    (hp : ∀ i, 0 < P i) (hs : ∀ i, 0 < S i)
    (hTotal : (∑ i, P i) = 1) :
    (∑ i, P i * Real.log (S i / P i)) ≤
      (∑ i, S i * Real.exp (H i)) - 1 - ∑ i, P i * H i := by
  have hpt (i : I) : P i * Real.log (S i/P i) ≤
      S i * Real.exp (H i) - P i - P i * H i := by
    have hr := div_pos (hs i) (hp i)
    have h := Real.log_le_sub_one_of_pos (mul_pos hr (Real.exp_pos (H i)))
    rw [Real.log_mul hr.ne' (Real.exp_pos _).ne', Real.log_exp] at h
    have hh := mul_le_mul_of_nonneg_left h (hp i).le
    have heq : P i * ((S i/P i) * Real.exp (H i) - 1) =
        S i * Real.exp (H i) - P i := by field_simp [(hp i).ne']
    rw [heq, mul_add] at hh
    linarith only [hh]
  have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hpt i)
  simpa only [Finset.sum_sub_distrib, hTotal] using h

/-- A tilted fixed-window estimate gives exponential suppression of
any nonnegative submultiplicative word family. -/
theorem genericDecay_of_tilt {b : ℕ} {μ : Measure (ℕ → Fin b)} {x : ℕ → Fin b}
    (hx : CylinderGeneric μ x)
    (P : List (Fin b) → ℝ) (hPμ : P = cylinderProbability μ) (D ρ : ℝ)
    (hD : 1 ≤ D) (hρ : 0 < ρ)
    (hP : ∀ w, 0 < P w) (hP₁ : ∀ w, P w ≤ 1)
    (hSuper : ∀ u v, P u * P v / D ≤ P (u++v))
    (Q : List (Fin b) → ℝ) (hQ : ∀ w, 0 ≤ Q w)
    (hQsub : ∀ u v, Q (u++v) ≤ Q u * Q v)
    (k : ℕ) (hk : 0 < k) (H : (Fin k → Fin b) → ℝ)
    (htilt : (∑ w, max (Q (List.ofFn w)) (ρ^k) * Real.exp (H w)) - 1 +
      Real.log D < ∑ w, P (List.ofFn w) * H w) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
      Q (prefixList x n) ≤ Real.exp (-c*n) * P (prefixList x n) := by
  let S (w : List (Fin b)) := max (Q w) (ρ ^ w.length)
  let U := suppressionEnergy S P D
  have hFloor (w : List (Fin b)) : ρ^w.length ≤ S w := le_max_right _ _
  have hS (w : List (Fin b)) : 0 < S w := (pow_pos hρ _).trans_le (hFloor w)
  have hSub (u v : List (Fin b)) : S (u++v) ≤ S u * S v := by
    apply max_le
    · exact (hQsub u v).trans (mul_le_mul (le_max_left _ _) (le_max_left _ _)
        (hQ v) (hS u).le)
    · rw [List.length_append, pow_add]
      exact mul_le_mul (hFloor u) (hFloor v) (pow_nonneg hρ.le _) (hS u).le
  have hU : IsWordEnergy U :=
    isWordEnergy_suppressionEnergy S P hD hρ hFloor hP hP₁ hSub hSuper
  have hPsum : (∑ w : Fin k → Fin b, P (List.ofFn w)) = 1 := by
    rw [hPμ]
    exact cylinderProbability_sum_of_generic hx k
  have hUword (w : List (Fin b)) (hw : w ≠ []) :
      U w = Real.log (S w / P w) + Real.log D := by simp [U, suppressionEnergy, hw]
  have hne (w : Fin k → Fin b) : List.ofFn w ≠ [] := by
    intro he
    have hh := congrArg List.length he
    simp only [List.length_nil, List.length_ofFn] at hh
    exact hk.ne' hh
  let e := ∑ w : Fin k → Fin b, P (List.ofFn w) * U (List.ofFn w)
  have he : e < 0 := by
    unfold e
    simp_rw [hUword _ (hne _), mul_add, Finset.sum_add_distrib]
    rw [← Finset.sum_mul, hPsum, one_mul]
    have h := logRatio_mean_le_tilt (fun w => P (List.ofFn w)) (fun w => S (List.ofFn w)) H
      (fun _ => hP _) (fun _ => hS _) hPsum
    simp only [S, List.length_ofFn] at h ⊢
    linarith only [h, htilt]
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  let c := -4 * e / (k : ℝ)
  have hc : 0 < c := div_pos (by linarith only [he]) hkR
  have hmean : e ≤ -c*k/4 := by
    have hEq : -c*k/4 = e := by
      dsimp [c]
      field_simp [hkR.ne']
    rw [hEq]
  have ht := prefixEnergy_eventually_le hx U hU hk hc (by simpa only [← hPμ] using hmean)
  refine ⟨c/8, by positivity, ?_⟩
  filter_upwards [ht, eventually_ge_atTop (1 : ℕ)] with n hn hnp
  let w := prefixList x n
  have hw : w ≠ [] := by
    intro heq
    have hh := congrArg List.length heq
    simp [w] at hh
    omega
  change U w ≤ -c*n/8 at hn
  rw [hUword w hw] at hn
  have hlog : Real.log (S w/P w) ≤ -(c/8)*n := by linarith [Real.log_nonneg hD]
  have hExp := Real.exp_le_exp.mpr hlog
  rw [Real.exp_log (div_pos (hS w) (hP w))] at hExp
  exact (le_max_left _ _).trans ((div_le_iff₀ (hP w)).mp hExp)

end Agafonov.Algthermo.StorageGibbs
