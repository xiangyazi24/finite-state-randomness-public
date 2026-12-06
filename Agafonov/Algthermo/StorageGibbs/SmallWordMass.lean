module
public import Agafonov.Algthermo.StorageGibbs.SuppressionEnergy
@[expose] public section

/-!
# Generic decay from a small total word weight

For the quotient step in *Gibbs-generic likelihood ratios*, §4, one
length with small total weight suffices. The proof uses sliding-window
frequencies and applies to any nonnegative submultiplicative weight.
-/

namespace Agafonov.Algthermo.StorageGibbs

open Algthermo Filter MeasureTheory Topology
open scoped BigOperators

/-- A sufficiently small total at one length forces exponential decay
relative to a quasi-Bernoulli law along every generic tape. -/
theorem smallWordMass_genericDecay {b : ℕ} {μ : Measure (ℕ → Fin b)} {x : ℕ → Fin b}
    (hb : 0 < b) (hx : CylinderGeneric μ x) (D : ℝ) (hD : 1 ≤ D)
    (hP : ∀ w, 0 < cylinderProbability μ w)
    (hP₁ : ∀ w, cylinderProbability μ w ≤ 1)
    (hSuper : ∀ u v, cylinderProbability μ u * cylinderProbability μ v / D ≤
      cylinderProbability μ (u ++ v))
    (Q : List (Fin b) → ℝ) (hQ : ∀ w, 0 ≤ Q w)
    (hSub : ∀ u v, Q (u ++ v) ≤ Q u * Q v)
    (k : ℕ) (hk : 0 < k)
    (hsmall : (∑ w : Fin k → Fin b, Q (List.ofFn w)) ≤ 1 / (4 * D)) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
      Q (prefixList x n) ≤ Real.exp (-c * n) * cylinderProbability μ (prefixList x n) := by
  let P := cylinderProbability μ
  have hDpos : 0 < D := zero_lt_one.trans_le hD
  have hbR : (0 : ℝ) < b := by exact_mod_cast hb
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  let ρ : ℝ := 1 / (4 * D * b)
  have hρ : 0 < ρ := one_div_pos.mpr (by positivity)
  let S (w : List (Fin b)) := max (Q w) (ρ ^ w.length)
  have hfloor (w : List (Fin b)) : ρ ^ w.length ≤ S w := le_max_right _ _
  have hSP (w : List (Fin b)) : 0 < S w / P w :=
    div_pos ((pow_pos hρ _).trans_le (hfloor w)) (hP w)
  have hSS (u v : List (Fin b)) : S (u ++ v) ≤ S u * S v := by
    apply max_le
    · exact (hSub u v).trans (mul_le_mul (le_max_left _ _) (le_max_left _ _)
        (hQ v) (by exact (hQ u).trans (le_max_left _ _)))
    · rw [List.length_append, pow_add]
      exact mul_le_mul (hfloor u) (hfloor v) (pow_nonneg hρ.le _) ((pow_pos hρ _).le.trans (hfloor u))
  have hρsum : (∑ _ : Fin k → Fin b, ρ ^ k) ≤ 1 / (4 * D) := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_pow, ← mul_pow]
    have h : (b : ℝ) * ρ = 1 / (4 * D) := by
      dsimp [ρ]
      field_simp [hbR.ne', hDpos.ne']
    rw [h]
    have hunit : 1 / (4 * D) ≤ 1 := (div_le_iff₀ (by positivity)).mpr (by nlinarith)
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    rw [pow_succ']
    exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (by positivity) hunit)
  have hSsum : (∑ w : Fin k → Fin b, S (List.ofFn w)) ≤ 1 / (2 * D) := by
    calc
      _ ≤ ∑ w : Fin k → Fin b, (Q (List.ofFn w) + ρ ^ k) := by
        apply Finset.sum_le_sum
        intro w _
        rw [show S (List.ofFn w) = max (Q (List.ofFn w)) (ρ ^ k) by simp [S]]
        exact max_le (le_add_of_nonneg_right (pow_nonneg hρ.le _))
          (le_add_of_nonneg_left (hQ _))
      _ = (∑ w : Fin k → Fin b, Q (List.ofFn w)) + (∑ _ : Fin k → Fin b, ρ ^ k) :=
        Finset.sum_add_distrib
      _ ≤ 1 / (4 * D) + 1 / (4 * D) := add_le_add hsmall hρsum
      _ = _ := by ring
  let U := suppressionEnergy S P D
  have hU : IsWordEnergy U := isWordEnergy_suppressionEnergy S P hD hρ hfloor hP hP₁ hSS hSuper
  have hpoint (w : Fin k → Fin b) : P (List.ofFn w) * U (List.ofFn w) ≤
      D * S (List.ofFn w) - P (List.ofFn w) := by
    let v := List.ofFn w
    have hv : v ≠ [] := by
      intro he
      have he' := congrArg List.length he
      simp [v] at he'
      omega
    have hz : 0 < D * (S v / P v) := mul_pos hDpos (hSP v)
    have hlog := Real.log_le_sub_one_of_pos hz
    rw [Real.log_mul hDpos.ne' (hSP v).ne'] at hlog
    have hmul := mul_le_mul_of_nonneg_left hlog (hP v).le
    change P v * U v ≤ D * S v - P v
    rw [show U v = Real.log (S v / P v) + Real.log D by simp [U, suppressionEnergy, hv]]
    have heq : P v * (D*(S v/P v)-1) = D*S v-P v := by
      calc
        _ = D * ((S v/P v) * P v) - P v := by ring
        _ = _ := by rw [div_mul_cancel₀ _ (hP v).ne']
    change P v * (Real.log D + Real.log (S v / P v)) ≤ P v * (D*(S v/P v)-1) at hmul
    rw [heq] at hmul
    simpa only [add_comm (Real.log D)] using hmul
  have hmean : (∑ w : Fin k → Fin b, P (List.ofFn w) * U (List.ofFn w)) ≤ -(1 / (k : ℝ)) * k / 4 := by
    calc
      _ ≤ ∑ w : Fin k → Fin b, (D * S (List.ofFn w) - P (List.ofFn w)) :=
        Finset.sum_le_sum fun w _ => hpoint w
      _ = D * (∑ w : Fin k → Fin b, S (List.ofFn w)) - 1 := by
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum, cylinderProbability_sum_of_generic hx k]
      _ ≤ D * (1 / (2 * D)) - 1 := sub_le_sub_right (mul_le_mul_of_nonneg_left hSsum hDpos.le) _
      _ ≤ _ := by field_simp [hDpos.ne', hkR.ne']; nlinarith
  refine ⟨1 / (k : ℝ) / 8, by positivity, ?_⟩
  filter_upwards [prefixEnergy_eventually_le hx U hU hk (one_div_pos.mpr hkR) hmean,
    eventually_ge_atTop (1 : ℕ)] with n hn hnpos
  let v := prefixList x n
  have hv : v ≠ [] := by
    intro he
    have he' := congrArg List.length he
    simp [v] at he'
    omega
  have hlog : Real.log (S v / P v) ≤ -(1 / (k : ℝ) / 8) * n := by
    change U v ≤ -(1 / (k : ℝ)) * n / 8 at hn
    rw [show U v = Real.log (S v / P v) + Real.log D by simp [U, suppressionEnergy, hv]] at hn
    linarith [Real.log_nonneg hD]
  have he := Real.exp_le_exp.mpr hlog
  rw [Real.exp_log (hSP v)] at he
  exact (le_max_left _ _).trans ((div_le_iff₀ (hP v)).mp he)

end Agafonov.Algthermo.StorageGibbs
