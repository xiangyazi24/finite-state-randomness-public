module
public import Agafonov.Algthermo.Heads.CausalHitMoments
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
@[expose] public section

/-!
# Countable weighted moments of predictable counts

The local occupation estimates for the asynchronous pairing walk
(§5.2 of the three-head separation) condition on previously read
increments. Uniform conditional hit bounds give moments on residue
classes even though the successive strip tests use the past.
-/

namespace Agafonov.Algthermo.Heads

open scoped BigOperators ENNReal Classical

/-- A product of countable letter weights and a predictable count
has its moment bounded by the one-row bound at every new letter. -/
theorem weightedCausalHit_moment_le {A : Type*} (weight : A → ℝ≥0∞)
    (hit : List A → A → Bool) (r B : ℝ≥0∞)
    (hrow : ∀ u, (∑' a : A, weight a*r^(hit u a).toNat) ≤ B) (n : ℕ) (u : List A) :
    (∑' w : Fin n → A, (∏ i, weight (w i))*r^causalHitCount hit u (List.ofFn w)) ≤ B^n := by
  induction n generalizing u with
  | zero => simp [causalHitCount,tsum_fintype]
  | succ n ih =>
    calc
      _ = ∑' a : A, weight a*r^(hit u a).toNat *
          (∑' w : Fin n → A, (∏ i, weight (w i))*r^causalHitCount hit (u++[a]) (List.ofFn w)) := by
        rw [← (Fin.consEquiv (fun _ : Fin (n+1) => A)).tsum_eq
          (fun w => (∏ i, weight (w i))*r^causalHitCount hit u (List.ofFn w)),tsum_prod']
        congr 1
        funext a
        rw [← ENNReal.tsum_mul_left]
        congr 1
        funext w
        change (∏ i : Fin (n+1), weight (Fin.cons (α := fun _ => A) a w i)) *
          r^causalHitCount hit u (List.ofFn (Fin.cons (α := fun _ => A) a w)) = _
        rw [List.ofFn_cons,Fin.prod_univ_succ]
        simp only [Fin.cons_zero,Fin.cons_succ,causalHitCount,pow_add]
        ac_rfl
      _ ≤ ∑' a : A, (weight a*r^(hit u a).toNat)*B^n :=
        tsum_le_tsum (fun a => mul_le_mul_right (ih (u++[a])) _)
      _ ≤ _ := by
        rw [ENNReal.tsum_mul_right,pow_succ']
        exact mul_le_mul_left (hrow u) _

/-- A uniform conditional hit-mass bound for each row gives a
countable-product upper tail by the base-two power test. -/
theorem weightedCausalHit_upper_tail {A : Type*} (weight : A → ℝ≥0∞)
    (hweight : (∑' a, weight a) = 1) (hit : List A → A → Bool) (p : ℝ≥0∞)
    (hrow : ∀ u, (∑' a : A, if hit u a then weight a else 0) ≤ p)
    (n K : ℕ) (u : List A) :
    (∑' w : Fin n → A, if K ≤ causalHitCount hit u (List.ofFn w) then ∏ i, weight (w i) else 0) ≤
      (1+p)^n*((2 : ℝ≥0∞)⁻¹)^K := by
  have hrow' (v : List A) : (∑' a : A, weight a*(2 : ℝ≥0∞)^(hit v a).toNat) ≤ 1+p := by
    have he (a : A) : weight a*(2 : ℝ≥0∞)^(hit v a).toNat =
        weight a + if hit v a then weight a else 0 := by
      cases hit v a <;> simp [mul_two]
    simp_rw [he]
    rw [tsum_add,hweight]
    exact add_le_add_right (hrow v) _
  calc
    _ ≤ ∑' w : Fin n → A, (∏ i, weight (w i)) *
      (2 : ℝ≥0∞)^causalHitCount hit u (List.ofFn w)*((2 : ℝ≥0∞)⁻¹)^K := by
      apply tsum_le_tsum
      intro w
      change (if K ≤ causalHitCount hit u (List.ofFn w) then ∏ i, weight (w i) else 0) ≤
        (∏ i, weight (w i)) * (2 : ℝ≥0∞)^causalHitCount hit u (List.ofFn w) *
          ((2 : ℝ≥0∞)⁻¹)^K
      by_cases hw : K ≤ causalHitCount hit u (List.ofFn w)
      · rw [ite_eq_left hw,← ENNReal.inv_pow]
        have hpow := pow_le_pow_right₀ (by norm_num : (1 : ℝ≥0∞) ≤ 2) hw
        calc
          (∏ i, weight (w i)) = ((∏ i, weight (w i))*(2 : ℝ≥0∞)^K)*((2 : ℝ≥0∞)^K)⁻¹ := by
            rw [mul_assoc,ENNReal.mul_inv_cancel (by positivity) (by simp),mul_one]
          _ ≤ _ := by gcongr
      · rw [ite_eq_right hw]
        exact zero_le
    _ ≤ _ := by
      rw [ENNReal.tsum_mul_right]
      exact mul_le_mul_left (weightedCausalHit_moment_le weight hit 2 (1+p) hrow' n u) _

end Agafonov.Algthermo.Heads
