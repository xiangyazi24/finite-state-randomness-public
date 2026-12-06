module
public import Agafonov.Algthermo.Order.PairOrthogonality
@[expose] public section

/-!
# Selection from an affine-orthogonal sign sequence

Item 7, Theorem 4 can read the sign tape directly. Partitioning by
its sign tuple gives one candidate affine source test per tuple.
-/

namespace Agafonov.Algthermo.Order

open Agafonov.Algthermo Filter Topology
open scoped BigOperators Classical

noncomputable section

/-- If the controlling sign tape is affine orthogonal, selection of
one cell per pair preserves all affine orders. -/
theorem pair_preserves_all_of_signOrthogonal (m : ℕ → Fin 2) (hm : AffineOrthogonal m) :
    PreservesOrder (pairEnumerator m) none none := by
  intro b hb x hx
  apply atOrder_of_affine_cylinders
  intro k _ f hf _ v
  let c : ℝ := ((b : ℝ)^k)⁻¹
  let F (w : Fin k → Fin b) : ℝ := (if w = v then 1 else 0) - c
  have hF : (∑ w, F w) = 0 := by
    have hne : (b : ℝ) ≠ 0 := by exact_mod_cast (show b ≠ 0 by omega)
    simp only [F, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_fun, Fintype.card_fin,
      Nat.cast_pow, c, mul_inv_cancel₀ (pow_ne_zero _ hne), sub_self]
  let U (w : Fin k → Fin 2) (t : ℕ) :=
    F (fun i => x ((pairCellForm (f i) (w i)).cell t)) *
      (if (fun i => m ((f i).cell t)) = w then (1 : ℝ) else 0)
  have hU (w : Fin k → Fin 2) : Tendsto (scalarCesaro (U w)) atTop (𝓝 0) :=
    hm b hb x hx k k (fun i => pairCellForm (f i) (w i)) f (pairCellForm_injective hf w)
      F (fun y => if y = w then 1 else 0) hF
  have hsum : Tendsto (scalarCesaro (fun t => ∑ w, U w t)) atTop (𝓝 0) := by
    have H := tendsto_finsetSum (Finset.univ : Finset (Fin k → Fin 2)) (fun w _ => hU w)
    rw [Finset.sum_const_zero] at H
    apply H.congr
    intro N
    simp only [scalarCesaro]
    rw [← Finset.sum_div, Finset.sum_comm]
  have hcenter : Tendsto (scalarCesaro (fun t =>
      (if affineCylinder (x ∘ pairEnumerator m) f v t then 1 else 0) - c)) atTop (𝓝 0) := by
    apply scalarCesaro_eventually_congr hsum
    filter_upwards [eventually_nonnegative_slope_bases (fun i => (f i).slope)
      (fun i => (f i).offset) (fun i => (f i).positive)] with t ht
    let W (i : Fin k) := m ((f i).cell t)
    change (∑ w, U w t) = _
    rw [Finset.sum_eq_single W]
    · have htest : (fun i => x ((pairCellForm (f i) (W i)).cell t)) =
          (fun i => x (pairEnumerator m ((f i).cell t))) := by
        funext i
        rw [pairCellForm_value _ _ _ (ht i)]
        rfl
      simp only [U, htest, W, ite_true, mul_one, F]
      have H : (fun i => x (pairEnumerator m ((f i).cell t))) = v ↔
          affineCylinder (x ∘ pairEnumerator m) f v t := funext_iff
      by_cases h : ((fun i => x (pairEnumerator m ((f i).cell t))) = v)
      · rw [ite_eq_left h, ite_eq_left (H.mp h)]
      · rw [ite_eq_right h, ite_eq_right (mt H.mpr h)]
    · intro w _ hw
      change _ * (if W = w then (1 : ℝ) else 0) = 0
      rw [ite_eq_right (Ne.symm hw), mul_zero]
    · simp
  have H := hcenter.add (tendsto_const_nhds (x := c))
  rw [zero_add] at H
  apply H.congr'
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN
  have hne : (N : ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  have heq := congrFun (scalarCesaro_frequency (P := affineCylinder (x ∘ pairEnumerator m) f v)) N
  simp only [scalarCesaro, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul] at heq ⊢
  rw [sub_div, heq, mul_div_cancel_left₀ _ hne, sub_add_cancel]

end

end Agafonov.Algthermo.Order
