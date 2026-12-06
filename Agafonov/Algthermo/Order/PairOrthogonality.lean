module
public import Agafonov.Algthermo.Order.AffineQueries
public import Agafonov.Algthermo.Order.PairGeometry
@[expose] public section

/-!
# Transfer of affine orthogonality to pair selection

Item 7, Theorem 4 uses an orthogonal pair mask. Each prescribed
configuration of selection bits gives an affine source test.
-/

namespace Agafonov.Algthermo.Order

open Agafonov.Algthermo Agafonov.Kamae1973 Filter Topology
open scoped BigOperators Classical

noncomputable section

/-- The physical form read after choosing a fixed bit within each pair. -/
def pairCellForm (f : AffineForm) (s : Fin 2) : AffineForm :=
  ⟨2 * f.slope, Nat.mul_pos (by decide) f.positive, 2 * f.offset + s.val⟩

/-- The candidate physical forms of an injective rank family are injective. -/
theorem pairCellForm_injective {I : Type*} {f : I → AffineForm}
    (hf : Function.Injective f) (w : I → Fin 2) :
    Function.Injective (fun i => pairCellForm (f i) (w i)) := by
  intro i j h
  have hs := congrArg AffineForm.slope h
  have ho := congrArg AffineForm.offset h
  apply hf
  apply forms_eq_of_coordinates
  · change 2 * (f i).slope = 2 * (f j).slope at hs
    omega
  · change 2 * (f i).offset + ((w i).val : ℤ) =
      2 * (f j).offset + ((w j).val : ℤ) at ho
    have hi := (w i).isLt
    have hj := (w j).isLt
    omega

/-- Above the clipping threshold, the candidate form has the prescribed pair address. -/
theorem pairCellForm_value (f : AffineForm) (s : Fin 2) (t : ℕ)
    (h : 0 ≤ (f.slope : ℤ) * t + f.offset) :
    (pairCellForm f s).cell t = 2 * f.cell t + s.val := by
  have he : ((2 * f.slope : ℕ) : ℤ) * (t : ℤ) + (2 * f.offset + s.val) =
      ((2 * f.cell t + s.val : ℕ) : ℤ) := by
    have hf : (f.cell t : ℤ) = _ := Int.toNat_of_nonneg h
    push_cast
    rw [hf]
    ring
  unfold AffineForm.cell at ⊢
  change (((2 * f.slope : ℕ) : ℤ) * (t : ℤ) + (2 * f.offset + s.val)).toNat =
    2 * f.cell t + s.val
  rw [he, Int.toNat_natCast]

/-- The Cesàro mean of an indicator is the corresponding frequency. -/
theorem scalarCesaro_frequency {P : ℕ → Prop} :
    scalarCesaro (fun n => if P n then (1 : ℝ) else 0) = frequency P := by
  classical
  funext N
  simp only [scalarCesaro, frequency]
  rw [← Finset.sum_filter]
  simp

/-- An affine-orthogonal pair mask preserves all affine orders on
infinite-order input. -/
theorem pair_preserves_all_of_affineOrthogonal (m : ℕ → Fin 2)
    (hm : AffineOrthogonal (rangeIndicator (pairEnumerator m))) :
    PreservesOrder (pairEnumerator m) none none := by
  classical
  intro b hb x hx
  apply atOrder_of_affine_cylinders
  intro k _ f hf _ v
  let c : ℝ := ((b : ℝ)^k)⁻¹
  let z := rangeIndicator (pairEnumerator m)
  let F (w : Fin k → Fin b) : ℝ := (if w = v then 1 else 0) - c
  have hF : (∑ w, F w) = 0 := by
    have hb' : (b : ℝ) ≠ 0 := by exact_mod_cast (show b ≠ 0 by omega)
    simp only [F, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Nat.cast_pow]
    simp [c, mul_inv_cancel₀ (pow_ne_zero _ hb')]
  let G (u : Fin k → Fin 2) (mask : Fin k → Bool) : ℝ :=
    if ∀ i, mask i = true ↔ u i = 1 then 1 else 0
  let U (u : Fin k → Fin 2) (t : ℕ) : ℝ :=
    F (fun i => x ((pairCellForm (f i) (u i)).cell t)) *
      G u (fun i => z ((pairCellForm (f i) 1).cell t))
  have hU (u : Fin k → Fin 2) :
      Tendsto (scalarCesaro (U u)) atTop (𝓝 0) :=
    hm b hb x hx k k (fun i => pairCellForm (f i) (u i))
      (fun i => pairCellForm (f i) 1) (pairCellForm_injective hf u) F (G u) hF
  have hsum : Tendsto (scalarCesaro (fun t => ∑ u, U u t)) atTop (𝓝 0) := by
    have H := tendsto_finsetSum (Finset.univ : Finset (Fin k → Fin 2))
      (fun u _ => hU u)
    simp only [Finset.sum_const_zero] at H
    apply H.congr
    intro N
    simp only [scalarCesaro]
    rw [← Finset.sum_div, Finset.sum_comm]
  have hmain : Tendsto (scalarCesaro (fun t =>
      (if affineCylinder (x ∘ pairEnumerator m) f v t then 1 else 0) - c))
        atTop (𝓝 0) := by
    apply scalarCesaro_eventually_congr hsum
    filter_upwards [eventually_nonnegative_slope_bases
      (fun i => (f i).slope) (fun i => (f i).offset) (fun i => (f i).positive)]
        with t ht
    let w (i : Fin k) := m ((f i).cell t)
    have hmatch (u : Fin k → Fin 2) :
        (∀ i, z ((pairCellForm (f i) 1).cell t) = true ↔ u i = 1) ↔ u = w := by
      constructor
      · intro H
        funext i
        have hi := H i
        rw [pairCellForm_value _ _ _ (ht i)] at hi
        change rangeIndicator (pairEnumerator m) (2 * (f i).cell t + 1) = true ↔ _ at hi
        rw [rangeIndicator_pairEnumerator_odd_iff] at hi
        apply Fin.ext
        have hu : (u i).val < 2 := (u i).isLt
        have hw : (w i).val < 2 := (w i).isLt
        have hi' : (w i).val = 1 ↔ (u i).val = 1 :=
          ⟨fun H' => congrArg Fin.val (hi.mp (Fin.ext H')),
            fun H' => congrArg Fin.val (hi.mpr (Fin.ext H'))⟩
        omega
      · rintro rfl i
        rw [pairCellForm_value _ _ _ (ht i)]
        exact rangeIndicator_pairEnumerator_odd_iff _ _
    have htest : (fun i => x ((pairCellForm (f i) (w i)).cell t)) =
        (fun i => x (pairEnumerator m ((f i).cell t))) := by
      funext i
      rw [pairCellForm_value _ _ _ (ht i)]
      rfl
    simp_rw [U, G, hmatch]
    rw [Finset.sum_eq_single w]
    · simp only [ite_true, mul_one, htest, F]
      have H : ((fun i => x (pairEnumerator m ((f i).cell t))) = v) ↔
          affineCylinder (x ∘ pairEnumerator m) f v t := funext_iff
      by_cases H' : ((fun i => x (pairEnumerator m ((f i).cell t))) = v)
      · rw [ite_eq_left H', ite_eq_left (H.mp H')]
      · rw [ite_eq_right H', ite_eq_right (mt H.mpr H')]
    · intro u _ hu
      simp [hu]
    · simp
  have H := hmain.add (tendsto_const_nhds (x := c))
  rw [zero_add] at H
  apply H.congr'
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN
  have hne : (N : ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  have heq := congrFun
    (scalarCesaro_frequency (P := affineCylinder (x ∘ pairEnumerator m) f v)) N
  simp only [scalarCesaro, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul] at heq ⊢
  rw [sub_div, heq, mul_div_cancel_left₀ _ hne, sub_add_cancel]

end

end Agafonov.Algthermo.Order
