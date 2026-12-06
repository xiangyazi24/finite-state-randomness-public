module
public import Agafonov.Algthermo.Heads.PairingExcursionWeights
public import Agafonov.Algthermo.Heads.WeightedWordLaw
@[expose] public section

/-!
# Events of finite pairing excursions

An arbitrary event of the first finitely many excursions under the
fair flag roots has probability bounded by the corresponding sum of
product weights. This bound transfers estimates on the independent
excursions to the asynchronous source at its actual pair ranks.
-/

namespace Agafonov.Algthermo.Heads

open MeasureTheory Multihead
open scoped BigOperators ENNReal Classical

/-- A test of the initial excursion sequence has the product-law upper bound. -/
theorem pairingExcursion_event_le {I : Type*} [DecidableEq I] (a b : ℕ → I)
    (ha : Function.Injective a) (hb : Function.Injective b) (hab : ∀ i j, a i ≠ b j)
    (n : ℕ) (P : List PairingExcursion → Prop) :
    fairRootLaw I {z | P (pairingExcursionPrefix (fun i => z (a i)) (fun i => z (b i)) n)} ≤
      ∑' w : Fin n → PairingExcursion, if P (List.ofFn w) then ∏ i, pairingExcursionWeight (w i) else 0 := by
  let F (z : I → Fin 2) := pairingExcursionPrefix (fun i => z (a i)) (fun i => z (b i)) n
  let E (w : Fin n → PairingExcursion) : Set (I → Fin 2) :=
    if P (List.ofFn w) then {z | F z = List.ofFn w} else ∅
  have hlen (z : I → Fin 2) : (F z).length = n := pairingExcursionPrefix_length _ _ _
  have hE : {z | P (F z)} ⊆ ⋃ w, E w := by
    intro z hz
    let w (i : Fin n) := (F z)[i.val]'(by rw [hlen]; exact i.isLt)
    have hw : List.ofFn w = F z := by
      apply List.ext_getElem (by rw [List.length_ofFn,hlen])
      intro i hi _
      simp only [List.getElem_ofFn,w]
    have hp : P (List.ofFn w) := hw.symm ▸ hz
    refine Set.mem_iUnion.mpr ⟨w,?_⟩
    simpa only [E,ite_eq_left hp,Set.mem_ofPred_eq] using hw.symm
  have hmass (w : Fin n → PairingExcursion) :
      fairRootLaw I (E w) = if P (List.ofFn w) then ∏ i, pairingExcursionWeight (w i) else 0 := by
    by_cases hp : P (List.ofFn w)
    · simp only [E,ite_eq_left hp]
      simpa only [List.length_ofFn,List.map_ofFn,List.prod_ofFn,pairingExcursionWeight,F,Function.comp_apply] using
        pairingExcursionPrefix_mass a b ha hb hab (List.ofFn w)
    · simp only [E,ite_eq_right hp,measure_empty]
  calc
    _ ≤ fairRootLaw I (⋃ w, E w) := measure_mono hE
    _ ≤ ∑' w, fairRootLaw I (E w) := measure_iUnion_le E
    _ = _ := tsum_congr hmass

private theorem pairingExp_product (t : ℝ) (es : List PairingExcursion) :
    ENNReal.ofReal (Real.exp (t*((es.map PairingExcursion.displacement).sum : ℝ))) =
      (es.map (fun e => ENNReal.ofReal (Real.exp (t*(e.displacement : ℝ))))).prod := by
  induction es with
  | nil => simp
  | cons e es ih =>
      simp only [List.map_cons,List.sum_cons,List.prod_cons,Int.cast_add]
      rw [mul_add,Real.exp_add,ENNReal.ofReal_mul (Real.exp_nonneg _),ih]

/-- Chernoff bound for a signed displacement sum through the first
`n` pairs. The parameter can be positive or negative. -/
theorem pairingExcursion_exp_tail {I : Type*} [DecidableEq I] (a b : ℕ → I)
    (ha : Function.Injective a) (hb : Function.Injective b) (hab : ∀ i j, a i ≠ b j)
    (n : ℕ) (s t : ℝ) (ht : |t| ≤ 1/4) :
    fairRootLaw I {z | s ≤ t*(((pairingExcursionPrefix (fun i => z (a i))
      (fun i => z (b i)) n).map PairingExcursion.displacement).sum : ℝ)} ≤
      ENNReal.ofReal (Real.exp (4*t^2*n-s)) := by
  let P (es : List PairingExcursion) := s ≤ t*((es.map PairingExcursion.displacement).sum : ℝ)
  let f (e : PairingExcursion) := pairingExcursionWeight e*ENNReal.ofReal (Real.exp (t*(e.displacement : ℝ)))
  calc
    _ ≤ ∑' w : Fin n → PairingExcursion, if P (List.ofFn w) then ∏ i, pairingExcursionWeight (w i) else 0 :=
      pairingExcursion_event_le a b ha hb hab n P
    _ ≤ ∑' w : Fin n → PairingExcursion, (∏ i, f (w i))*ENNReal.ofReal (Real.exp (-s)) := by
      apply tsum_le_tsum
      intro w
      change (if P (List.ofFn w) then ∏ i, pairingExcursionWeight (w i) else 0) ≤
        (∏ i, f (w i))*ENNReal.ofReal (Real.exp (-s))
      by_cases h : P (List.ofFn w)
      · rw [ite_eq_left h]
        let v := t*(((List.ofFn w).map PairingExcursion.displacement).sum : ℝ)
        have he := pairingExp_product t (List.ofFn w)
        change ENNReal.ofReal (Real.exp v) = _ at he
        rw [List.map_ofFn,List.prod_ofFn] at he
        simp only [Function.comp_apply] at he
        rw [show (∏ i, f (w i)) = (∏ i, pairingExcursionWeight (w i))*ENNReal.ofReal (Real.exp v) by
          simp only [f,Finset.prod_mul_distrib,he],mul_assoc,← ENNReal.ofReal_mul (Real.exp_nonneg v),
          ← Real.exp_add]
        have hone : 1 ≤ ENNReal.ofReal (Real.exp (v + -s)) := by
          rw [← ENNReal.ofReal_one,← Real.exp_zero]
          exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by change s ≤ v at h; linarith))
        conv_lhs => rw [← mul_one (∏ i, pairingExcursionWeight (w i))]
        gcongr
      · simp only [ite_eq_right h,zero_le]
    _ ≤ _ := by
      rw [ENNReal.tsum_mul_right,finiteWordWeights_tsum]
      have h₀ : (∑' e, f e) ≤ ENNReal.ofReal (Real.exp (4*t^2)) := by
        rw [show (∑' e, f e) = ENNReal.ofReal (pairingDisplacementMoment t) from pairingExcursionWeight_moment t ht]
        exact ENNReal.ofReal_le_ofReal (pairingDisplacementMoment_le t ht)
      calc
        _ ≤ (ENNReal.ofReal (Real.exp (4*t^2)))^n*ENNReal.ofReal (Real.exp (-s)) := by gcongr
        _ = _ := by
          rw [← ENNReal.ofReal_pow (Real.exp_nonneg _),← Real.exp_nat_mul,
            ← ENNReal.ofReal_mul (Real.exp_nonneg _),← Real.exp_add]
          congr 2
          ring

end Agafonov.Algthermo.Heads
