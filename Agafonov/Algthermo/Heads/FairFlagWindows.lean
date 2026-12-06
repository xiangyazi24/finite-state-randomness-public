module
public import Agafonov.Algthermo.Heads.FairRootCylinders
public import Agafonov.Becher.A3Concentration
public import Agafonov.Algthermo.SelectionRanks
public import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
@[expose] public section

/-!
# Uniform lower flag counts on deterministic windows

The source-width estimate in *Selection-based multi-head Kamae–Weiss*
(§3.7.2) bounds the physical distance through successive set flags.
A fair-product one-letter concentration bound is unioned over all
deterministic window starts before the source intervals are chosen.
-/

namespace Agafonov.Algthermo.Heads

open Algthermo Becher.A3 Filter MeasureTheory
open scoped BigOperators ENNReal Classical

noncomputable section

private theorem contained_flagCount (x : ℕ → Fin 2) (n : ℕ) :
    containedCount [1] (prefixList x n) = retained (fun i => x i = 1) n := by
  rw [retained_eq_natCount, Nat.count_eq_card_filter_range]
  simp only [containedCount, List.cons_ne_nil, ite_false, finiteSlidingCount, prefix_length,
    List.length_singleton, Nat.sub_self, Nat.sub_zero]
  rw [Finset.card_filter]
  apply Finset.sum_congr rfl
  intro i hi
  have hi' := Finset.mem_range.mp hi
  have H := finiteBlockIndicator_ofFn [1] (fun j : Fin n => x j.val) i (by simp; omega)
  have he : (∀ j : Fin ([(1 : Fin 2)] : List (Fin 2)).length,
        x (i+j.val) = ([(1 : Fin 2)] : List (Fin 2)).get j) ↔ x i = 1 := by
    constructor
    · intro h
      simpa using h ⟨0,by simp⟩
    · intro h j
      have hj : j.val = 0 := by
        have ht : j.val < 1 := j.isLt
        omega
      simpa [hj] using h
  by_cases hx : x i = 1
  · rw [ite_eq_left hx]
    rw [ite_eq_left (he.mpr hx)] at H
    exact_mod_cast H
  · rw [ite_eq_right hx]
    rw [ite_eq_right (fun h => hx (he.mp h))] at H
    exact_mod_cast H

/-- A window of `n ≥ 24` independent fair letters contains at least
one quarter set flags except with probability at most `2 exp(-n/48)`. -/
theorem fairFlagWindow_lower_tail {I : Type*} [DecidableEq I] (a : ℕ → I)
    (ha : Function.Injective a) (j n : ℕ) (hn : 24 ≤ n) :
    fairRootLaw I {z | (retained (fun i => z (a (j+i)) = 1) n : ℝ) < (n : ℝ)/4} ≤
      ENNReal.ofReal (2*Real.exp (-(n : ℝ)/48)) := by
  let v (z : I → Fin 2) (i : Fin n) := z (a (j+i.val))
  let B : Finset (Fin n → Fin 2) := Finset.univ.filter (fun w =>
    (1/4 : ℝ)*n ≤ |(containedCount [1] (List.ofFn w) : ℝ) - (n : ℝ)/2|)
  have hC (w : Fin n → Fin 2) :
      fairRootLaw I {z | v z = w} = ((2 : ℝ≥0∞)⁻¹)^n := by
    have he : {z | v z = w} = {z | ∀ i, z (a (j+i.val)) = w i} :=
      Set.ext (fun _ => ⟨fun h => congrFun h,funext⟩)
    rw [he]
    simpa only [Fintype.card_fin] using
      fairRoot_injective_mass (fun i : Fin n => a (j+i.val)) w
        (fun i k h => Fin.ext (Nat.add_left_cancel (ha h)))
  have hsub : {z | (retained (fun i => z (a (j+i)) = 1) n : ℝ) < (n : ℝ)/4} ⊆
      ⋃ w ∈ B, {z | v z = w} := by
    intro z hz
    have hcount := contained_flagCount (fun i => z (a (j+i))) n
    dsimp only [prefixList] at hcount
    change (retained (fun i => z (a (j+i)) = 1) n : ℝ) < (n : ℝ)/4 at hz
    have hb : (1/4 : ℝ)*n ≤ |(containedCount [1] (List.ofFn (v z)) : ℝ) - (n : ℝ)/2| := by
      rw [show containedCount [1] (List.ofFn (v z)) = _ from hcount]
      have H := neg_abs_le ((retained (fun i => z (a (j+i)) = 1) n : ℝ) - (n : ℝ)/2)
      linarith
    exact Set.mem_iUnion.mpr ⟨v z,Set.mem_iUnion.mpr ⟨Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,hb⟩,rfl⟩⟩
  have hrange : ConcentrationRange 2 1 n (1/4 : ℝ) := by
    have hnR : (24 : ℝ) ≤ n := by exact_mod_cast hn
    refine ⟨by decide,by decide,by omega,by omega,?_,by norm_num⟩
    rw [Nat.div_one]
    apply (div_le_iff₀ (by positivity : (0 : ℝ) < n)).2
    linarith
  have hL := (fixedPatternConcentrationStatement_holds 2 n [1] (1/4) hrange).2
  have hB : B.card = badWordCount ([(1 : Fin 2)] : List (Fin 2)) n (1/4 : ℝ) := by
    unfold badWordCount B
    norm_num
  have hm : (B.card : ℝ)*((2 : ℝ)⁻¹)^n ≤ 2*Real.exp (-(n : ℝ)/48) := by
    rw [hB,inv_pow,← div_eq_mul_inv]
    apply (div_le_iff₀ (by positivity : (0 : ℝ) < 2^n)).2
    have hm' : (badWordCount ([(1 : Fin 2)] : List (Fin 2)) n (1/4 : ℝ) : ℝ) ≤
        2*(2 : ℝ)^n*Real.exp (-(n : ℝ)/48) := by
      have hp : patternTailFactor 2 1 n (1/4 : ℝ) = Real.exp (-(n : ℝ)/48) := by
        unfold patternTailFactor
        congr 1
        push_cast
        ring
      simpa only [List.length_singleton,Nat.cast_one,Nat.cast_two,mul_one,hp] using hL.le
    exact hm'.trans_eq (by ring)
  have hmass := ENNReal.ofReal_le_ofReal hm
  rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast,
    ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_inv_of_pos (by norm_num),
    ENNReal.ofReal_ofNat] at hmass
  calc
    _ ≤ fairRootLaw I (⋃ w ∈ B, {z | v z = w}) := measure_mono hsub
    _ ≤ ∑ w ∈ B, fairRootLaw I {z | v z = w} := measure_biUnion_finset_le _ _
    _ = (B.card : ℝ≥0∞) * ((2 : ℝ≥0∞)⁻¹)^n := by simp only [hC,Finset.sum_const,nsmul_eq_mul]
    _ ≤ _ := hmass

end
end Agafonov.Algthermo.Heads
