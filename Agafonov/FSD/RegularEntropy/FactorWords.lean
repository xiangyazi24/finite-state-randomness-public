module
public import Agafonov.FSD.RegularEntropy.LanguageGrowth
public import Agafonov.FSD.BHVCompressorEntropy
@[expose] public section

/-!
# Binary factors and factor complexity

Distinct factors are counted by the length layers of the factor language.
A finite family covering one layer bounds its cardinality, and polynomial
factor growth gives zero factor entropy. Bourke, Hitchcock and
Vinodchandran (2005), §6.2.
-/

namespace Agafonov.FSD.RegularEntropy

open FSD FSD.BHV Filter Topology

noncomputable section

/-- All finite words that occur as contiguous factors (BHV §6.2). -/
def factorLanguage (S : Sequence) : Set Word := {w | ∃ i, window S i w.length = w}

/-- The length layer in the factor language counts the distinct factors (BHV §6.2). -/
theorem count_factorLanguage (S : Sequence) (l : ℕ) :
    languageCount (factorLanguage S) l = factorCount S l := by
  classical
  unfold languageCount factorCount
  congr 1
  ext w
  simp only [factorLanguage, Finset.mem_filter, Finset.mem_univ, true_and,
    Set.mem_ofPred_eq, List.length_ofFn]

/-- A finite family of words containing the factors gives a factor count bound (BHV §6.2). -/
theorem factorCount_le_of_family {I : Type} [Fintype I] (S : Sequence) (l : ℕ)
    (words : I → Word) (h : ∀ i, ∃ j, window S i l = words j) :
    factorCount S l ≤ Fintype.card I := by
  classical
  have aux (w : WordLayer (factorLanguage S) l) : ∃ j, w.val.val = words j := by
    obtain ⟨i, hi⟩ := w.val.property
    obtain ⟨j, hj⟩ := h i
    rw [w.property] at hi
    exact ⟨j, hi.symm.trans hj⟩
  let f (w : WordLayer (factorLanguage S) l) : I := (aux w).choose
  have hf : Function.Injective f := by
    intro w v he
    exact Subtype.ext (Subtype.ext ((aux w).choose_spec.trans
      ((congrArg words he).trans (aux v).choose_spec.symm)))
  simpa only [card_wordLayer, count_factorLanguage] using Fintype.card_le_of_injective f hf

/-- Every length has at least one factor, including length zero (BHV §6.2). -/
theorem factorCount_pos (S : Sequence) (l : ℕ) : 0 < factorCount S l := by
  classical
  unfold factorCount
  apply Finset.card_pos.mpr
  exact ⟨fun j => S j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, 0, by simp [window]⟩⟩

/-- A polynomial factor bound forces the factor exponents to tend to zero (BHV §6.2). -/
theorem factorExponent_tendsto_zero_of_polynomial {S : Sequence} {d : ℕ}
    (h : FactorPolynomialBound S d) :
    Tendsto (factorExponent S) atTop (𝓝 0) := by
  obtain ⟨c, hc⟩ := h
  have hcpos : 0 < c := by
    have hp := (factorCount_pos S 1).trans_le (hc 1 Nat.one_pos)
    simpa only [one_pow, mul_one] using hp
  have hk := logarithmic_penalty_tendsto (Real.logb 2 (c : ℝ)) 0
  have hl := logarithmic_penalty_tendsto 0 0
  have ht : Tendsto (fun n : ℕ => (Real.logb 2 (c : ℝ) +
      (d : ℝ) * Real.logb 2 (n : ℝ)) / n) atTop (𝓝 0) := by
    have hh := hk.add (hl.const_mul ((d : ℝ) - 1))
    simp only [add_zero, zero_add, mul_zero] at hh
    refine hh.congr fun n => ?_
    ring
  apply squeeze_zero' _ _ ht
  · filter_upwards [eventually_ge_atTop 1] with l hl
    exact div_nonneg (Real.logb_nonneg (by norm_num)
      (by exact_mod_cast factorCount_pos S l)) (by positivity)
  · filter_upwards [eventually_ge_atTop 1] with l hl
    have hc' : (0 : ℝ) < c := by exact_mod_cast hcpos
    have hl' : (0 : ℝ) < l := by exact_mod_cast (show 0 < l by omega)
    have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
      (by exact_mod_cast factorCount_pos S l) (by
        exact_mod_cast hc l (by omega) :
          (factorCount S l : ℝ) ≤ (c : ℝ) * (l : ℝ) ^ d)
    rw [Real.logb_mul hc'.ne' (pow_ne_zero _ hl'.ne'), Real.logb_pow] at hlog
    exact div_le_div_of_nonneg_right hlog hl'.le


end
end Agafonov.FSD.RegularEntropy
