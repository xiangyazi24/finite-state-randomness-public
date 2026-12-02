import Agafonov.FSD.StatementsBHV

/-!
# Prefix covers and finite-state genericity

Bourke, Hitchcock and Vinodchandran (2005), Propositions 3.1 and 4.1.
The occupied prefixes form the least all-prefix cover. A missing finite-state
extension of a singleton witnesses the failure of genericity.
-/

namespace Agafonov.FSD.BHV

open Filter
open scoped ENNReal

noncomputable section

private theorem languageCount_mono {A B : Set Word} (h : A ⊆ B) (n : ℕ) :
    languageCount A n ≤ languageCount B n := by
  classical
  unfold languageCount
  apply Finset.card_le_card
  intro w hw
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h (Finset.mem_filter.mp hw).2⟩

private theorem languageCount_le (A : Set Word) (n : ℕ) : languageCount A n ≤ 2 ^ n := by
  classical
  unfold languageCount
  have h := Finset.card_le_card (Finset.filter_subset
    (fun w : Fin n → Bool => List.ofFn w ∈ A) Finset.univ)
  simpa only [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] using h

private theorem count_logb_nonneg (k : ℕ) : 0 ≤ Real.logb 2 (k : ℝ) := by
  by_cases hk : k = 0
  · simp [hk, Real.logb]
  · exact Real.logb_nonneg (by norm_num) (by exact_mod_cast Nat.pos_of_ne_zero hk)

private theorem count_logb_mono {m n : ℕ} (h : m ≤ n) :
    Real.logb 2 (m : ℝ) ≤ Real.logb 2 (n : ℝ) := by
  by_cases hm : m = 0
  · simpa only [hm, Nat.cast_zero, Real.logb_zero] using count_logb_nonneg n
  · exact Real.logb_le_logb_of_le (by norm_num) (by exact_mod_cast Nat.pos_of_ne_zero hm)
      (by exact_mod_cast h)

private theorem language_sample_bounds (A : Set Word) (n : ℕ) :
    0 ≤ Real.logb 2 (languageCount A (n + 1) : ℝ) / ((n : ℝ) + 1) ∧
      Real.logb 2 (languageCount A (n + 1) : ℝ) / ((n : ℝ) + 1) ≤ 1 := by
  have hn : 0 < (n : ℝ) + 1 := by positivity
  refine ⟨div_nonneg (count_logb_nonneg _) hn.le, (div_le_one hn).mpr ?_⟩
  have h := count_logb_mono (languageCount_le A (n + 1))
  simpa only [Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2),
    mul_one, Nat.cast_add, Nat.cast_one] using h

private theorem languageEntropy_nonneg (A : Set Word) : 0 ≤ languageEntropy A := by
  unfold languageEntropy
  exact le_limsup_of_frequently_le
    (Eventually.of_forall (fun n => (language_sample_bounds A n).1)).frequently
    (isBoundedUnder_of_eventually_le (Eventually.of_forall (fun n => (language_sample_bounds A n).2)))

private theorem languageEntropy_mono {A B : Set Word} (h : A ⊆ B) :
    languageEntropy A ≤ languageEntropy B := by
  unfold languageEntropy
  apply limsup_le_limsup
  · exact Eventually.of_forall (fun n =>
      div_le_div_of_nonneg_right (count_logb_mono (languageCount_mono h (n + 1))) (by positivity))
  · exact (isBoundedUnder_of_eventually_ge
      (Eventually.of_forall (fun n => (language_sample_bounds A n).1))).isCobounded_flip
  · exact isBoundedUnder_of_eventually_le
      (Eventually.of_forall (fun n => (language_sample_bounds B n).2))

/-- The entropy of the occupied prefix language equals the least entropy
of an all-prefix cover (Bourke, Hitchcock and Vinodchandran, 2005,
Proposition 3.1). -/
theorem boxDimensionCover_holds : boxDimensionCoverStatement := by
  intro X
  let P : Set Word := {w | ∃ S ∈ X, pref S w.length = w}
  have hP : X ⊆ everywhereClass P := by
    intro S hS n
    have hlen : (pref S n).length = n := prefix_length S n
    exact ⟨S, hS, by rw [hlen]⟩
  have hleast (A : Set Word) (hA : X ⊆ everywhereClass A) : P ⊆ A := by
    rintro w ⟨S, hS, hw⟩
    rw [← hw]
    exact hA hS w.length
  have he : coverEntropy Set.univ everywhereClass X = ENNReal.ofReal (languageEntropy P) := by
    apply le_antisymm
    · exact sInf_le ⟨P, Set.mem_univ _, hP, rfl⟩
    · apply le_sInf
      rintro _ ⟨A, _, hA, rfl⟩
      exact ENNReal.ofReal_le_ofReal (languageEntropy_mono (hleast A hA))
  change languageEntropy P = _
  rw [he, ENNReal.toReal_ofReal (languageEntropy_nonneg P)]

private theorem takes_prefix (S : Sequence) (w u : Word)
    (h : pref S (w ++ u).length = w ++ u) : pref S w.length = w := by
  have he := congrArg (List.take w.length) h
  change (prefixList S (w ++ u).length).take w.length = (w ++ u).take w.length at he
  rw [List.length_append, prefix_add] at he
  have htake : (prefixList S w.length).take w.length = prefixList S w.length :=
    List.take_of_length_le (by rw [prefix_length])
  change prefixList S w.length = w
  simpa only [List.take_append, prefix_length, Nat.sub_self, List.take_zero, List.append_nil,
    List.take_length, htake] using he

/-- A sequence is generic exactly when it avoids every finite-state
nowhere dense class (Bourke, Hitchcock and Vinodchandran, 2005,
Proposition 4.1). -/
theorem genericAvoidsNowhereDense_holds : genericAvoidsNowhereDenseStatement := by
  intro S
  constructor
  · rintro h X ⟨M, hM⟩ hSX
    obtain ⟨n, hn⟩ := h M
    have hc := hM (pref S n) S hSX
    rw [List.length_append, show (pref S n).length = n by simp [pref]] at hc
    exact hc hn
  · intro h M
    by_contra! hm
    apply h {S} _ rfl
    refine ⟨M, ?_⟩
    intro w T hT hw
    have he : T = S := hT
    subst T
    have hp := takes_prefix S w (M.eval w) hw
    apply hm
    refine ⟨w.length, ?_⟩
    rw [hp]
    simpa only [List.length_append] using hw

#print axioms boxDimensionCover_holds
#print axioms genericAvoidsNowhereDense_holds

end
end Agafonov.FSD.BHV
