import Agafonov.FSD.BHVClassCompression
import Agafonov.FSD.BHVUniformBlockCode

/-!
# Class compression and aligned entropy

Bourke, Hitchcock and Vinodchandran (2005), Theorems 5.1, 5.2, 5.4,
5.9 and 5.10. A common compressor approximates the worst aligned
entropy of a class. In the converse, the error of a fixed compressor
vanishes uniformly as the block length tends to infinity.
-/

namespace Agafonov.FSD.BHV

open Filter Topology

noncomputable section

private theorem supremum_empty {A : Type*} [IsEmpty A] (f : A → ℝ) : ⨆ x, f x = 0 := by
  change sSup (Set.range f) = 0
  have he : Set.range f = ∅ := by
    ext x
    simp
  rw [he, Real.sSup_empty]

private theorem infimum_supremum_eq_of_uniform {A C : Type*} [Nonempty C]
    (r : C → A → ℝ) (h : ℕ → A → ℝ)
    (hrlo : ∀ c x, 0 ≤ r c x) (hrhi : ∀ c, ∃ B, ∀ x, r c x ≤ B)
    (hh : ∀ l x, 0 ≤ h l x ∧ h l x ≤ 1)
    (hfixed : ∀ c, ∃ d : ℝ, ∀ l x,
      h l x ≤ r c x + (d + Real.logb 2 ((l + 1 : ℕ) : ℝ)) / ((l + 1 : ℕ) : ℝ))
    (huniform : ∀ l ε, 0 < ε → ∃ c, ∀ x, r c x ≤ h l x + ε) :
    (⨅ c, ⨆ x, r c x) = ⨅ l, ⨆ x, h l x := by
  classical
  by_cases hn : Nonempty A
  · letI : Nonempty A := hn
    let R (c : C) := ⨆ x, r c x
    let H (l : ℕ) := ⨆ x, h l x
    have hrBdd (c : C) : BddAbove (Set.range (r c)) := by
      obtain ⟨M, hM⟩ := hrhi c
      exact ⟨M, Set.forall_mem_range.mpr hM⟩
    have hhBdd (l : ℕ) : BddAbove (Set.range (h l)) :=
      ⟨1, Set.forall_mem_range.mpr (fun x => (hh l x).2)⟩
    obtain ⟨a⟩ := hn
    have hR : BddBelow (Set.range R) := ⟨0, Set.forall_mem_range.mpr (fun c =>
      (hrlo c a).trans (le_ciSup (hrBdd c) a))⟩
    have hH : BddBelow (Set.range H) := ⟨0, Set.forall_mem_range.mpr (fun l =>
      (hh l a).1.trans (le_ciSup (hhBdd l) a))⟩
    change (⨅ c, R c) = ⨅ l, H l
    apply le_antisymm
    · apply le_ciInf
      intro l
      apply le_of_forall_pos_le_add
      intro ε hε
      obtain ⟨c, hc⟩ := huniform l ε hε
      refine (ciInf_le hR c).trans (ciSup_le (fun x => (hc x).trans ?_))
      exact add_le_add (le_ciSup (hhBdd l) x) le_rfl
    · apply le_ciInf
      intro c
      apply le_of_forall_pos_le_add
      intro ε hε
      obtain ⟨d, hd⟩ := hfixed c
      have hT := (logarithmic_penalty_tendsto d 0).comp (tendsto_add_atTop_nat 1)
      obtain ⟨l, hl⟩ := (hT.eventually (eventually_lt_nhds hε)).exists
      have hL : (d + Real.logb 2 ((l + 1 : ℕ) : ℝ)) / ((l + 1 : ℕ) : ℝ) ≤ ε := by
        simpa only [Function.comp_def, add_zero] using hl.le
      refine (ciInf_le hH l).trans (ciSup_le (fun x => (hd l x).trans ?_))
      exact add_le_add (le_ciSup (hrBdd c) x) hL
  · letI : IsEmpty A := not_nonempty_iff.mp hn
    simp only [supremum_empty, ciInf_const]

/-- The class compression infima equal the corresponding class entropy
infima, uniformly over the class, as in Theorem 5.9. -/
theorem classCompression_eq_entropy (X : Set Sequence) :
    (⨅ C : {C : Compressor // C.IL}, ⨆ S : X, C.1.ratio S.1) =
      (⨅ l : ℕ, ⨆ S : X, lowerBlockRate S.1 (l + 1)) ∧
    (⨅ C : {C : Compressor // C.IL}, ⨆ S : X, upperRatio C.1 S.1) =
      (⨅ l : ℕ, ⨆ S : X, upperBlockRate S.1 (l + 1)) := by
  obtain ⟨C, hC, _⟩ := exists_uniform_block_compressor 1 Nat.one_pos 1 zero_lt_one
  letI : Nonempty {C : Compressor // C.IL} := ⟨⟨C, hC⟩⟩
  constructor
  · apply infimum_supremum_eq_of_uniform
    · exact fun C S => (compressor_rates_bounded C.val S.val).1.1
    · exact fun C => ⟨_, fun S => (compressor_rates_bounded C.val S.val).1.2⟩
    · exact fun l S => (block_rate_bounds S.val _ (Nat.succ_pos l)).1
    · intro C
      obtain ⟨d, _, h⟩ := compressorBlockEntropyBound_holds C.val C.property
      exact ⟨d, fun l S => (h (l + 1) S.val (Nat.succ_pos l)).1⟩
    · intro l ε hε
      obtain ⟨C, hC, h⟩ := exists_uniform_block_compressor (l + 1) (Nat.succ_pos l) ε hε
      exact ⟨⟨C, hC⟩, fun S => (h S.val).1⟩
  · apply infimum_supremum_eq_of_uniform
    · exact fun C S => (compressor_rates_bounded C.val S.val).2.1
    · exact fun C => ⟨_, fun S => (compressor_rates_bounded C.val S.val).2.2⟩
    · exact fun l S => (block_rate_bounds S.val _ (Nat.succ_pos l)).2
    · intro C
      obtain ⟨d, _, h⟩ := compressorBlockEntropyBound_holds C.val C.property
      exact ⟨d, fun l S => (h (l + 1) S.val (Nat.succ_pos l)).2⟩
    · intro l ε hε
      obtain ⟨C, hC, h⟩ := exists_uniform_block_compressor (l + 1) (Nat.succ_pos l) ε hε
      exact ⟨⟨C, hC⟩, fun S => (h S.val).2⟩

/-- Class compression (Theorem 5.5) yields the two class dimension
formulas of Theorem 5.9. -/
theorem classDimensionBlockEntropy_of_classCompression
    (h : classDimensionCompressionStatement) : classDimensionBlockEntropyStatement := by
  intro X
  exact ⟨(h X).1.trans (classCompression_eq_entropy X).1,
    (h X).2.trans (classCompression_eq_entropy X).2⟩

private theorem singleton_supremum (S : Sequence) (f : Sequence → ℝ) :
    (⨆ T : ({S} : Set Sequence), f T.val) = f S := by
  let T : ({S} : Set Sequence) := ⟨S, rfl⟩
  letI : Nonempty ({S} : Set Sequence) := ⟨T⟩
  have he (U : ({S} : Set Sequence)) : U.val = S := U.property
  have hb : BddAbove (Set.range (fun U : ({S} : Set Sequence) => f U.val)) :=
    ⟨f S, Set.forall_mem_range.mpr (fun U => (congrArg f (he U)).le)⟩
  exact le_antisymm (ciSup_le (fun U => (congrArg f (he U)).le)) (le_ciSup hb T)

/-- Ordinary singleton dimension is lower aligned entropy once the
class comparison (Theorem 5.5) is proved (Theorem 5.10). -/
theorem dimensionBlockEntropy_of_classCompression
    (h : classDimensionCompressionStatement) : dimensionBlockEntropyStatement := by
  intro S
  rw [(classDimensionBlockEntropy_of_classCompression h {S}).1]
  change (⨅ l : ℕ, ⨆ T : ({S} : Set Sequence), lowerBlockRate T.val (l + 1)) =
    (⨅ l : ℕ, lowerBlockRate S (l + 1))
  exact congrArg (fun f : ℕ → ℝ => iInf f) (funext fun l =>
    singleton_supremum S (fun T => lowerBlockRate T (l + 1)))

/-- Strong singleton dimension is upper aligned entropy once the class
comparison (Theorem 5.5) is proved (Theorem 5.4). -/
theorem strongDimensionBlockEntropy_of_classCompression
    (h : classDimensionCompressionStatement) : strongDimensionBlockEntropyStatement := by
  intro S
  rw [(classDimensionBlockEntropy_of_classCompression h {S}).2]
  change (⨅ l : ℕ, ⨆ T : ({S} : Set Sequence), upperBlockRate T.val (l + 1)) =
    (⨅ l : ℕ, upperBlockRate S (l + 1))
  exact congrArg (fun f : ℕ → ℝ => iInf f) (funext fun l =>
    singleton_supremum S (fun T => upperBlockRate T (l + 1)))

/-- Strong singleton dimension is the Ziv–Lempel ratio by Theorems 5.3,
5.4 and 5.5, giving Theorem 5.2. -/
theorem strongDimensionZivLempel_of_classCompression
    (h : classDimensionCompressionStatement) : strongDimensionZivLempelStatement := by
  intro S
  exact (strongDimensionBlockEntropy_of_classCompression h S).trans
    (zivLempelBlockEntropy_holds S).symm

/-- The class compression estimate (Theorem 5.5) at a singleton is
the ordinary compression characterization of Theorem 5.1. -/
theorem dimensionCompression_of_classCompression
    (h : classDimensionCompressionStatement) : dimensionCompressionStatement := by
  intro S
  rw [(h {S}).1]
  simp only [singleton_supremum]
  change sInf (Set.range (fun C : {C : Compressor // C.IL} => C.1.ratio S)) =
    sInf {r : ℝ | ∃ C : Compressor, C.IL ∧ C.ratio S = r}
  congr 1
  ext r
  constructor
  · rintro ⟨C, rfl⟩
    exact ⟨C.val, C.property, rfl⟩
  · rintro ⟨C, hC, rfl⟩
    exact ⟨⟨C, hC⟩, rfl⟩

/-- The two class dimensions equal their aligned block-entropy expressions
(Bourke, Hitchcock and Vinodchandran, 2005, Theorem 5.9). -/
theorem classDimensionBlockEntropy_holds : classDimensionBlockEntropyStatement :=
  classDimensionBlockEntropy_of_classCompression classDimensionCompression_holds

/-- Ordinary singleton dimension equals its lower compression rate
(Bourke, Hitchcock and Vinodchandran, 2005, Theorem 5.1). -/
theorem dimensionCompression_holds : dimensionCompressionStatement :=
  dimensionCompression_of_classCompression classDimensionCompression_holds

/-- Strong singleton dimension equals its Ziv–Lempel ratio
(Bourke, Hitchcock and Vinodchandran, 2005, Theorem 5.2). -/
theorem strongDimensionZivLempel_holds : strongDimensionZivLempelStatement :=
  strongDimensionZivLempel_of_classCompression classDimensionCompression_holds

/-- Strong singleton dimension equals upper aligned block entropy
(Bourke, Hitchcock and Vinodchandran, 2005, Theorem 5.4). -/
theorem strongDimensionBlockEntropy_holds : strongDimensionBlockEntropyStatement :=
  strongDimensionBlockEntropy_of_classCompression classDimensionCompression_holds

/-- Ordinary singleton dimension equals lower aligned block entropy
(Bourke, Hitchcock and Vinodchandran, 2005, Theorem 5.10). -/
theorem dimensionBlockEntropy_holds : dimensionBlockEntropyStatement :=
  dimensionBlockEntropy_of_classCompression classDimensionCompression_holds

#print axioms classDimensionBlockEntropy_holds
#print axioms dimensionCompression_holds
#print axioms strongDimensionZivLempel_holds
#print axioms strongDimensionBlockEntropy_holds
#print axioms dimensionBlockEntropy_holds
#print axioms classCompression_eq_entropy
#print axioms classDimensionBlockEntropy_of_classCompression
#print axioms dimensionBlockEntropy_of_classCompression
#print axioms strongDimensionBlockEntropy_of_classCompression
#print axioms strongDimensionZivLempel_of_classCompression
#print axioms dimensionCompression_of_classCompression

end
end Agafonov.FSD.BHV
