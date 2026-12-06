module
public import Agafonov.Holzer.AdviceTheoremTwentyFour
public import Agafonov.Holzer.DefinedTimeAdvice
public import Agafonov.Holzer.UniformDefinedTime
@[expose] public section

/-!
# Complexity comparisons for agreement at defined times

Holzer (2002), Theorems 8, 19, and 26 and Corollaries 9 and 27.
The defined-time head class has unconditional nonuniform NC¹ and
logspace upper bounds. Its uniform NC¹ upper bound is equivalent to
the defined-time version of Theorem 8.
-/

namespace Agafonov.Closing.Holzer2

open Agafonov.Holzer
open Agafonov.Holzer.Logspace

/-- Advice for a language in the defined-time union can be assigned
to the fixed head count of the single language used to read it. -/
theorem holzerDefinedTime_advice_eq_nc :
    HolzerAdvicePoly (HolzerDiUnion .definedTime) = HolzerNCOneClass := by
  apply Set.Subset.antisymm
  · rintro A ⟨S, ⟨k, hk, hS⟩, a, C, d, hC, ha, hA⟩
    rw [holzerDefinedTimeTheoremTwentySix_holds.1]
    exact ⟨k, hk, S, hS, a, C, d, hC, ha, hA⟩
  · intro A hA
    rw [holzerDefinedTimeTheoremTwentySix_holds.2] at hA
    have hfive : HolzerUniformDiClass Bool 5 true false .definedTime ⊆
        HolzerDiUnion .definedTime :=
      fun _ h => ⟨5, by decide, h⟩
    exact holzerAdvicePoly_mono hfive hA

/-- The empty advice word gives the nonuniform NC¹ upper bound
for defined-time head machines. -/
theorem holzerDefinedTime_subset_nc :
    HolzerDiUnion .definedTime ⊆ HolzerNCOneClass := by
  rw [← holzerDefinedTime_advice_eq_nc]
  exact holzerSubset_advicePoly _

/-- The defined-time union lies inside the intersection of L and
nonuniform NC¹. -/
theorem holzerDefinedTime_subset_logspace_inter_nc :
    HolzerDiUnion .definedTime ⊆ LogspaceL ∩ HolzerNCOneClass :=
  fun _ h => ⟨holzerDefinedTime_subset_logspace h, holzerDefinedTime_subset_nc h⟩

/-- Polynomial advice on L-uniform NC¹ gives all of nonuniform NC¹. -/
theorem holzerUniformNC_advice_eq_nc :
    HolzerAdvicePoly HolzerUniformNCClass = HolzerNCOneClass := by
  apply Set.Subset.antisymm
  · rw [← holzerDefinedTime_advice_eq_nc]
    exact holzerAdvicePoly_mono holzerUniformNC_subset_definedTime
  · rw [(holzerTheoremTwentySix_holds .full (Or.inl rfl)).2.2]
    apply holzerAdvicePoly_mono
    intro A hA
    rw [(holzerTheoremEight_holds .full (Or.inl rfl)).2]
    exact ⟨5, by decide, hA⟩

/-- The already established lower inclusion leaves precisely
the uniform NC¹ upper inclusion in the defined-time Theorem 8. -/
theorem holzerDefinedTime_theoremEight_iff_upper :
    HolzerDefinedTimeTheoremEightStatement ↔
      HolzerDiUnion .definedTime ⊆ HolzerUniformNCClass := by
  change (HolzerUniformNCClass = HolzerDiUnion .definedTime) ↔ _
  constructor
  · intro h A hA
    rw [h]
    exact hA
  · exact Set.Subset.antisymm holzerUniformNC_subset_definedTime

private theorem definedTime_comparisons_of_upper
    (h : HolzerDiUnion .definedTime ⊆ HolzerUniformNCClass) :
    HolzerDefinedTimeTheoremEightStatement ∧
      HolzerDefinedTimeCorollaryNineStatement ∧
      HolzerDefinedTimeTheoremNineteenStatement :=
  ⟨holzerDefinedTime_theoremEight_iff_upper.mpr h,
    holzerDefinedTime_corollaryNine_of_upper h,
    holzerDefinedTime_theoremNineteen_of_upper h⟩

/-- Equality of L-uniform NC¹ and L suffices for all three
defined-time uniform comparisons. -/
theorem holzerDefinedTime_comparisons_of_uniformNC_eq_logspace
    (h : HolzerUniformNCClass = LogspaceL) :
    HolzerDefinedTimeTheoremEightStatement ∧
      HolzerDefinedTimeCorollaryNineStatement ∧
      HolzerDefinedTimeTheoremNineteenStatement := by
  apply definedTime_comparisons_of_upper
  rw [h]
  exact holzerDefinedTime_subset_logspace

/-- Equality of L-uniform NC¹ with the L languages in nonuniform NC¹
also suffices for the three defined-time comparisons. -/
theorem holzerDefinedTime_comparisons_of_uniformNC_eq_intersection
    (h : HolzerUniformNCClass = LogspaceL ∩ HolzerNCOneClass) :
    HolzerDefinedTimeTheoremEightStatement ∧
      HolzerDefinedTimeCorollaryNineStatement ∧
      HolzerDefinedTimeTheoremNineteenStatement := by
  apply definedTime_comparisons_of_upper
  rw [h]
  exact holzerDefinedTime_subset_logspace_inter_nc

/-- The exact-head hypothesis of the defined-time Theorem 19
forces nonuniform NC¹ to equal L with polynomial advice. -/
theorem holzerDefinedTime_theoremNineteen_advice
    (h : ∃ k : ℕ, 2 ≤ k ∧
      HolzerUniformDiClass Bool k true false .definedTime =
        HolzerUniformClass Bool k true false) :
    HolzerNCOneClass = HolzerAdvicePoly LogspaceL := by
  obtain ⟨k, hk, he⟩ := h
  have htwo : HolzerUniformClass Bool 2 true false ⊆ HolzerDiUnion .definedTime := by
    intro A hA
    refine ⟨k, by omega, ?_⟩
    rw [he]
    exact holzerUniform_det_mono hk hA
  apply Set.Subset.antisymm
  · rw [← holzerDefinedTime_advice_eq_nc]
    exact holzerAdvicePoly_mono holzerDefinedTime_subset_logspace
  · rw [← HolzerTheoremTwentyFourStatement_holds.1, ← holzerDefinedTime_advice_eq_nc]
    exact holzerAdvicePoly_mono htwo

/-- Either two-head inclusion in the defined-time Corollary 9
implies the corresponding nonuniform collapse from Corollary 27. -/
theorem holzerDefinedTime_corollaryNine_advice :
    (HolzerUniformClass Bool 2 true true ⊆ HolzerDiUnion .definedTime →
      HolzerNCOneClass = HolzerAdvicePoly LogspaceL) ∧
    (HolzerUniformClass Bool 2 false true ⊆ HolzerDiUnion .definedTime →
      HolzerNCOneClass = HolzerAdvicePoly LogspaceNL) := by
  have hfive : HolzerDiUnion .definedTime ⊆
      HolzerAdvicePoly (HolzerUniformDiClass Bool 5 true false .definedTime) := by
    rw [← holzerDefinedTimeTheoremTwentySix_holds.2]
    exact holzerDefinedTime_subset_nc
  exact ⟨fun h => holzerDefinedTimeCorollaryTwentySeven_holds.1.mpr (h.trans hfive),
    fun h => holzerDefinedTimeCorollaryTwentySeven_holds.2.mpr (h.trans hfive)⟩

/-- Separating nonuniform NC¹ from L with advice suffices for both
defined-time implications about complete languages (Holzer, Corollary 9
and Theorem 19). -/
theorem holzerDefinedTime_implications_of_advice_separation
    (hsep : HolzerNCOneClass ≠ HolzerAdvicePoly LogspaceL) :
    HolzerDefinedTimeCorollaryNineStatement ∧ HolzerDefinedTimeTheoremNineteenStatement := by
  have hnc : HolzerNCOneClass ⊆ HolzerAdvicePoly LogspaceL := by
    rw [← holzerDefinedTime_advice_eq_nc]
    exact holzerAdvicePoly_mono holzerDefinedTime_subset_logspace
  have hnon : HolzerNCOneClass ≠ HolzerAdvicePoly LogspaceNL := by
    intro h
    apply hsep
    apply Set.Subset.antisymm hnc
    rw [h]
    exact holzerAdvicePoly_mono holzerLogspaceL_subset_NL
  refine ⟨⟨⟨holzerDefinedTime_corollaryNine_forward.1, ?_⟩,
    ⟨holzerDefinedTime_corollaryNine_forward.2, ?_⟩⟩, ?_⟩
  · intro h
    exact (hsep (holzerDefinedTime_corollaryNine_advice.1 h)).elim
  · intro h
    exact (hnon (holzerDefinedTime_corollaryNine_advice.2 h)).elim
  · intro h
    exact (hsep (holzerDefinedTime_theoremNineteen_advice h)).elim


end Agafonov.Closing.Holzer2
