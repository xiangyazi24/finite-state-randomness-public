module
public import Agafonov.Closing.Holzer2.DefinedTimeComparisons
@[expose] public section

/-! # Complete-language tests for defined-time comparisons

Holzer (2002), Corollary 9 and Theorem 19. The uniform conclusions
can be tested on the specific complete languages of Lemma 7.
-/

namespace Agafonov.Closing.Holzer2

open Agafonov.Holzer Agafonov.Holzer.Logspace


private theorem uniformNC_eq_L_iff_layerGap :
    HolzerUniformNCClass = LogspaceL ↔ HolzerLayerGap true ∈ HolzerUniformNCClass := by
  constructor
  · intro h
    rw [h]
    exact holzerHeadsToLogspace_holds.1 2 (by decide)
      (holzerUniformClass_oneWay_subset 2 true (holzerLayerGap_oneWay true))
  · intro h
    apply Set.Subset.antisymm (holzerUniformNC_subset_definedTime.trans
      holzerDefinedTime_subset_logspace)
    intro A hA
    obtain ⟨f, hf, hr⟩ := holzerLogspaceL_layerProjection holzerIndexedArithmetic_holds A hA
    exact holzerUniformNC_projectionClosed_holds A _ f hf hr h

private theorem uniformNC_eq_NL_iff_layerGap :
    HolzerUniformNCClass = LogspaceNL ↔ HolzerLayerGap false ∈ HolzerUniformNCClass := by
  constructor
  · intro h
    rw [h]
    exact holzerHeadsToLogspace_holds.2 2 (by decide)
      (holzerUniformClass_oneWay_subset 2 false (holzerLayerGap_oneWay false))
  · intro h
    apply Set.Subset.antisymm (holzerUniformNC_subset_definedTime.trans
      (holzerDefinedTime_subset_logspace.trans holzerLogspaceL_subset_NL))
    intro A hA
    obtain ⟨f, hf, hr⟩ := holzerLogspaceNL_layerProjection holzerIndexedArithmetic_holds A hA
    exact holzerUniformNC_projectionClosed_holds A _ f hf hr h

/-- The converses in Corollary 9 are equivalent to uniform NC¹
membership for the corresponding fixed witnesses under the head inclusions. -/
theorem holzerDefinedTime_corollaryNine_iff_layerGap :
    HolzerDefinedTimeCorollaryNineStatement ↔
      ((HolzerUniformClass Bool 2 true true ⊆ (HolzerDiUnion .definedTime) →
        HolzerLayerGap true ∈ HolzerUniformNCClass) ∧
      (HolzerUniformClass Bool 2 false true ⊆ (HolzerDiUnion .definedTime) →
        HolzerLayerGap false ∈ HolzerUniformNCClass)) := by
  constructor
  · intro h
    exact ⟨fun hd => uniformNC_eq_L_iff_layerGap.mp (h.1.mpr hd),
      fun hn => uniformNC_eq_NL_iff_layerGap.mp (h.2.mpr hn)⟩
  · intro h
    exact ⟨⟨holzerDefinedTime_corollaryNine_forward.1,
        fun hd => uniformNC_eq_L_iff_layerGap.mpr (h.1 hd)⟩,
      ⟨holzerDefinedTime_corollaryNine_forward.2,
        fun hn => uniformNC_eq_NL_iff_layerGap.mpr (h.2 hn)⟩⟩

/-- Theorem 19 reduces to the deterministic complete witness under
its exact-head equality premise. -/
theorem holzerDefinedTime_theoremNineteen_iff_layerGap :
    HolzerDefinedTimeTheoremNineteenStatement ↔
      ((∃ k : ℕ, 2 ≤ k ∧
        HolzerUniformDiClass Bool k true false .definedTime =
          HolzerUniformClass Bool k true false) →
        HolzerLayerGap true ∈ HolzerUniformNCClass) := by
  exact ⟨fun h he => uniformNC_eq_L_iff_layerGap.mp (h he),
    fun h he => uniformNC_eq_L_iff_layerGap.mpr (h he)⟩

/-- The deterministic converse alone transfers Corollary 9 to
the exact-head premise of Theorem 19. -/
theorem holzerDefinedTime_theoremNineteen_of_det_converse
    (h : HolzerUniformClass Bool 2 true true ⊆ (HolzerDiUnion .definedTime) → HolzerUniformNCClass = LogspaceL) :
    HolzerDefinedTimeTheoremNineteenStatement := by
  rintro ⟨k, hk, he⟩
  apply h
  intro A hA
  refine ⟨k, by omega, ?_⟩
  rw [he]
  exact holzerUniform_det_mono hk (holzerUniformClass_oneWay_subset 2 true hA)

/-- Defined-time Corollary 9 implies defined-time Theorem 19. -/
theorem holzerDefinedTime_theoremNineteen_of_corollaryNine
    (h : HolzerDefinedTimeCorollaryNineStatement) :
    HolzerDefinedTimeTheoremNineteenStatement :=
  holzerDefinedTime_theoremNineteen_of_det_converse h.1.mpr

/-- Closure of ordinary L under the indexed projections suffices to
infer L = NL from the nondeterministic inclusion in Corollary 9. -/
theorem holzerDefinedTime_ndet_inclusion_implies_L_eq_NL
    (hclosed : HolzerReductionClosed LogspaceL HolzerIndexedProjectionRed)
    (h : HolzerUniformClass Bool 2 false true ⊆ (HolzerDiUnion .definedTime)) : LogspaceL = LogspaceNL := by
  apply Set.Subset.antisymm holzerLogspaceL_subset_NL
  intro A hA
  obtain ⟨f, hf, hr⟩ := holzerLogspaceNL_layerProjection holzerIndexedArithmetic_holds A hA
  exact hclosed A _ f hf hr
    (holzerDefinedTime_subset_logspace (h (holzerLayerGap_oneWay false)))

/-- The deterministic converse suffices for both parts of Corollary 9.
Under the nondeterministic premise it yields the uniform upper inclusion. -/
theorem holzerDefinedTime_corollaryNine_iff_det_converse :
    HolzerDefinedTimeCorollaryNineStatement ↔
      (HolzerUniformClass Bool 2 true true ⊆ (HolzerDiUnion .definedTime) → HolzerUniformNCClass = LogspaceL) := by
  constructor
  · intro h
    exact h.1.mpr
  · intro h
    refine ⟨⟨holzerDefinedTime_corollaryNine_forward.1, h⟩,
      ⟨holzerDefinedTime_corollaryNine_forward.2, ?_⟩⟩
    intro hn
    have hd : HolzerUniformClass Bool 2 true true ⊆ (HolzerDiUnion .definedTime) := by
      intro A hA
      obtain ⟨hf, hne, hk, q, M, _, how, hlang⟩ := hA
      exact hn ⟨hf, hne, hk, q, M, (fun he => by cases he), how, hlang⟩
    have hupper : (HolzerDiUnion .definedTime) ⊆ HolzerUniformNCClass := by
      rw [h hd]
      exact holzerDefinedTime_subset_logspace
    exact (holzerDefinedTime_corollaryNine_of_upper hupper).2.mpr hn


end Agafonov.Closing.Holzer2
