module
public import Agafonov.Closing.Holzer2.DefinedTimeComparisons
@[expose] public section

/-!
# Complete languages at defined times

Holzer (2002), Corollary 9 and Theorem 19. Under closure of the
defined-time union under indexed literal projections, its two
complete-language tests have exact uniform comparisons.
-/

namespace Agafonov.Closing.Holzer2

open Agafonov.Holzer Agafonov.Holzer.Logspace


/-- Under projection closure, deterministic two-head accessibility
tests equality of the defined-time union with L. -/
theorem holzerDefinedTime_complete_det_iff
    (hclosed : HolzerReductionClosed (HolzerDiUnion .definedTime) HolzerIndexedProjectionRed) :
    HolzerUniformClass Bool 2 true true ⊆ (HolzerDiUnion .definedTime) ↔ (HolzerDiUnion .definedTime) = LogspaceL := by
  constructor
  · intro h
    obtain ⟨⟨G, hG, hreduce⟩, _⟩ := holzerLemmaSeven_holds
    apply Set.Subset.antisymm holzerDefinedTime_subset_logspace
    intro A hA
    obtain ⟨f, hf, hr⟩ := hreduce A hA
    exact hclosed A G f hf hr (h hG)
  · intro h
    rw [h]
    exact fun A hA => holzerHeadsToLogspace_holds.1 2 (by decide)
      (holzerUniformClass_oneWay_subset 2 true hA)

/-- Under the same closure, nondeterministic two-head accessibility
tests equality of the defined-time union with NL. -/
theorem holzerDefinedTime_complete_ndet_iff
    (hclosed : HolzerReductionClosed (HolzerDiUnion .definedTime) HolzerIndexedProjectionRed) :
    HolzerUniformClass Bool 2 false true ⊆ (HolzerDiUnion .definedTime) ↔ (HolzerDiUnion .definedTime) = LogspaceNL := by
  constructor
  · intro h
    obtain ⟨_, ⟨G, hG, hreduce⟩⟩ := holzerLemmaSeven_holds
    apply Set.Subset.antisymm (holzerDefinedTime_subset_logspace.trans holzerLogspaceL_subset_NL)
    intro A hA
    obtain ⟨f, hf, hr⟩ := hreduce A hA
    exact hclosed A G f hf hr (h hG)
  · intro h
    rw [h]
    exact fun A hA => holzerHeadsToLogspace_holds.2 2 (by decide)
      (holzerUniformClass_oneWay_subset 2 false hA)

/-- With projection closure, the two uniform converses reduce to
one implication about the defined-time deterministic union. -/
theorem holzerDefinedTime_corollaryNine_iff_uniform_collapse
    (hclosed : HolzerReductionClosed (HolzerDiUnion .definedTime) HolzerIndexedProjectionRed) :
    HolzerDefinedTimeCorollaryNineStatement ↔
      ((HolzerDiUnion .definedTime) = LogspaceL → HolzerUniformNCClass = LogspaceL) := by
  constructor
  · intro h he
    exact h.1.mpr ((holzerDefinedTime_complete_det_iff hclosed).mpr he)
  · intro h
    refine ⟨⟨holzerDefinedTime_corollaryNine_forward.1, ?_⟩,
      ⟨holzerDefinedTime_corollaryNine_forward.2, ?_⟩⟩
    · exact fun hm => h ((holzerDefinedTime_complete_det_iff hclosed).mp hm)
    · intro hm
      have he := (holzerDefinedTime_complete_ndet_iff hclosed).mp hm
      have hl : LogspaceNL ⊆ LogspaceL := by
        rw [← he]
        exact holzerDefinedTime_subset_logspace
      have hln : LogspaceL = LogspaceNL :=
        Set.Subset.antisymm holzerLogspaceL_subset_NL hl
      exact (h (he.trans hln.symm)).trans hln

/-- Under projection closure, the implication in the preceding
comparison also suffices for defined-time Theorem 19. -/
theorem holzerDefinedTime_theoremNineteen_of_uniform_collapse
    (hclosed : HolzerReductionClosed (HolzerDiUnion .definedTime) HolzerIndexedProjectionRed)
    (h : (HolzerDiUnion .definedTime) = LogspaceL → HolzerUniformNCClass = LogspaceL) :
    HolzerDefinedTimeTheoremNineteenStatement := by
  rintro ⟨k, hk, he⟩
  apply h
  apply (holzerDefinedTime_complete_det_iff hclosed).mp
  intro A hA
  refine ⟨k, by omega, ?_⟩
  rw [he]
  exact holzerUniform_det_mono hk (holzerUniformClass_oneWay_subset 2 true hA)


end Agafonov.Closing.Holzer2
