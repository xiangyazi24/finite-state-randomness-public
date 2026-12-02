import Agafonov.Holzer.TrajectoryComparisons

/-!
# Uniform complexity comparisons at defined times

Holzer, Theorems 8 and 19 and Corollary 9. The defined-time union lies
between uniform NC¹ and L. The upper inclusion into NC¹ is the missing
comparison for transferring the two corollaries.
-/

namespace Agafonov.Holzer

open Logspace

/-- The NC¹-to-heads direction of Theorem 8 holds at defined times. -/
theorem holzerUniformNC_subset_definedTime :
    HolzerUniformNCClass ⊆ HolzerDiUnion .definedTime := by
  intro A hA
  have h : A ∈ HolzerDiUnion .full :=
    (holzerTheoremEight_holds .full (Or.inl rfl)).2 ▸ hA
  obtain ⟨k, hk, hf, hn, hk', q, M, hd, hw, hp, hl⟩ := h
  exact ⟨k, hk, hf, hn, hk', q, M, hd, hw, HolzerF_implies_P hp, hl⟩

/-- Theorem 6 gives an L upper bound on the defined-time union in Theorem 8. -/
theorem holzerDefinedTime_subset_logspace :
    HolzerDiUnion .definedTime ⊆ LogspaceL := by
  rintro A ⟨k, hk, hA⟩
  exact holzerHeadsToLogspace_holds.1 k hk
    (holzerUniformDiClass_subset k true false .definedTime hA)

/-- The forward implications of Corollary 9 hold at defined times. -/
theorem holzerDefinedTime_corollaryNine_forward :
    (HolzerUniformNCClass = LogspaceL →
      HolzerUniformClass Bool 2 true true ⊆ HolzerDiUnion .definedTime) ∧
    (HolzerUniformNCClass = LogspaceNL →
      HolzerUniformClass Bool 2 false true ⊆ HolzerDiUnion .definedTime) := by
  constructor
  · intro he A hA
    apply holzerUniformNC_subset_definedTime
    rw [he]
    exact holzerHeadsToLogspace_holds.1 2 (by decide)
      (holzerUniformClass_oneWay_subset 2 true hA)
  · intro he A hA
    apply holzerUniformNC_subset_definedTime
    rw [he]
    exact holzerHeadsToLogspace_holds.2 2 (by decide)
      (holzerUniformClass_oneWay_subset 2 false hA)

/-- At defined times the two converses in Corollary 9 follow from the
NC¹ upper bound in Theorem 8. -/
theorem holzerDefinedTime_corollaryNine_of_upper
    (hupper : HolzerDiUnion .definedTime ⊆ HolzerUniformNCClass) :
    HolzerDefinedTimeCorollaryNineStatement := by
  obtain ⟨⟨Gd, hd, hredD⟩, ⟨Gn, hn, hredN⟩⟩ := holzerLemmaSeven_holds
  have hL := holzerUniformNC_subset_definedTime.trans holzerDefinedTime_subset_logspace
  refine ⟨⟨holzerDefinedTime_corollaryNine_forward.1, ?_⟩,
    ⟨holzerDefinedTime_corollaryNine_forward.2, ?_⟩⟩
  · intro h
    apply Set.Subset.antisymm hL
    intro A hA
    obtain ⟨f, hf, hreduce⟩ := hredD A hA
    exact holzerUniformNC_projectionClosed_holds A Gd f hf hreduce (hupper (h hd))
  · intro h
    apply Set.Subset.antisymm (hL.trans holzerLogspaceL_subset_NL)
    intro A hA
    obtain ⟨f, hf, hreduce⟩ := hredN A hA
    exact holzerUniformNC_projectionClosed_holds A Gn f hf hreduce (hupper (h hn))

/-- At defined times Theorem 19 follows from the NC¹ upper bound in Theorem 8. -/
theorem holzerDefinedTime_theoremNineteen_of_upper
    (hupper : HolzerDiUnion .definedTime ⊆ HolzerUniformNCClass) :
    HolzerDefinedTimeTheoremNineteenStatement := by
  rintro ⟨k, hk, he⟩
  apply (holzerDefinedTime_corollaryNine_of_upper hupper).1.mpr
  intro A hA
  refine ⟨k, by omega, ?_⟩
  rw [he]
  exact holzerUniform_det_mono hk (holzerUniformClass_oneWay_subset 2 true hA)

#print axioms holzerUniformNC_subset_definedTime
#print axioms holzerDefinedTime_subset_logspace
#print axioms holzerDefinedTime_corollaryNine_forward
#print axioms holzerDefinedTime_corollaryNine_of_upper
#print axioms holzerDefinedTime_theoremNineteen_of_upper

end Agafonov.Holzer
