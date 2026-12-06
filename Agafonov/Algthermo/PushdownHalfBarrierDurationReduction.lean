module
public import Agafonov.Algthermo.PushdownEntropyDurationReduction
public import Agafonov.Algthermo.PushdownHalfBarrierReduction
@[expose] public section

/-! Reduction of both dimension inequalities to the finite supply of
segment descriptions. -/

namespace Agafonov.Algthermo.Storage

/-- The same segment-description obligation suffices for the arbitrary
fair-mass class statement and for the named pushdown classes. -/
theorem halfBarrier_of_sliceDescriptorBudget
    (h : SliceDescriptorBudget) : halfBarrierStatement :=
  halfBarrier_of_finiteWordEntropy (finiteWordEntropy_of_sliceDescriptorBudget h)

end Agafonov.Algthermo.Storage
