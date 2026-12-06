module
public import Agafonov.Holzer.UniformIndexedArithmetic
public import Agafonov.Holzer.IndexedFormulaSubst
@[expose] public section

/-!
# Reduction closure of uniform NC¹ under the indexed projections, unconditionally
-/

namespace Agafonov.Holzer

/-- Holzer, Theorem 8 and Corollary 27: the L-uniform `NC¹` is closed under the indexed
projection reductions (no hypothesis). -/
theorem holzerUniformNC_projectionClosed_holds :
    HolzerReductionClosed HolzerUniformNCClass HolzerIndexedProjectionRed :=
  holzerUniformNC_projectionClosed_of_arithmetic holzerIndexedArithmetic_holds

end Agafonov.Holzer
