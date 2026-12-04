import Agafonov.Algthermo.FiniteWordEntropyAssembly
import Agafonov.Algthermo.PushdownHalfBarrierReduction

/-! The half-barrier inequality for arbitrary pushdown mass classes and the
named timed pushdown classes. -/

namespace Agafonov.Algthermo.Storage

theorem halfBarrier_holds : halfBarrierStatement :=
  halfBarrier_of_finiteWordEntropy finiteWordEntropy_holds

end Agafonov.Algthermo.Storage
