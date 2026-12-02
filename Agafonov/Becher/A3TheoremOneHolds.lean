import Agafonov.Becher.A3TheoremOne
import Agafonov.Becher.A3SerialRecode
import Agafonov.Becher.A3RowClock
import Agafonov.Becher.A3Records
import Agafonov.Becher.A3RecordsBound
import Agafonov.Becher.A3Defect
import Agafonov.Becher.A3PathLaw
import Agafonov.Becher.A3LineFair

/-!
# Theorem 1 of Alvarez, Becher and Carton, unconditionally

Every premise of `theoremOne_of_lemmas` is now a proved statement.
-/

namespace Agafonov.Becher.A3

/-- Theorem 1. -/
theorem theoremOneStatement_holds : theoremOneStatement :=
  theoremOne_of_lemmas commonSerialRatioStatement_holds
    stateEdgeFairStatement_holds ImbalanceCodingStatement_holds
    BalancedCodingStatement_holds AlignedPathLawStatement_holds
    ProductiveSelectionDefectStatement_holds EmissionBalanceStatement_holds

end Agafonov.Becher.A3

#print axioms Agafonov.Becher.A3.theoremOneStatement_holds
