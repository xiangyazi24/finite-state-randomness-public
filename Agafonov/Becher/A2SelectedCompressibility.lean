import Agafonov.Becher.A2SelectionProof
import Agafonov.Becher.A2Compilers
import Agafonov.Becher.A2Infimum

/-!
# Selected compressibility without hypotheses

The conditional selection theorems of `A2SelectionProof` are discharged with the
two-output compiler of `A2Compilers` and the compressibility infimum of `A2Infimum`.
-/

namespace Agafonov.Becher.A2

/-- Selected compressibility, using the proved two-output compiler and infimum. -/
theorem selectedCompressibilityStatement_holds : selectedCompressibilityStatement :=
  selectedCompressibilityStatement_of_lemmas
    twoOutputCompilerStatement_holds compressibilityInfimumStatement_holds

end Agafonov.Becher.A2

#print axioms Agafonov.Becher.A2.selectedCompressibilityStatement_holds
