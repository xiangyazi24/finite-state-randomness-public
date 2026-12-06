module
public import Agafonov.YaoRivest.ConsequenceUpperMismatch
public import Agafonov.YaoRivest.ConsequenceUpperTag
public import Agafonov.YaoRivest.ConsequenceLower
public import Agafonov.YaoRivest.ConsequenceTag
public import Agafonov.YaoRivest.ClosureRegular
public import Agafonov.YaoRivest.ClosureComplement
@[expose] public section

/-!
# Theorems 3 and 4 of Yao and Rivest

The upper halves (three heads for the mismatch language, two heads for the
tagged language) and the lower halves are combined with the proved closure
properties of the deterministic classes.
-/

namespace Agafonov.MultiheadLanguage

/-- Theorem 3 of Yao and Rivest. -/
theorem yrTheorem3Statement_holds : yrTheorem3Statement :=
  ⟨yrLangMismatch_upper_holds c1IntersectionRegularStatement_holds
      c1UnionStatement_holds,
    yrTheorem3_lower c1ComplementStatement_holds
      c1IntersectionRegularStatement_holds⟩

/-- Theorem 4 of Yao and Rivest. -/
theorem yrTheorem4Statement_holds : yrTheorem4Statement :=
  ⟨yrLangTag_upper_holds c1IntersectionRegularStatement_holds
      c1UnionStatement_holds,
    yrTheorem4_lower c1ComplementStatement_holds⟩

end Agafonov.MultiheadLanguage
