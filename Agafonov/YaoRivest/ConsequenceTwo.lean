module
public import Agafonov.YaoRivest.ConsequenceUpper
public import Agafonov.YaoRivest.ConsequenceLower
public import Agafonov.YaoRivest.ClosureRegular
public import Agafonov.YaoRivest.ClosureComplement
@[expose] public section

/-!
# Theorem 2 and Corollary C2 of Yao and Rivest, unconditionally

The upper half (`yr_lang_complement_upper_holds`), the lower half
(`yrTheorem2_lower`) and the closure properties of the deterministic
classes are combined.
-/

namespace Agafonov.MultiheadLanguage

/-- Theorem 2 of Yao and Rivest. -/
theorem yrTheorem2Statement_holds : yrTheorem2Statement := fun k hk =>
  ⟨yr_lang_complement_upper_holds c1IntersectionRegularStatement_holds
      c1UnionStatement_holds k hk,
    yrTheorem2_lower c1ComplementStatement_holds k hk⟩

/-- Corollary C2: deterministic classes are properly contained. -/
theorem c2Statement_holds : c2Statement :=
  c2Statement_of_theorem2 yrTheorem2Statement_holds

end Agafonov.MultiheadLanguage
