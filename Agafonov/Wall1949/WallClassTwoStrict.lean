import Agafonov.Wall1949.WallPeriodicClassOne
import Agafonov.Wall1949.WallPeriodicNotClassTwo

/-!
# Class II is a proper subclass of Class I

Wall (1949), Section 2, lines 22–24: in every radix `r ≥ 2` the real whose
digits recur as `0, 1, ..., r - 1` is simply normal (Class I) but not
normal (not Class II), because the word `00` never occurs. Together with
the compiled inclusion `wallClassII_implies_classI` this makes the
inclusion of Class II in Class I strict.
-/

namespace Agafonov.Wall1949

/-- Class II is a proper subclass of Class I in every radix `r ≥ 2`,
witnessed by the recurring radix word. Wall (1949), Section 2,
lines 22–24. -/
theorem wallClassII_ssubset_classI (r : ℕ) (hr : 2 ≤ r) :
    {x : ℝ | WallClassII r hr x} ⊂ {x : ℝ | WallClassI r hr x} :=
  Set.ssubset_iff_subset_ne.mpr
    ⟨fun x hx => wallClassII_implies_classI r hr x hx,
      fun heq => wallPeriodic_not_classII r hr (by
        have hmem : wallPeriodicReal r hr ∈ {x : ℝ | WallClassII r hr x} := by
          rw [heq]
          exact wallPeriodic_classI r hr
        exact hmem)⟩

#print axioms Agafonov.Wall1949.wallClassII_ssubset_classI

end Agafonov.Wall1949
