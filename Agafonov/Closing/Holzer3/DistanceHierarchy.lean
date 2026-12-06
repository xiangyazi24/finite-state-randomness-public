module
public import Agafonov.Closing.Holzer.AlphabetTransfer
public import Agafonov.Closing.Holzer2.DistanceWidthComparisons
@[expose] public section

/-!
# Shortest-distance width and the first two head counts

Holzer (2002), Lemma 12, Corollary 23 and the hierarchy question on pp. 110
and 115. Under the unrestricted shortest-distance reading, the full width
assertion is equivalent to the first two head counts coinciding at both
determinism flags. Its negation separates the nonuniform complexity classes.
-/

namespace Agafonov.Closing.Holzer3

open Agafonov.Holzer Agafonov.Holzer.Logspace

/-- Testing one versus two heads is sufficient for the entire frozen
shortest-distance Lemma 12, for the binary alphabet of the statement. -/
theorem dagWidthLemmaTwelve_iff_firstTwoHeads :
    HolzerDagWidthLemmaTwelveStatement ↔
      ∀ det, HolzerNuClass Bool 1 det false = HolzerNuClass Bool 2 det false := by
  rw [Agafonov.Closing.Holzer.dagWidthLemmaTwelve_iff_collapse]
  constructor
  · intro h det
    exact (h 1 det Nat.one_pos).trans (h 2 det (by decide)).symm
  · intro h k det hk
    have eqOne (j : ℕ) (hj : 0 < j) :
        HolzerNuClass Bool j det false = HolzerNuClass Bool 1 det false :=
      HolzerBinaryCorollaryTwentyThree_holds 1 det Nat.one_pos (h det) j hj
    apply Set.ext
    intro A
    rw [HolzerTheoremThirteenStatement_holds det A]
    constructor
    · exact fun hA => ⟨k, hk, hA⟩
    · rintro ⟨j, hj, hA⟩
      rw [eqOne k hk]
      rwa [eqOne j hj] at hA

/-- A refutation of the unrestricted distance-width Lemma 12 would in
particular separate nonuniform NC¹ from NL with polynomial advice. -/
theorem dagWidthLemmaTwelve_failure_separates
    (h : ¬ HolzerDagWidthLemmaTwelveStatement) :
    HolzerNCOneClass ≠ HolzerAdvicePoly LogspaceNL := fun he =>
  h (Holzer2.dagWidthCorollaryEleven_implies_lemmaTwelve
    (Holzer2.dagWidthCorollaryEleven_iff_nc_eq_nlAdvice.mpr he))

end Agafonov.Closing.Holzer3
