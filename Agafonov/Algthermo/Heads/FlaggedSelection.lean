module
public import Agafonov.Algthermo.Heads.FlaggedSource
public import Agafonov.Algthermo.Heads.FlaggedWitness
@[expose] public section

/-!
# The flag-and-copy separation

This is Theorem E of *Selection-based multi-head Kamae–Weiss*
(§3.7). Its all-head-normal input has a selected output of
adaptive dimension one half at every head count at least two.
-/

namespace Agafonov.Algthermo

open Agafonov.Algthermo.Heads MeasureTheory
open scoped ENNReal

/-- A single flagged rank-copy source witnesses the exact flagged selection statement. -/
theorem FlaggedSelection_holds : FlaggedSelectionStatement := by
  apply flaggedSelection_of_copyLaw (fairRootLaw FlagCopyRoots) copyFlags
    (fun x j => x (Sum.inr (Sum.inl (Sum.inl j))))
    (fun x j => x (Sum.inr (Sum.inl (Sum.inr j))))
    (fun x j => x (Sum.inr (Sum.inr j))) copyLagSchedule copyLagSchedule_mono
    copyLagSchedule_sublinear
  · intro n v
    have he : Function.Injective (fun i : Fin n =>
        (Sum.inr (Sum.inl (Sum.inl i.val)) : FlagCopyRoots)) := fun i j h =>
      Fin.ext (Sum.inl.inj (Sum.inl.inj (Sum.inr.inj h)))
    have h := fairRoot_injective_mass (fun i : Fin n =>
      (Sum.inr (Sum.inl (Sum.inl i.val)) : FlagCopyRoots)) v he
    simpa only [funext_iff,Fintype.card_fin] using h
  · exact flaggedRoot_ae_allHeadNormal

end Agafonov.Algthermo
