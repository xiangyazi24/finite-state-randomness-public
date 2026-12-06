module
public import Agafonov.Holzer.HolzerGenEquality
public import Agafonov.Holzer.HolzerGenForward
@[expose] public section

/-!
# General-alphabet nonuniform branching-program characterization

Holzer (2002), Lemma 12 over arbitrary finite nonempty alphabets: the
forward inclusion and the converse inclusion combine into the equality
of the two classes.
-/

namespace Agafonov.Holzer

/-- Lemma 12 over arbitrary finite nonempty alphabets. -/
theorem HolzerGenLemmaTwelveStatement_holds : HolzerGenLemmaTwelveStatement :=
  HolzerGenLemmaTwelveStatement_of_inclusions
    (fun α _ _ k _ det => holzerNu_subset_genBP α k det)

end Agafonov.Holzer
