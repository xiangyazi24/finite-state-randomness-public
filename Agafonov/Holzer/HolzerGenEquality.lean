import Agafonov.Holzer.HolzerGenConverse

/-!
# General-alphabet nonuniform branching-program characterization

Holzer (2002), Lemma 12. The converse is proved by the scheduled
simulation; the forward direction is an explicit premise here.
-/

namespace Agafonov.Holzer

/-- Lemma 12, general alphabet: equality follows from the proved
converse and the supplied forward inclusion, with the same head
count, alphabet and determinism flag. -/
theorem HolzerGenLemmaTwelveStatement_of_inclusions
    (hfwd : ∀ (α : Type) [Finite α] [Nonempty α] (k : ℕ), 0 < k →
      ∀ det : Bool, HolzerNuClass α k det false ⊆ HolzerGenBPClass α k det) :
    HolzerGenLemmaTwelveStatement := by
  intro α hfin hne k hk det
  letI : Finite α := hfin
  letI : Nonempty α := hne
  exact Set.Subset.antisymm (hfwd α k hk det) (holzerGenBP_subset_nu α k hk det)

end Agafonov.Holzer

#print axioms Agafonov.Holzer.HolzerGenLemmaTwelveStatement_of_inclusions
