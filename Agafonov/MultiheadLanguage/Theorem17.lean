module
public import Agafonov.MultiheadLanguage.SepSplice
public import Agafonov.MultiheadLanguage.SepHybrid
public import Agafonov.MultiheadLanguage.SepUpper
@[expose] public section

/-!
# Theorem 17

Duris, Kralovic and Pardubska, *Tight hierarchy of data-independent multi-head automata*,
J. Comput. System Sci. 114 (2020), Theorem 17. The language of two equal separated binary
runs is recognized by a deterministic two-head machine without sensing (`SepUpper`), but by
no deterministic data-independent machine with any number of heads, even with sensing
(`SepSplice` with the hybrid exclusion of `SepHybrid`).
-/

namespace Agafonov.MultiheadLanguage

/-- Theorem 17. -/
theorem theorem17 : theorem17Statement :=
  ⟨langSep_mem_RD,
    langSep_not_mem_RDi_of_hybrid fun h d a hd ha u v huv =>
      sepWord_hybrid_not_mem h d a hd ha u v huv⟩

end Agafonov.MultiheadLanguage
