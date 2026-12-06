module
public import Agafonov.MultiheadLanguage.Theorem8Done
public import Agafonov.MultiheadLanguage.Theorem9
public import Agafonov.MultiheadLanguage.AnBnLower
public import Agafonov.MultiheadLanguage.AnBnUpper
@[expose] public section

/-!
# Theorem 7 of Duris, Kralovic and Pardubska

For every `h ≥ 1` there are a finite alphabet and a language recognized by a deterministic
data-independent `(h+1)`-head machine without sensing and by no nondeterministic `h`-head
machine, even with sensing. For `h = 1` the witness is `a^n b^n`; for `h ≥ 2` it is `L_K`
with `K = h + 1`.
-/

namespace Agafonov.MultiheadLanguage

/-- Theorem 7. -/
theorem theorem7 : theorem7Statement := by
  intro h hh
  by_cases h1 : h = 1
  · subst h1
    exact ⟨Fin 2, inferInstance, langAnBn, anbn_upper, anbn_lower⟩
  · have hK : 3 ≤ h + 1 := by omega
    refine ⟨SigmaK (h + 1), inferInstance, langK (h + 1), theorem8 (h + 1) hK, ?_⟩
    have h9 := theorem9 (h + 1) hK
    simpa using h9

end Agafonov.MultiheadLanguage
