import Agafonov.MultiheadLanguage.SparseMembershipK
import Agafonov.MultiheadLanguage.SparseLower

/-!
# Theorem 9: the lower bound for `L_K`

Duris, Kralovic and Pardubska, *Tight hierarchy of data-independent multi-head automata*,
J. Comput. System Sci. 114 (2020), Theorem 9. The language `L_K` of Definition 5 has a sparse
family with `pairCount K = 1 + C(K - 1, 2)` nested pairs, so the interval splicing lower
bound excludes every nondeterministic `(K - 1)`-head machine, even with coincidence sensing.
-/

namespace Agafonov.MultiheadLanguage

/-- Theorem 9: `L_K` is not recognized by any `(K - 1)`-head nondeterministic machine. -/
theorem theorem9 : theorem9Statement := by
  intro K hK
  have hpair : (K - 1).choose 2 < pairCount K := by
    unfold pairCount
    omega
  exact sparse_lower_bound (SigmaK K) (pairCount K) (langK K) (sparseFamilyK K hK) (K - 1)
    (by omega) hpair

end Agafonov.MultiheadLanguage

#print axioms Agafonov.MultiheadLanguage.theorem9
