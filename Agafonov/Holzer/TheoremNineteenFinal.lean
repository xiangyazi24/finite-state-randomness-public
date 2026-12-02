import Agafonov.Holzer.UniformTheoremEight
import Agafonov.Holzer.HierarchyProof

/-!
# Holzer, Theorem 19, with the suppliers discharged

`HolzerTheoremNineteenStatement_holds` is parametric in the class `NC¹`, the reduction family
and the suppliers (inclusion in `L`, the characterization by Theorem 8, a complete language
from Lemma 7, reduction closure).  Theorems 6, 8, Lemma 7 and the closure are now theorems, so
the concrete statement follows: if `DiDFA(k) = DFA(k)` for some `k ≥ 2`, then `NC¹ = L`.
-/

namespace Agafonov.Holzer

open Logspace

/-- Holzer, Theorem 19, unconditionally, for the full or synchronized trajectory convention
and the indexed projection reductions. -/
theorem holzerTheoremNineteen_holds (mode : HolzerTrajectory)
    (hm : mode = .full ∨ mode = .synchronized)
    (hk : ∃ k : ℕ, 2 ≤ k ∧
      HolzerUniformDiClass Bool k true false mode = HolzerUniformClass Bool k true false) :
    HolzerUniformNCClass = LogspaceL := by
  have h8 := holzerTheoremEight_holds mode hm
  have h6 := holzerHeadsToLogspace_holds
  obtain ⟨⟨G, hG, hc⟩, _⟩ := holzerLemmaSeven_holds
  have hsub : HolzerUniformNCClass ⊆ LogspaceL := by
    rw [h8.2]
    rintro A ⟨k, hk, hA⟩
    exact h6.1 k hk (holzerUniformDiClass_subset k true false mode hA)
  exact HolzerTheoremNineteenStatement_holds HolzerUniformNCClass LogspaceL
    HolzerIndexedProjectionRed mode hm hsub h8.2
    ⟨G, hG, h6.1 2 (by omega) (holzerUniformClass_oneWay_subset 2 true hG), hc⟩
    holzerUniformNC_projectionClosed_holds hk

#print axioms Agafonov.Holzer.holzerTheoremNineteen_holds

end Agafonov.Holzer
