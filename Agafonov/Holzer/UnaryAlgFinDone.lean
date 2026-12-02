import Agafonov.Holzer.UnaryAlgFin
import Agafonov.Holzer.UnaryAlgEncode
import Agafonov.Holzer.UnaryAlgFarCheckpoint
import Agafonov.Holzer.CorollaryEighteen

/-!
# The strict unary two-way head hierarchy

The register encoder and the far checkpoint supply the two commands used
by the diagonal simulator of Holzer's Theorem 17. The resulting unary
separations give Corollary 18 on finite nonempty alphabets.
-/

namespace Agafonov.Holzer.Alg

theorem mainLoop_at_diagRadix (n : ℕ) (hn : 0 < n) : MainLoopSpec n (diagRadix n) :=
  mainLoop_of_encoder_round (diagRadix_prime n).two_le (encodeTable (diagRadix_prime n).two_le)
    (round_of_far (farCheckpoint _ (diagRadix_prime n) hn))

/-- Every positive unary head count admits a deterministic hierarchy witness. -/
theorem unaryHierarchySupplier : HolzerUnaryHierarchySupplier :=
  unaryHierarchySupplier_of_mainLoop mainLoop_at_diagRadix

#print axioms mainLoop_at_diagRadix
#print axioms unaryHierarchySupplier

end Agafonov.Holzer.Alg

namespace Agafonov.Holzer

/-- Strict deterministic two-way data-independent head hierarchies in the defined-time
and full trajectory models (Holzer, Corollary 18). -/
theorem holzerCorollaryEighteen (α : Type) [Fintype α] [Nonempty α] (k : ℕ) (hk : 0 < k) :
    HolzerProperInclusion
      (HolzerUniformDiClass α k true false .definedTime)
      (HolzerUniformDiClass α (k + 1) true false .definedTime) ∧
    HolzerProperInclusion
      (HolzerUniformDiClass α k true false .full)
      (HolzerUniformDiClass α (k + 1) true false .full) :=
  HolzerCorollaryEighteenStatement_holds Alg.unaryHierarchySupplier α inferInstance inferInstance k hk

#print axioms holzerCorollaryEighteen

end Agafonov.Holzer
