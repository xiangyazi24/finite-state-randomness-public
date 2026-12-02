import Agafonov.MatrixNormality.T36CommonRootSearch
import Agafonov.MatrixNormality.T36CommonRootBracket

/-!
# A valid common-root packet exists for every certified input

For Bienvenu, Cifuentes, and Gimbert (2026), Theorem 36
(arXiv:2604.12457v1). The algebraic half of existence (primitive element
and minimal polynomial) and the analytic half (a small rational bracket with
interval enclosures) give one valid packet for every certified input. The
certified search started at height zero then returns such a packet; the
existence statement is used only to show that the search terminates.
-/

namespace Agafonov.T36Exact

/-- Every certified input has a packet accepted by the checker. -/
theorem validPacket_exists {q m : ℕ} (I : T36InputCode q m) :
    Nonempty (ValidPacket I) :=
  validPacket_exists_of_certificate_family I
    (fun W => exists_commonRootCertificate I W)

/-- The common-root packet of a certified input, found by the certified
search over finite rational syntax. -/
def produceCommonRoot {q m : ℕ} (I : T36InputCode q m) : ValidPacket I :=
  produceCommonRootOfExists I (validPacket_exists I)

/-- The produced packet is accepted by the checker. -/
theorem produceCommonRoot_check {q m : ℕ} (I : T36InputCode q m) :
    checkCommonRoot I (produceCommonRoot I).val = true :=
  (produceCommonRoot I).property

end Agafonov.T36Exact

#print axioms Agafonov.T36Exact.validPacket_exists
#print axioms Agafonov.T36Exact.produceCommonRoot_check
