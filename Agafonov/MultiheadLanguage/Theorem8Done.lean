module
public import Agafonov.MultiheadLanguage.Theorem8
public import Agafonov.MultiheadLanguage.Theorem8PrefaceRun
public import Agafonov.MultiheadLanguage.Theorem8Preface
public import Agafonov.MultiheadLanguage.Theorem8PhaseOrbit
public import Agafonov.MultiheadLanguage.Theorem8Closing
@[expose] public section

/-!
# Theorem 8 of Duris, Kralovic and Pardubska

Assembly of the four claims (valid-length preface, rejection of invalid
prefaces, phase orbit, closing) into the statement of Theorem 8:
for every `K ≥ 3` the language `langK K` is recognised by a deterministic
data-independent `K`-head machine.
-/

namespace Agafonov.MultiheadLanguage

/-- Theorem 8: `langK K ∈ RDi (SigmaK K) K false` for every `K ≥ 3`. -/
theorem theorem8 : theorem8Statement :=
  theorem8_of_claims (fun K hK => prefaceClaim_holds K hK)
    (fun K hK => prefaceRejectClaim_holds K hK)
    (fun K hK => phaseClaim_holds K hK)
    (fun K hK => closingClaim_holds K hK)

end Agafonov.MultiheadLanguage
