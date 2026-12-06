module
public import Agafonov.Algthermo.Heads.PairingCapitalRate
public import Agafonov.Algthermo.Heads.PairingDimension
@[expose] public section

/-!
# Adaptive three-head separation

In the construction of *Three heads are necessary* (§§4–7),
the same pairing tape has full finite-head dimension and lets
a three-head gambler grow monotonically with polynomial
exponent one half.
-/

namespace Agafonov.Algthermo

open Algthermo.Heads MeasureTheory

/-- The full-dimension pairing tape and the alarm gambler give the
exact three-head separation with the prescribed exponent. -/
theorem ThreeHeadSeparation_holds : ThreeHeadSeparationStatement := by
  obtain ⟨q,G,hG⟩ := pairing_ae_alarm_exponent
  obtain ⟨z,hfull,hcap⟩ := (pairingTape_ae_allHeadNormal.and hG).exists
  exact ⟨pairedProductTape z,hfull,q,G,hcap⟩

end Agafonov.Algthermo
