module
public import Agafonov.Algthermo.Heads.PairingTape
@[expose] public section

/-!
# Mask and alarm addresses on the pairing tape

The three-head separation (§4) masks the pairs at power-of-two
ranks. Each mask is also the leader bit of a possible alarm.
-/

namespace Agafonov.Algthermo.Heads

/-- A mask address is two positions after a synchronized round whose
completed pair number is a power of two. -/
def pairingMaskTime (A B : ℕ → Fin 2) (n : ℕ) : Prop :=
  ∃ j, n = j+2 ∧ pairingSync A B j ∧ ∃ e : ℕ, (pairingRun A B (j+1)).2.2 = 2^e

/-- Alarms win at the leader cell of an eligible mask equal to one. -/
def pairingAlarmAt (A B : ℕ → Fin 2) (n : ℕ) : Prop :=
  n % 4 = 0 ∧ pairingMaskTime A B (n/4) ∧ A (n/4) = 1

end Agafonov.Algthermo.Heads
