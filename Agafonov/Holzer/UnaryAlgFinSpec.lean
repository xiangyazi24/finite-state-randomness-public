import Agafonov.Holzer.UnaryAlgLoopPadding
import Mathlib.Data.Nat.Prime.Infinite

/-!
# Main-loop contract for the unary hierarchy

Holzer's Theorem 17 uses a radix large enough to pack all scalar registers
into one head position. The power and table-header checks precede the loop.
The loop consumes the decoded table on the indicated input and returns an
acceptance bit.
-/

namespace Agafonov.Holzer.Alg

open Agafonov.Holzer Agafonov.Holzer.Diag

/-- The least prime large enough to pack the register layout. -/
noncomputable def diagRadix (n : ℕ) : ℕ :=
  Nat.find (Nat.exists_infinite_primes (∏ i : Fin (Rn n), Nat.nth Nat.Prime i.val))

/-- The selected radix is prime, as required by the exact division passes. -/
theorem diagRadix_prime (n : ℕ) : (diagRadix n).Prime :=
  (Nat.find_spec (Nat.exists_infinite_primes _)).2

/-- All of the compiler's packing primes fit within the selected radix. -/
theorem diagRadix_pack (n : ℕ) : ∏ i : Fin (Rn n), Nat.nth Nat.Prime i.val ≤ diagRadix n :=
  (Nat.find_spec (Nat.exists_infinite_primes _)).1

/-- The simulation starts at the decoded width and table, with every slot at one. -/
def MainLoopEntry (n B W M e : ℕ) (s : RMState (Rn n) n) : Prop :=
  Odd e ∧ (∃ j, W = e * 2 ^ j) ∧ initCutoff n B e ≤ W ∧
    M = B ^ (W - 1) ∧ s = startRM n W e

/-- The simulation returns a Boolean flag for blocking in a nonfinal state. -/
def MainLoopExit (n B M e : ℕ) (s : RMState (Rn n) n) : Prop :=
  s.reg (rAccept n) ≤ 1 ∧
    (s.reg (rAccept n) = 1 ↔ BlocksNon (B * M) (codeTab (n + 1) e))

/-- The outer command reaches the original width gate before testing the extra
space for the transformed code. Its accept bit includes both the extra test
and the nonfinal blocking predicate of the source table. -/
def SourceLoopExit (n B W M e : ℕ) (s : RMState (Rn n) n) : Prop :=
  s.reg (rAccept n) ≤ 1 ∧ (s.reg (rAccept n) = 1 ↔
    paddedCutoff n B e ≤ W ∧ BlocksNon (B * M) (codeTab (n + 1) e))

/-- One register program decides the padded diagonal at every entry produced
by the width and header initializer of Holzer's Theorem 17. -/
def MainLoopSpec (n B : ℕ) : Prop :=
  RT (α := ℕ) B
    (fun W M e s => MainLoopEntry n B W M e s)
    (fun W M e s => SourceLoopExit n B W M e s)

#print axioms diagRadix_prime
#print axioms diagRadix_pack

end Agafonov.Holzer.Alg
