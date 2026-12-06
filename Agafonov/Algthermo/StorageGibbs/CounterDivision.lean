module
public import Agafonov.Algthermo.StorageGibbs.CounterTrace
@[expose] public section

/-!
# Counter traces for division and restoration

The divisibility test used by the two-counter simulation in
Proposition 7.4 of the half-barrier paper leaves the quotient and
remainder in the counters and finite control, respectively.
-/

namespace Agafonov.Algthermo.StorageGibbs

open Algthermo.Storage

noncomputable section

variable {r : ℕ} {Q : Type} [Fintype Q]
variable (first : Bit) (entry : Q) (P : Q → RegisterInstruction r Q)

local notation "M" => CounterMachine.control (CounterGambler.toCounterMachine (packedGambler first entry P))
local notation "cfg" => packedConfiguration first entry P

/-- Encode a prime remainder in the common bounded remainder state. -/
def remLabel (i : Fin r) (q : Fin ((twoCounterLayout r).p i)) :
    Fin (packedBound r+1) :=
  q.castLE (Nat.le_succ_of_le (packedBound_prime i))

private def divisionState (i : Fin r) (zero pos : Q)
    (z : (ℕ × ℕ) × Fin ((twoCounterLayout r).p i)) :=
  cfg (.divide i (remLabel i z.2) zero pos) z.1.1 z.1.2

private theorem divide_step_trace (i : Fin r) (zero pos : Q) (w : Word) (t n : ℕ)
    (z : (ℕ × ℕ) × Fin ((twoCounterLayout r).p i)) (ha : 0 < z.1.1)
    (ht : Control.trace M w t = some (divisionState first entry P i zero pos z,n)) :
    Control.trace M w (t+1) = some (divisionState first entry P i zero pos
      (divideSweep _ ((twoCounterLayout r).hp i).pos z),n) := by
  rcases z with ⟨⟨a,s⟩,rem⟩
  change 0 < a at ha
  have hp := (twoCounterLayout r).hp i
  by_cases h : rem.val+1 < (twoCounterLayout r).p i
  · let op : PackedAction (PackedLabel r (packedBound r) Q) (packedBound r) :=
      ⟨.divide i (remLabel i ⟨rem.val+1,h⟩) zero pos, -1, 0, le_max_left _ _, by simp⟩
    have hs := packedTrace_silent first entry P ht (act := op)
      (by simp [packedAction, counterPair, signs, h, ha, remLabel, op])
    have hd : ((a : ℤ)-1).toNat = a-1 := by omega
    simpa [divisionState, divideSweep, ha.ne', h, op, ← sub_eq_add_neg, hd] using hs
  · let op : PackedAction (PackedLabel r (packedBound r) Q) (packedBound r) :=
      ⟨.divide i (remLabel i ⟨0,hp.pos⟩) zero pos, -1, 1, le_max_left _ _, le_max_left _ _⟩
    have hs := packedTrace_silent first entry P ht (act := op)
      (by simp [packedAction, counterPair, signs, h, ha, remLabel, op])
    have hd : ((a : ℤ)-1).toNat = a-1 := by omega
    simpa [divisionState, divideSweep, ha.ne', h, op, ← sub_eq_add_neg, hd] using hs

private theorem divideLoop_trace (i : Fin r) (zero pos : Q) (w : Word) (t n : ℕ)
    (z : (ℕ × ℕ) × Fin ((twoCounterLayout r).p i)) (k : ℕ) (hk : k ≤ z.1.1)
    (ht : Control.trace M w t = some (divisionState first entry P i zero pos z,n)) :
    Control.trace M w (t+k) = some (divisionState first entry P i zero pos
      ((divideSweep _ ((twoCounterLayout r).hp i).pos)^[k] z),n) := by
  induction k with
  | zero => simpa using ht
  | succ k ih =>
      let z' := (divideSweep _ ((twoCounterLayout r).hp i).pos)^[k] z
      have hz := divideSweep_iterate_fst _ ((twoCounterLayout r).hp i).pos k z
      change z'.1.1 = z.1.1-k at hz
      have hpos : 0 < z'.1.1 := by omega
      have h := divide_step_trace first entry P i zero pos w (t+k) n z' hpos (ih (by omega))
      rw [Function.iterate_succ_apply']
      exact h

/-- The division loop reaches a zero first counter with the quotient
in scratch and the remainder in the control label. -/
theorem dividePacked_trace (i : Fin r) (zero pos : Q) (w : Word) (t n a : ℕ)
    (ht : Control.trace M w t = some (cfg (.divide i
        (remLabel i ⟨0,((twoCounterLayout r).hp i).pos⟩) zero pos) a 0,n)) :
    Control.trace M w (t+a) = some (cfg (.divide i
        (remLabel i ⟨a%(twoCounterLayout r).p i,
          Nat.mod_lt _ ((twoCounterLayout r).hp i).pos⟩) zero pos)
        0 (a/(twoCounterLayout r).p i),n) := by
  have h := divideLoop_trace first entry P i zero pos w t n
    ((a,0),⟨0,((twoCounterLayout r).hp i).pos⟩) a le_rfl ht
  simpa only [divideSweep_iterate, divisionState] using h

end

end Agafonov.Algthermo.StorageGibbs
