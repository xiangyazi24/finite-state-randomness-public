module
public import Agafonov.Algthermo.StorageGibbs.CounterProgram
@[expose] public section

/-!
# Counter traces for packed arithmetic

Each multiplication and transfer in Proposition 7.4 of the
half-barrier paper is a finite block of ordinary silent transitions
in the frozen machine.
-/

namespace Agafonov.Algthermo.StorageGibbs

open Algthermo.Storage

noncomputable section

/-- Interpret an ordered pair as the two physical counters. -/
def counterPair (a s : ℕ) : Fin 2 → ℕ := fun i => if i = 0 then a else s

variable {r : ℕ} {Q : Type} [Fintype Q]
variable (first : Bit) (entry : Q) (P : Q → RegisterInstruction r Q)

local notation "G" => packedGambler first entry P
local notation "M" => CounterMachine.control (CounterGambler.toCounterMachine (packedGambler first entry P))

/-- Counter configuration at a particular microinstruction. -/
def packedConfiguration (q : PackedLabel r (packedBound r) Q) (a s : ℕ) :
    Fin (CounterMachine.states (CounterGambler.toCounterMachine G)) × (Fin 2 → ℕ) :=
  (packedCode r Q q, counterPair a s)

local notation "cfg" => packedConfiguration

private theorem packedConfiguration_signs (a s : ℕ) :
    signs (counterPair a s) = fun i => if i = 0 then decide (0 < a) else decide (0 < s) := by
  funext i
  by_cases hi : i = 0 <;> simp [counterPair, signs, hi]

/-- A defined silent arithmetic step preserves the real input cursor. -/
theorem packedTrace_silent {w : Word} {t n a s : ℕ} {q : PackedLabel r (packedBound r) Q}
    {act : PackedAction (PackedLabel r (packedBound r) Q) (packedBound r)}
    (ht : Control.trace M w t = some (cfg first entry P q a s,n))
    (ha : packedAction entry P q (signs (counterPair a s)) none = some act) :
    Control.trace M w (t+1) = some (cfg first entry P act.next
      ((a : ℤ) + act.a).toNat ((s : ℤ) + act.s).toNat,n) := by
  have htable :
      CounterMachine.table (CounterGambler.toCounterMachine G) (packedCode r Q q) (signs (counterPair a s)) none =
        some (packedCode r Q act.next, actionWeights act) := by
    change (packedAction entry P ((packedCode r Q).symm (packedCode r Q q))
      (signs (counterPair a s)) none).map _ = _
    simp [ha]
  have hsilent : Control.silent M (cfg first entry P q a s) = true := by
    change (CounterMachine.table (CounterGambler.toCounterMachine G)
      (packedCode r Q q) (signs (counterPair a s)) none).isSome = true
    rw [htable]
    rfl
  have hadv : Control.advance M (cfg first entry P q a s) none =
      some (cfg first entry P act.next ((a : ℤ) + act.a).toNat ((s : ℤ) + act.s).toNat) := by
    change (do
      let (j, v) ← CounterMachine.table (CounterGambler.toCounterMachine G)
        (packedCode r Q q) (signs (counterPair a s)) none
      return (j, fun i => ((counterPair a s i : ℤ) + v i).toNat)) = _
    rw [htable]
    change some (packedCode r Q act.next,
      fun i => ((counterPair a s i : ℤ) + actionWeights act i).toNat) = _
    apply congrArg some
    apply Prod.ext
    · rfl
    · funext i
      by_cases hi : i = 0 <;> simp [hi, counterPair, actionWeights, packedConfiguration]
  rw [Control.trace, ht]
  change (if Control.silent M (cfg first entry P q a s) = true then
    _ else _) = _
  rw [ite_eq_left hsilent, hadv]
  rfl

private theorem toNat_add_nats (a s : ℕ) : ((a : ℤ) + (s : ℤ)).toNat = a+s := by
  rw [← Int.natCast_add, Int.toNat_natCast]

private theorem toNat_add_product (a s p : ℕ) : ((a : ℤ) + (s : ℤ)*(p : ℤ)).toNat = a+s*p := by
  rw [← Int.natCast_mul, toNat_add_nats]

private theorem mulLoop_trace (i : Fin r) (next : Q) (w : Word) (t n a s : ℕ)
    (ht : Control.trace M w t = some (cfg first entry P (.multiply i next) a s,n)) :
    Control.trace M w (t+a) = some (cfg first entry P (.multiply i next) 0
      (s + (twoCounterLayout r).p i * a),n) := by
  induction a generalizing s t with
  | zero => simpa using ht
  | succ a ih =>
      let step : PackedAction (PackedLabel r (packedBound r) Q) (packedBound r) :=
        ⟨.multiply i next, -1, (twoCounterLayout r).p i, le_max_left _ _,
          by simpa using packedBound_prime i⟩
      have h := packedTrace_silent first entry P ht (act := step)
        (by simp [packedAction, packedConfiguration_signs, step])
      have h' : Control.trace M w (t+1) = some (cfg first entry P (.multiply i next) a
          (s+(twoCounterLayout r).p i),n) := by simpa [step, toNat_add_nats] using h
      simpa [Nat.mul_succ, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using
        ih (t := t+1) (s := s+(twoCounterLayout r).p i) h'

/-- The accumulation loop goes to the transfer phase after it has
moved every unit of the old packed value. Its duration is controlled
by the value, rather than by the current input length. -/
theorem multiplyPacked_trace (i : Fin r) (next : Q) (w : Word) (t n a s : ℕ)
    (ht : Control.trace M w t = some (cfg first entry P (.multiply i next) a s,n)) :
    Control.trace M w (t+a+1) = some (cfg first entry P (.transfer none next) 0
      (s + (twoCounterLayout r).p i * a), n) := by
  have h := mulLoop_trace first entry P i next w t n a s ht
  simpa [actionNop, toNat_add_product] using packedTrace_silent first entry P h
    (act := actionNop (.transfer none next))
    (by simp [packedAction, packedConfiguration_signs])

private theorem transferLoop_trace (i : Option (Fin r)) (next : Q) (w : Word) (t n a s : ℕ)
    (ht : Control.trace M w t = some (cfg first entry P (.transfer i next) a s,n)) :
    Control.trace M w (t+s) = some (cfg first entry P (.transfer i next) (a + multiplier i * s) 0,n) := by
  induction s generalizing a t with
  | zero => simpa using ht
  | succ s ih =>
      let step : PackedAction (PackedLabel r (packedBound r) Q) (packedBound r) :=
        ⟨.transfer i next, multiplier i, -1, by simpa using multiplier_bound i,
          le_max_left _ _⟩
      have h := packedTrace_silent first entry P ht (act := step)
        (by simp [packedAction, packedConfiguration_signs, step, show (1 : Fin 2) ≠ 0 by decide])
      have h' : Control.trace M w (t+1) = some (cfg first entry P (.transfer i next)
          (a+multiplier i) s,n) := by simpa [step, toNat_add_nats] using h
      simpa [Nat.mul_succ, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using
        ih (t := t+1) (a := a+multiplier i) h'

/-- The transfer loop clears scratch and arrives at the next virtual
instruction with the full accumulated value. -/
theorem transferPacked_trace (i : Option (Fin r)) (next : Q) (w : Word) (t n a s : ℕ)
    (ht : Control.trace M w t = some (cfg first entry P (.transfer i next) a s,n)) :
    Control.trace M w (t+s+1) = some (cfg first entry P (.instruction next) (a + multiplier i * s)
      0,n) := by
  have h := transferLoop_trace first entry P i next w t n a s ht
  simpa [actionNop, toNat_add_product] using packedTrace_silent first entry P h
    (act := actionNop (.instruction next))
    (by simp [packedAction, packedConfiguration_signs, show (1 : Fin 2) ≠ 0 by decide])

end

end Agafonov.Algthermo.StorageGibbs
