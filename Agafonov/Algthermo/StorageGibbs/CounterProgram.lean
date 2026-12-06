module
public import Agafonov.Algthermo.StorageGibbs.CounterMacros
public import Agafonov.Algthermo.StorageGibbs.ReadScores
public import Mathlib.Tactic.DeriveFintype
@[expose] public section

/-!
# Finite control for packed counter programs

The prime-product implementation of virtual register instructions
in Proposition 7.4 of the half-barrier paper. The physical register
update at each step uses only the two nonzero flags.
-/

namespace Agafonov.Algthermo.StorageGibbs

open Algthermo.Storage

noncomputable section

/-- Virtual programs change one register, or pause at a bit prediction
while consuming one input symbol irrespective of its value. -/
inductive RegisterInstruction (r : ℕ) (Q : Type)
  | increment (i : Fin r) (next : Q)
  | decrement (i : Fin r) (zero pos : Q)
  | jump (next : Q)
  | predict (bit : Bit) (next : Q)

/-- Finite control records the source instruction and the current
phase of a packed arithmetic sweep. -/
inductive PackedLabel (r B : ℕ) (Q : Type)
  | start
  | instruction (q : Q)
  | multiply (i : Fin r) (next : Q)
  | divide (i : Fin r) (rem : Fin (B+1)) (zero pos : Q)
  | transfer (i : Option (Fin r)) (next : Q)
  deriving Fintype

/-- One elementary counter transition and its bounded increments. -/
structure PackedAction (Q : Type) (B : ℕ) where
  next : Q
  a : ℤ
  s : ℤ
  a_bound : a.natAbs ≤ B
  s_bound : s.natAbs ≤ B

/-- The maximum prime bounds each elementary update, including setup. -/
def packedBound (r : ℕ) : ℕ := max 1 (Finset.univ.sup (twoCounterLayout r).p)

theorem packedBound_pos (r : ℕ) : 0 < packedBound r :=
  zero_lt_one.trans_le (le_max_left _ _)

/-- Every participating prime fits the common physical increment bound. -/
theorem packedBound_prime {r : ℕ} (i : Fin r) : (twoCounterLayout r).p i ≤ packedBound r :=
  (Finset.le_sup (f := (twoCounterLayout r).p) (Finset.mem_univ i)).trans (le_max_right _ _)

/-- A control transfer that leaves both counters unchanged. -/
def actionNop {Q : Type} {B : ℕ} (next : Q) : PackedAction Q B :=
  ⟨next, 0, 0, by simp, by simp⟩

/-- The restoring transfer is scaled by the prime, while an ordinary transfer is unscaled. -/
def multiplier {r : ℕ} : Option (Fin r) → ℕ
  | none => 1
  | some j => (twoCounterLayout r).p j

/-- The fixed increment bound also covers each restoring transfer. -/
theorem multiplier_bound {r : ℕ} (i : Option (Fin r)) : multiplier i ≤ packedBound r := by
  cases i with
  | none => exact le_max_left _ _
  | some i => exact packedBound_prime i

/-- The initialization can make the first bet immediately, then loads
the positive encoding of the all-zero virtual register vector on the first read. -/
def packedWager {r : ℕ} {Q : Type} (first : Bit) (P : Q → RegisterInstruction r Q) :
    PackedLabel r (packedBound r) Q → Wager
  | .start => certainWager first
  | .instruction q =>
      match P q with
      | .predict b _ => certainWager b
      | _ => storageFairWager
  | _ => storageFairWager

/-- The transition table tests only positivity of the two counters.
An increment macro transfers d units for each input unit. A decrement
macro divides and either keeps the quotient or restores the old value. -/
def packedAction {r : ℕ} {Q : Type} (entry : Q) (P : Q → RegisterInstruction r Q) :
    PackedLabel r (packedBound r) Q → (Fin 2 → Bool) → Option Bit →
      Option (PackedAction (PackedLabel r (packedBound r) Q) (packedBound r))
  | .start, _, ev =>
      ev.map fun _ => ⟨.instruction entry, 1, 0, le_max_left _ _, by simp⟩
  | .instruction q, _, ev =>
      match P q with
      | .increment i next =>
          if ev.isNone then some (actionNop (.multiply i next)) else none
      | .decrement i zero pos =>
          if ev.isNone then some (actionNop (.divide i ⟨0,Nat.succ_pos _⟩ zero pos)) else none
      | .jump next =>
          if ev.isNone then some (actionNop (.instruction next)) else none
      | .predict _ next =>
          ev.map (fun _ => actionNop (.instruction next))
  | .multiply i next, v, ev =>
      if ev.isSome then none else
      if v 0 then some ⟨.multiply i next, -1, (twoCounterLayout r).p i, le_max_left _ _,
        by simpa using packedBound_prime i⟩
      else some (actionNop (.transfer none next))
  | .divide i rem zero pos, v, ev =>
      if ev.isSome then none else
      if v 0 then
        if h : rem.val+1 < (twoCounterLayout r).p i then
          some ⟨.divide i ⟨rem.val+1,h.trans_le (Nat.le_succ_of_le (packedBound_prime i))⟩ zero pos,
            -1, 0, le_max_left _ _, by simp⟩
        else some ⟨.divide i ⟨0,Nat.succ_pos _⟩ zero pos, -1, 1, le_max_left _ _, le_max_left _ _⟩
      else if rem.val = 0 then some (actionNop (.transfer none pos))
      else some ⟨.transfer (some i) zero, rem.val, 0,
        by simpa using Nat.le_of_lt_succ rem.isLt, by simp⟩
  | .transfer i next, v, ev =>
      if ev.isSome then none else
      if v 1 then some ⟨.transfer i next, multiplier i, -1,
        by simpa using multiplier_bound i, le_max_left _ _⟩
      else some (actionNop (.instruction next))

theorem packedAction_exclusive {r : ℕ} {Q : Type} (entry : Q)
    (P : Q → RegisterInstruction r Q) (q : PackedLabel r (packedBound r) Q)
    (v : Fin 2 → Bool) (h : (packedAction entry P q v none).isSome = true) (b : Bit) :
    packedAction entry P q v (some b) = none := by
  cases q with
  | start => simp [packedAction] at h
  | instruction q =>
      cases hq : P q <;> simp_all [packedAction]
  | multiply i next => simp [packedAction]
  | divide i rem zero pos => simp [packedAction]
  | transfer i next => simp [packedAction]

/-- Numbering of the finite control labels. -/
def packedCode (r : ℕ) (Q : Type) [Fintype Q] :
    PackedLabel r (packedBound r) Q ≃ Fin (Fintype.card (PackedLabel r (packedBound r) Q)) :=
  Fintype.equivFin _

/-- The two physical increments as a vector. -/
def actionWeights {Q : Type} {B : ℕ} (a : PackedAction Q B) (i : Fin 2) : ℤ :=
  if i = 0 then a.a else a.s

/-- The arithmetic program is a literal two-counter gambler with the
same sign observations and saturation as the frozen specification. -/
def packedGambler {r : ℕ} {Q : Type} [Fintype Q]
    (first : Bit) (entry : Q) (P : Q → RegisterInstruction r Q) : CounterGambler 2 where
  states := Fintype.card (PackedLabel r (packedBound r) Q)
  start := packedCode r Q .start
  bound := packedBound r
  bound_pos := packedBound_pos r
  table := fun q v ev =>
    (packedAction entry P ((packedCode r Q).symm q) v ev).map
      (fun a => (packedCode r Q a.next, actionWeights a))
  exclusive := by
    intro q v h b
    simp only [Option.isSome_map] at h
    simp [packedAction_exclusive entry P _ v h b]
  increments := by
    intro q v ev p u h i
    cases hs : packedAction entry P ((packedCode r Q).symm q) v ev with
    | none => simp [hs] at h
    | some a =>
        simp only [hs, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
        rw [← h.2]
        unfold actionWeights
        split
        · exact a.a_bound
        · exact a.s_bound
  timing := .late
  start_late := by
    intro _
    change ((packedAction entry P ((packedCode r Q).symm (packedCode r Q .start))
      (signs fun _ => 0) none).map _).isSome = false
    simp [packedAction]
  bet := fun q _ => packedWager first P ((packedCode r Q).symm q)

end

end Agafonov.Algthermo.StorageGibbs
