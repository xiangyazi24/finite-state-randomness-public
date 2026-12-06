module
public import Agafonov.Closing.Holzer2.BussComposition
@[expose] public section

/-!
# Preserve a finite observation across a Buss routine

Holzer (2002), Lemma 7. Preserve the exact quotient remainder and
the outcomes of earlier field scans while a local program runs.
-/

namespace Agafonov.Closing.Holzer2

open Agafonov.Holzer

noncomputable section

variable {g t c : ℕ} {α : Type} [Fintype α]

def carryCode (α : Type) [Fintype α] (c : ℕ) :
    α × Fin c ≃ Fin (Fintype.card (α × Fin c)) := Fintype.equivFin _

/-- Carry a fixed finite value without modifying the local action table. -/
def BussRoutine.carry (F : BussRoutine g t c) (initial : Option Bool → α) :
    BussRoutine g t (Fintype.card (α × Fin c)) where
  start := fun bit => carryCode α c (initial bit, F.start bit)
  accept := fun q => F.accept ((carryCode α c).symm q).2
  query := fun q => F.query ((carryCode α c).symm q).2
  next := fun q seen response =>
    let p := (carryCode α c).symm q
    (F.next p.2 seen response).map (fun (s, a) => (carryCode α c (p.1, s), a))

/-- Encode the retained value and local control as one finite state. -/
def bussCarryState (α : Type) [Fintype α] (c : ℕ) (label : α) (q : Fin c) :
    Fin (Fintype.card (α × Fin c)) := carryCode α c (label, q)

/-- Recover the retained value and local state. -/
def bussCarryRead (α : Type) [Fintype α] (c : ℕ) : Fin (Fintype.card (α × Fin c)) → α × Fin c :=
  (carryCode α c).symm

/-- Reading the carried state gives its two components. -/
theorem bussCarryRead_state (label : α) (q : Fin c) :
    bussCarryRead α c (bussCarryState α c label q) = (label, q) :=
  (carryCode α c).symm_apply_apply (label, q)

/-- Attach one retained value to the configuration's control. -/
def bussCarryConfig (F : BussRoutine g t c) (initial : Option Bool → α) (label : α)
    (z : HolzerLogtimeConfig F.toMachine) : HolzerLogtimeConfig (F.carry initial).toMachine :=
  ⟨bussCarryState α c label z.state, z.head, z.cells⟩

private theorem carry_action (F : BussRoutine g t c) (initial : Option Bool → α) (label : α)
    (w : List Bool) (time : ℕ) (z : HolzerLogtimeConfig F.toMachine) :
    holzerLogtimeAction (F.carry initial).toMachine w time (bussCarryConfig F initial label z) =
      (holzerLogtimeAction F.toMachine w time z).map (fun (s, a) => (bussCarryState α c label s, a)) := by
  simp only [holzerLogtimeAction, BussRoutine.carry, bussCarryConfig, BussRoutine.toMachine, bussCarryState,
    Equiv.symm_apply_apply]

/-- Carrying a finite label preserves blocking at the same time. -/
theorem bussCarry_blocked (F : BussRoutine g t c) (initial : Option Bool → α) (label : α)
    (w : List Bool) (time : ℕ) (z : HolzerLogtimeConfig F.toMachine) :
    holzerLogtimeAction (F.carry initial).toMachine w time (bussCarryConfig F initial label z) = none ↔
      holzerLogtimeAction F.toMachine w time z = none := by
  rw [carry_action]
  cases holzerLogtimeAction F.toMachine w time z <;> simp

private theorem carry_step (F : BussRoutine g t c) (initial : Option Bool → α) (label : α)
    (w : List Bool) (time : ℕ) (z : HolzerLogtimeConfig F.toMachine) :
    bussStep (F.carry initial).toMachine w time (bussCarryConfig F initial label z) =
      (bussStep F.toMachine w time z).map (bussCarryConfig F initial label) := by
  simp only [bussStep, carry_action]
  cases holzerLogtimeAction F.toMachine w time z with
  | none => rfl
  | some a =>
      obtain ⟨s, m⟩ := a
      rfl

/-- The carried value is unchanged at each step of the same timed run. -/
theorem bussCarry_continue (F : BussRoutine g t c) (initial : Option Bool → α) (label : α)
    (w : List Bool) (time steps : ℕ) (z : Option (HolzerLogtimeConfig F.toMachine)) :
    bussContinue (F.carry initial).toMachine w time (z.map (bussCarryConfig F initial label)) steps =
      (bussContinue F.toMachine w time z steps).map (bussCarryConfig F initial label) := by
  induction steps with
  | zero => rfl
  | succ steps ih =>
      change (bussContinue (F.carry initial).toMachine w time (z.map (bussCarryConfig F initial label)) steps).bind
          (bussStep (F.carry initial).toMachine w (time + steps)) =
        ((bussContinue F.toMachine w time z steps).bind (bussStep F.toMachine w (time + steps))).map
          (bussCarryConfig F initial label)
      rw [ih]
      cases bussContinue F.toMachine w time z steps with
      | none => rfl
      | some u => exact carry_step F initial label w (time + steps) u


end

end Agafonov.Closing.Holzer2
