module
public import Agafonov.Closing.Holzer2.BussStageSequence
@[expose] public section

/-!
# A single tape instruction in a Buss stage sequence

Holzer (2002), Lemma 7. Stationary writes and single head moves
prepare the shared tape file for the next local routine.
-/

namespace Agafonov.Closing.Holzer2

open Agafonov.Holzer Agafonov.Holzer.Logspace

variable {g t : ℕ} {α : Type}

abbrev TapeAction (g t : ℕ) :=
  (Fin (t + 2) → Option (Bool ⊕ Fin g)) → (Fin (t + 2) → Option (Bool ⊕ Fin g) × Move)

/-- Execute one tape instruction, then stop while retaining the
stage sequence's finite data. -/
def bussSingleAction (act : TapeAction g t) : BussStage α g t where
  control := 2
  routine :=
    ⟨fun _ => 0, fun _ => false, fun _ => false,
      fun s seen _ => if s = 0 then some (1, act seen) else none⟩
  enter := fun _ _ => 0
  finish := fun data _ => data

/-- The one-step successor writes exactly the cells returned by the
instruction and applies its specified head motions. -/
def bussSingleActionExit (act : TapeAction g t) (initial : BussStagePlacement α g t) :
    HolzerLogtimeConfig (bussSingleAction (α := α) act).routine.toMachine :=
  let moves := act (fun i => initial.cells i (initial.heads i))
  ⟨(1 : Fin 2), fun i => (moves i).2.apply (initial.heads i),
    fun i => Function.update (initial.cells i) (initial.heads i) (moves i).1⟩

/-- The stated successor is reached after one physical action and
blocks at every subsequent time. -/
theorem bussSingleAction_run (act : TapeAction g t) (initial : BussStagePlacement α g t)
    (w : List Bool) (time : ℕ) (candidate : Option Bool) :
    let S := bussSingleAction (α := α) act
    let out := bussSingleActionExit act initial
    bussContinue S.routine.toMachine w time (some (bussStageEntry S candidate initial)) 1 = some out ∧
      holzerLogtimeAction S.routine.toMachine w (time + 1) out = none := by
  constructor <;> rfl


end Agafonov.Closing.Holzer2
