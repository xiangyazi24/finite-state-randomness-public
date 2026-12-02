import Agafonov.Algthermo.StorageAlternatives
import Agafonov.Algthermo.CounterSaturation
import Agafonov.Algthermo.CounterFiniteState

/-!
# Bounded counter clipping

The finite saturation of counters preserves positivity bits and the
corresponding transition and wager tables within the decrement budget.
-/

namespace Agafonov.Algthermo.Storage

/-- Encode the counters clipped at a given threshold as a finite vector.
The extra coordinate value accommodates the strict excess case. -/
def finiteCounterClip {m : ℕ} (D : ℕ) (v : Fin m → ℕ) :
    Fin m → Fin (D + 2) :=
  fun i => ⟨(counterClip D v) i, by
    change min (v i) (D + 1) < D + 2
    have hmin : min (v i) (D + 1) ≤ D + 1 := min_le_right _ _
    omega⟩

@[simp] theorem finiteCounterClip_value {m : ℕ}
    (D : ℕ) (v : Fin m → ℕ) (i : Fin m) :
    (finiteCounterClip D v i).val = (counterClip D v) i := rfl

/-- The finite controller-state and clipped-counter space has the
cardinality used in the block entropy overhead, including zero counters. -/
theorem finiteCounterConfigurations_card (q m D : ℕ) :
    Fintype.card (Fin q × (Fin m → Fin (D + 2))) =
      q * (D + 2) ^ m := by
  simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]

/-- Two configurations at the same state and with agreeing counters
take the same silent-versus-read decision. -/
theorem counterMachine_silent_agree {m : ℕ}
    (M : CounterMachine m) (D : ℕ) (q : Fin M.states)
    (v w : Fin m → ℕ) (h : counterAgreement D v w) :
    M.control.silent (q, v) = M.control.silent (q, w) := by
  change (M.table q (signs v) none).isSome =
    (M.table q (signs w) none).isSome
  exact congrArg Option.isSome
    (counterMachine_table_agree M D v w h q none)

/-- A bounded table update from two agreeing configurations either fails
in both runs or preserves the controller state and decreases the
agreement threshold by at most one increment bound. -/
theorem counterMachine_advance_agree {m : ℕ}
    (M : CounterMachine m) (D : ℕ) (hD : M.bound ≤ D)
    (q : Fin M.states) (v w : Fin m → ℕ)
    (h : counterAgreement D v w) (e : Option Bit) :
    (M.control.advance (q, v) e = none ∧
      M.control.advance (q, w) e = none) ∨
    ∃ (q' : Fin M.states) (v' w' : Fin m → ℕ),
      M.control.advance (q, v) e = some (q', v') ∧
      M.control.advance (q, w) e = some (q', w') ∧
      counterAgreement (D - M.bound) v' w' := by
  have htable : M.table q (signs v) e =
      M.table q (signs w) e :=
    counterMachine_table_agree M D v w h q e
  cases hchoice : M.table q (signs v) e with
  | none =>
      have hother : M.table q (signs w) e = none :=
        htable.symm.trans hchoice
      left
      constructor
      · simp [CounterMachine.control, hchoice]
      · simp [CounterMachine.control, hother]
  | some outcome =>
      rcases outcome with ⟨q', u⟩
      have hother : M.table q (signs w) e = some (q', u) :=
        htable.symm.trans hchoice
      right
      refine ⟨q', counterUpdated v u, counterUpdated w u, ?_, ?_, ?_⟩
      · change M.control.advance (q, v) e =
          some (q', fun i => ((v i : ℤ) + u i).toNat)
        simp [CounterMachine.control, hchoice]
      · change M.control.advance (q, w) e =
          some (q', fun i => ((w i : ℤ) + u i).toNat)
        simp [CounterMachine.control, hother]
      · exact counterAgreement_step D M.bound hD u
          (M.increments q (signs v) e q' u hchoice) v w h

/-- One transition from a clipped counter configuration has the same
outcome and controller state as the original transition, provided that
the horizon reserves at least one update bound. -/
theorem counterMachine_clip_advance {m : ℕ}
    (M : CounterMachine m) (T : ℕ) (hT : 0 < T)
    (q : Fin M.states) (v : Fin m → ℕ) (e : Option Bit) :
    (M.control.advance (q, v) e = none ∧
      M.control.advance (q, counterClip (M.bound * T) v) e = none) ∨
    ∃ (q' : Fin M.states) (v' w' : Fin m → ℕ),
      M.control.advance (q, v) e = some (q', v') ∧
      M.control.advance (q, counterClip (M.bound * T) v) e =
        some (q', w') ∧
      counterAgreement (M.bound * T - M.bound) v' w' := by
  have hbudget : M.bound ≤ M.bound * T := by
    calc
      M.bound = M.bound * 1 := by simp
      _ ≤ M.bound * T := Nat.mul_le_mul_left M.bound hT
  exact counterMachine_advance_agree M (M.bound * T) hbudget q v
    (counterClip (M.bound * T) v)
    (counterAgreement_clip (M.bound * T) v) e

/-- Clipping a counter vector leaves the betting table unchanged. -/
theorem counterGambler_clip_bet {m : ℕ}
    (G : CounterGambler m) (D : ℕ)
    (q : Fin G.states) (v : Fin m → ℕ) :
    G.bet q (signs v) = G.bet q (signs (counterClip D v)) :=
  counterGambler_bet_agree G D v (counterClip D v)
    (counterAgreement_clip D v) q

end Agafonov.Algthermo.Storage

#print axioms Agafonov.Algthermo.Storage.finiteCounterClip_value
#print axioms Agafonov.Algthermo.Storage.finiteCounterConfigurations_card
#print axioms Agafonov.Algthermo.Storage.counterMachine_silent_agree
#print axioms Agafonov.Algthermo.Storage.counterMachine_advance_agree
#print axioms Agafonov.Algthermo.Storage.counterMachine_clip_advance
#print axioms Agafonov.Algthermo.Storage.counterGambler_clip_bet
