module
public import Agafonov.Algthermo.StorageGibbs.PackedSimulation
@[expose] public section

/-!
# Read transitions of a two-counter predictor

The machine in Proposition 7.4 of the half-barrier paper places a
wager at stable states and then ignores the actual read bit.
-/

namespace Agafonov.Algthermo.StorageGibbs

open Algthermo.Storage
open Relation

noncomputable section

variable {r : ℕ} {Q : Type} [Fintype Q]
variable (first : Bit) (entry : Q) (P : Q → RegisterInstruction r Q)

local notation "G" => packedGambler first entry P
local notation "M" => CounterMachine.control (CounterGambler.toCounterMachine (packedGambler first entry P))
local notation "cfg" => packedConfiguration first entry P
local notation "boundary" => packedBoundary first entry P

private theorem counterPair_zero : counterPair 0 0 = fun _ => 0 := by
  funext i
  simp [counterPair]

/-- The all-zero virtual register vector has prime encoding one. -/
theorem packedEncoding_zero : (twoCounterLayout r).enc (fun _ => 0) = 1 := by
  simp [Holzer.RegLayout.enc]

/-- The initial stable read both predicts the first digit and loads the
encoding of the zero register file in its first transition. -/
theorem packedGambler_initial_read (w : Word) {a : Bit} (ha : w[0]? = some a) :
    Control.trace M w 1 = some (boundary entry (fun _ => 0),1) := by
  rw [Control.trace, Control.trace]
  have hs : Control.silent M (Control.initial M) = false := CounterGambler.start_late G rfl
  have hstep : Control.advance M (Control.initial M) (some a) = some (boundary entry (fun _ => 0)) := by
    rw [show (Control.initial M) = cfg .start 0 0 by
      simp [CounterMachine.control, packedGambler, packedConfiguration, counterPair_zero]]
    unfold CounterMachine.control
    simp [packedGambler,packedConfiguration,packedBoundary,packedAction,packedEncoding_zero,
      actionWeights,counterPair]
    funext i
    by_cases hi : i = 0 <;> simp [counterPair, hi]
  simp [hs,ha,hstep]

/-- Prediction labels are nonsilent. -/
theorem packedGambler_predict_stable {q next : Q} {b : Bit} (h : P q = .predict b next)
    (v : Fin r → ℕ) :
    Control.silent M (boundary q v) = false := by
  simp [CounterMachine.control,packedGambler,packedConfiguration,packedBoundary,packedAction,h]

/-- The wager at a prediction label is the specified certain wager. -/
theorem packedGambler_predict_wager {q next : Q} {b : Bit} (h : P q = .predict b next)
    (v : Fin r → ℕ) :
    CounterGambler.bet G (boundary q v).1 (signs (boundary q v).2) = certainWager b := by
  simp [packedGambler,packedWager,packedBoundary,packedConfiguration,h]

/-- A prediction read advances to the prescribed next instruction with
the same virtual registers, regardless of the input symbol. -/
theorem packedGambler_predict_read {q next : Q} {b : Bit} (hP : P q = .predict b next)
    (v : Fin r → ℕ) (w : Word) {t n : ℕ} {a : Bit} (ha : w[n]? = some a)
    (ht : Control.trace M w t = some (boundary q v,n)) :
    Control.trace M w (t+1) = some (boundary next v,n+1) := by
  have hstep : Control.advance M (boundary q v) (some a) = some (boundary next v) := by
    simp [CounterMachine.control,packedGambler,packedBoundary,packedConfiguration,
      packedAction,actionWeights,actionNop,hP]
  rw [Control.trace, ht]
  simp [packedGambler_predict_stable first entry P hP v,ha,hstep]

/-- A virtual silent path consists entirely of nonprediction instructions. -/
def virtualSilentStep (P : Q → RegisterInstruction r Q)
    (a b : Q × (Fin r → ℕ)) : Prop :=
  (∀ bit q, P a.1 ≠ .predict bit q) ∧ (P a.1).execute a.2 = b

/-- A finite virtual silent path lifts to a finite physical path without
changing the input rank. -/
theorem packedGambler_silentPath_trace {a b : Q × (Fin r → ℕ)}
    (h : ReflTransGen (virtualSilentStep P) a b) (w : Word) (t n : ℕ)
    (ht : Control.trace M w t = some (boundary a.1 a.2,n)) :
    ∃ k, Control.trace M w (t+k) = some (boundary b.1 b.2,n) := by
  induction h with
  | refl => exact ⟨0,by simpa using ht⟩
  | @tail b c h₁ hstep ih =>
      obtain ⟨k,hk⟩ := ih
      obtain ⟨l,hl⟩ := packedSilentInstruction_trace first entry P b.1 b.2 hstep.1 w (t+k) n hk
      rw [hstep.2] at hl
      exact ⟨k+l,by simpa only [Nat.add_assoc] using hl⟩

end

end Agafonov.Algthermo.StorageGibbs
