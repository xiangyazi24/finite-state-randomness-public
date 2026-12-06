module
public import Agafonov.Algthermo.StorageAlternatives
@[expose] public section

/-! Positive-density selection by pushdown and counter machines and the deterministic
context-free counterexample in the half-barrier theorem. A decision is taken at the
snapshot before the letter under consideration. -/

namespace Agafonov.Algthermo.Storage
open Filter
open scoped Classical
noncomputable section

/-- A finite input determines a decision on the next symbol. -/
def selectedWord (keep : Word → Bool) (w : Word) : Word :=
  (List.ofFn fun i : Fin w.length =>
    if keep (w.take i.val) then some (w.get i) else none).filterMap id

def selectionDensity (keep : Word → Bool) (x : Tape) : ℝ :=
  liminf (fun n : ℕ => ((selectedWord keep (prefixList x n)).length : ℝ) / n) atTop

def selects (keep : Word → Bool) (x z : Tape) : Prop :=
  ∀ n : ℕ, let w := selectedWord keep (prefixList x n)
           w = prefixList z w.length

structure PushdownSelector extends Pushdown where
  timing : Timing
  start_late : timing = .late → toPushdown.control.silent start = false
  initialized : ∃ (q : Fin states) (a : Fin symbols) (n : ℕ),
    ({toPushdown.control with initial := ⟨q,a,[]⟩} : Control toPushdown.Config).trace [] n = some (start,0)
  keep : Fin states → Fin symbols → Bool

def PushdownSelector.decision (P : PushdownSelector) (w : Word) : Bool :=
  ((P.toPushdown.control.snapshot P.timing w w.length).map (fun c => P.keep c.state c.top)).getD false

structure CounterSelector (m : ℕ) extends CounterMachine m where
  timing : Timing
  start_late : timing = .late → toCounterMachine.control.silent toCounterMachine.control.initial = false
  keep : Fin states → (Fin m → Bool) → Bool

def CounterSelector.decision {m : ℕ} (P : CounterSelector m) (w : Word) : Bool :=
  ((P.toCounterMachine.control.snapshot P.timing w w.length).map (fun c => P.keep c.1 (signs c.2))).getD false

def pushdownSelectionStatement : Prop :=
  ∀ (P : PushdownSelector) (x z : Tape), (∀ n, P.toPushdown.control.Defined P.timing (prefixList x n)) →
    selects P.decision x z → let d := selectionDensity P.decision x
    0 < d → ((pdDim P.timing false false x - (1-d))/d ≤ fsDim false z) ∧
      ((fsDim false x / 2 - (1-d))/d ≤ (pdDim P.timing false false x - (1-d))/d) ∧
      (IsNormal x → 1 - 1/(2*d) ≤ fsDim false z)

def counterSelectionStatement : Prop :=
  ∀ (m : ℕ) (P : CounterSelector m) (x z : Tape),
    (∃ c, P.toCounterMachine.control.Bounded c) →
    (∀ n, P.toCounterMachine.control.Defined P.timing (prefixList x n)) →
    selects P.decision x z → let d := selectionDensity P.decision x
    0 < d → (fsDim false x - (1-d))/d ≤ fsDim false z ∧ (IsNormal x → IsNormal z)

/-- Acceptance by final control state after reading the entire input, from a
one-cell initial stack and with no silent transitions. -/
def acceptedLanguage (M : Pushdown) (accept : Fin M.states → Bool) : Set Word :=
  {w | ∃ c : M.Config, M.control.snapshot .early w w.length = some c ∧ accept c.state = true}

def contextFreeSelectionStatement : Prop :=
  ∃ (P : PushdownSelector) (x z : Tape), (∀ q a, P.table q a none = none) ∧
    (∀ n, P.toPushdown.control.Defined P.timing (prefixList x n)) ∧
    IsNormal x ∧ selects P.decision x z ∧ 1/16 ≤ selectionDensity P.decision x ∧
    9/16 ≤ liminf (fun n : ℕ => (((prefixList z n).count 0 : ℕ) : ℝ) / n) atTop ∧
    ∃ (M : Pushdown) (accept : Fin M.states → Bool), M.start.tail = [] ∧
      (∀ q a, M.table q a none = none) ∧ ∀ w : Word,
        P.decision w = true ↔ w ∈ acceptedLanguage M accept

end
end Agafonov.Algthermo.Storage
