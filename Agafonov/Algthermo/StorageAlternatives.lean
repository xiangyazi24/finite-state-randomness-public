module
public import Agafonov.Algthermo.PushdownEntropy
public import Mathlib.Computability.Partrec
@[expose] public section

/-! Counters, queues, two stacks, finite turns, and visibly determined stack operations
in the storage comparisons of the half-barrier theorem. -/

namespace Agafonov.Algthermo.Storage
open Filter
open scoped BigOperators Classical
noncomputable section

abbrev bestConstant (A : Set Mass) : ℝ :=
  sSup {a | 0 ≤ a ∧ ∀ x : Tape, a * fsDim false x ≤ dimension false A x}

/-- The counter controller sees only signs. Negative updates saturate at zero. -/
structure CounterMachine (m : ℕ) where
  states : ℕ
  start : Fin states
  bound : ℕ
  bound_pos : 0 < bound
  table : Fin states → (Fin m → Bool) → Option Bit → Option (Fin states × (Fin m → ℤ))
  exclusive : ∀ q v, (table q v none).isSome = true → ∀ b, table q v (some b) = none
  increments : ∀ q v e q' u, table q v e = some (q',u) → ∀ i, (u i).natAbs ≤ bound

def signs {m : ℕ} (v : Fin m → ℕ) : Fin m → Bool := fun i => decide (0 < v i)

def CounterMachine.control {m : ℕ} (M : CounterMachine m) :
    Control (Fin M.states × (Fin m → ℕ)) where
  initial := (M.start, fun _ => 0)
  silent c := (M.table c.1 (signs c.2) none).isSome
  advance c e := do
    let (q,u) ← M.table c.1 (signs c.2) e
    return (q, fun i => ((c.2 i : ℤ) + u i).toNat)

structure CounterGambler (m : ℕ) extends CounterMachine m where
  timing : Timing
  start_late : timing = .late → toCounterMachine.control.silent toCounterMachine.control.initial = false
  bet : Fin states → (Fin m → Bool) → Wager

def CounterGambler.wordMass {m : ℕ} (G : CounterGambler m) : Mass :=
  mass G.toCounterMachine.control G.timing (fun c => G.bet c.1 (signs c.2))

def counterMasses (m : ℕ) (bounded : Bool) : Set Mass :=
  {μ | ∃ G : CounterGambler m, μ = G.wordMass ∧
    (bounded = true → ∃ d, G.toCounterMachine.control.Bounded d)}

def counterDimensionStatement : Prop :=
  (∀ (m : ℕ) (G : CounterGambler m) (c : ℕ), G.toCounterMachine.control.Bounded c →
    ∀ (k N : ℕ) (w : Word), 1 ≤ k → 1 ≤ N → w.length = N*k → 0 < G.wordMass w →
      alignedEntropy w k N ≤ logBits (1/G.wordMass w) / N + logBits G.states +
        m * logBits (G.bound * (c+1) * (k+1) + 2)) ∧
  ∀ m : ℕ, (∀ (x : Tape) (strong : Bool),
    dimension strong (counterMasses m true) x = fsDim strong x) ∧ bestConstant (counterMasses m true) = 1

def twoCounterPredictionStatement : Prop :=
  (∀ x : Tape, Computable (fun n => (x n).val) → ∃ G : CounterGambler 2,
    (∀ w, G.toCounterMachine.control.Defined G.timing w) ∧
    (¬ ∃ d, G.toCounterMachine.control.Bounded d) ∧ ∀ n, G.wordMass (prefixList x n) = 1) ∧
  bestConstant (counterMasses 2 false) = 0

/-- A read either retains or removes the front cell and appends a word at the rear. -/
structure QueueGambler where
  states : ℕ
  symbols : ℕ
  start : StackConfig (Fin states) (Fin symbols)
  table : Fin states → Fin symbols → Bit → Fin states × Bool × List (Fin symbols)
  bet : Fin states → Fin symbols → Wager

def QueueGambler.control (G : QueueGambler) : Control (StackConfig (Fin G.states) (Fin G.symbols)) where
  initial := G.start
  silent _ := false
  advance c e := do
    let b ← e
    let (q,remove,appendix) := G.table c.state c.top b
    match (if remove then c.tail else c.top :: c.tail) ++ appendix with
    | [] => none
    | a :: l => some ⟨q,a,l⟩

def QueueGambler.wordMass (G : QueueGambler) : Mass :=
  mass G.control .early (fun c => G.bet c.state c.top)

/-- The implicit permanent bottom appears as the observation 'none'. Replacing the
top of an empty word puts the replacement immediately above this marker. -/
structure TwoStackGambler where
  states : ℕ
  symbols : ℕ
  start : Fin states
  table : Fin states → Option (Fin symbols) → Option (Fin symbols) → Bit →
    Fin states × List (Fin symbols) × List (Fin symbols)
  bet : Fin states → Option (Fin symbols) → Option (Fin symbols) → Wager

def TwoStackGambler.control (G : TwoStackGambler) :
    Control (Fin G.states × List (Fin G.symbols) × List (Fin G.symbols)) where
  initial := (G.start, [], [])
  silent _ := false
  advance c e := do
    let b ← e
    let (q,l,r) := G.table c.1 c.2.1.head? c.2.2.head? b
    return (q,l ++ c.2.1.tail,r ++ c.2.2.tail)

def TwoStackGambler.wordMass (G : TwoStackGambler) : Mass :=
  mass G.control .early (fun c => G.bet c.1 c.2.1.head? c.2.2.head?)

def queueTape : Tape := concatenate fun j =>
  let l := 2^j
  (List.replicate (l+1) (prefixList lexTape l)).flatten

def twoStackTape : Tape := concatenate fun j =>
  let l := 2^j
  let y := prefixList lexTape l
  y ++ (List.replicate l (y.reverse ++ y)).flatten

def sublinearCost (μ : Mass) (x : Tape) : Prop :=
  ∀ n : ℕ, 1 ≤ n → 0 < μ (prefixList x n) ∧ logBits (1/μ (prefixList x n)) ≤ 4 * Real.sqrt n + 4

def queueTwoStackStatement : Prop :=
  (∃ G : QueueGambler, sublinearCost G.wordMass queueTape) ∧
  (∃ G : TwoStackGambler, sublinearCost G.wordMass twoStackTape) ∧
  IsNormal queueTape ∧ IsNormal twoStackTape ∧
  (∀ strong : Bool, dimension strong (Set.range QueueGambler.wordMass) queueTape = 0 ∧
    dimension strong (Set.range TwoStackGambler.wordMass) twoStackTape = 0) ∧
  bestConstant (Set.range QueueGambler.wordMass) = 0 ∧ bestConstant (Set.range TwoStackGambler.wordMass) = 0

/-- At machine time t, at most t input letters could have been read. -/
def Pushdown.height (M : Pushdown) (x : Tape) (t : ℕ) : Option ℕ :=
  (M.control.trace (prefixList x t) t).map fun cr => cr.1.tail.length + 1

/-- A decrease whose preceding non-flat height change was an increase. Times refer
to individual machine steps and include silent moves. -/
def turnAt (M : Pushdown) (x : Tape) (t : ℕ) : Prop :=
  ∃ u h₀ h h' : ℕ, u < t ∧ M.height x u = some h₀ ∧ h₀ < h ∧
    (∀ j, u < j → j ≤ t → M.height x j = some h) ∧ M.height x (t+1) = some h' ∧ h' < h

def finiteTurns (M : Pushdown) (x : Tape) : Prop := ∃ T : ℕ, ∀ t ≥ T, ¬ turnAt M x t

def finiteTurnStatement : Prop :=
  (∀ (G : PushdownGambler) (x : Tape) (s : ℝ) (strong : Bool),
    finiteTurns G.toPushdown x → succeeds strong G.wordMass s x → fsDim strong x ≤ s) ∧
  ∀ A : Set Mass, fsMasses ⊆ A →
    (∀ μ ∈ A, ∃ G : PushdownGambler, μ = G.wordMass ∧ ∀ x, finiteTurns G.toPushdown x) →
    bestConstant A = 1

inductive StackAction | call | ret | internal

/-- Visibility constrains every defined read on a reachable stack, including the
exception that returning at the bottom leaves that cell in place. -/
def Visible (action : Bit → StackAction) (G : PushdownGambler) : Prop :=
  G.start.tail = [] ∧ (∀ q a, G.table q a none = none) ∧
  ∀ (w : Word) (t r : ℕ) (c : G.toPushdown.Config) (b : Bit) (q : Fin G.states)
    (v : List (Fin G.symbols)), G.toPushdown.control.trace w t = some (c,r) →
    G.table c.state c.top (some b) = some (q,v) →
    match action b with
    | .call => ∃ a, v = [a,c.top]
    | .ret => v = (if c.tail.isEmpty then [c.top] else [])
    | .internal => v = [c.top]

def visibleMasses (action : Bit → StackAction) : Set Mass :=
  {μ | ∃ G : PushdownGambler, Visible action G ∧ μ = G.wordMass}

def binaryAction (b : Bit) : StackAction := if b = 0 then .call else .ret

def visibleOptimalityStatement : Prop :=
  (∃ x : Tape, fsDim false x = 1/3 ∧ dimension false (visibleMasses binaryAction) x = 1/6) ∧
  bestConstant (visibleMasses binaryAction) = 1/2 ∧
  bestConstant (⋃ action, visibleMasses action) = 1/2

end
end Agafonov.Algthermo.Storage
