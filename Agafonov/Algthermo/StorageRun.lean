module
public import Agafonov.FiniteStateDimension
public import Agafonov.MultiheadGales
public import Agafonov.BlockEntropy
@[expose] public section

/-! Deterministic storage machines and betting snapshots in the half-barrier theorem.
A machine may enter an infinite sequence of silent steps. Every observation is obtained
from the single step function, including the distinction between an enabled move and a
move whose replacement would empty the stack. -/

namespace Agafonov.Algthermo.Storage
open Filter
open scoped BigOperators ENNReal Classical
noncomputable section

abbrev Bit := Fin 2
abbrev Word := List Bit
abbrev Tape := ℕ → Bit
abbrev Mass := Word → ℝ

inductive Timing | early | late deriving DecidableEq

/-- The input cursor moves precisely on a read transition. -/
structure Control (C : Type) where
  initial : C
  silent : C → Bool
  advance : C → Option Bit → Option C

namespace Control
variable {C : Type}

/-- Execution after exactly the indicated number of steps, including silent steps
after the last available symbol. -/
def trace (M : Control C) (w : Word) : ℕ → Option (C × ℕ)
  | 0 => some (M.initial, 0)
  | t + 1 => do
    let (c,r) ← M.trace w t
    if M.silent c then
      let c' ← M.advance c none
      return (c', r)
    else
      let b ← w[r]?
      let c' ← M.advance c (some b)
      return (c', r + 1)

/-- Earliest time after the requested read, or earliest stable time after that read. -/
def atSnapshot (M : Control C) (τ : Timing) (w : Word) (r t : ℕ) : Prop :=
  ∃ c, M.trace w t = some (c, r) ∧ (τ = .late → M.silent c = false)

def time (M : Control C) (τ : Timing) (w : Word) (r : ℕ) : Option ℕ :=
  if h : ∃ t, M.atSnapshot τ w r t then some (Nat.find h) else none

def snapshot (M : Control C) (τ : Timing) (w : Word) (r : ℕ) : Option C := do
  let t ← M.time τ w r
  let (c,_) ← M.trace w t
  return c

def Defined (M : Control C) (τ : Timing) (w : Word) : Prop :=
  ∀ r ≤ w.length, (M.snapshot τ w r).isSome = true

/-- Uniform bound on consecutive silent steps in actual runs from the initial state. -/
def Bounded (M : Control C) (d : ℕ) : Prop :=
  ∀ (w : Word) (t n : ℕ) (c c' : C) (r : ℕ),
    M.trace w t = some (c,r) → M.trace w (t+n) = some (c',r) → n ≤ d

end Control

structure Wager where
  weight : Bit → ℚ
  nonneg : ∀ b, 0 ≤ weight b
  total : ∑ b, weight b = 1

/-- An undefined word has zero mass even when its last letter received a positive wager. -/
def mass {C : Type} (M : Control C) (τ : Timing) (bet : C → Wager) (w : Word) : ℝ :=
  if M.Defined τ w then
    ∏ r : Fin w.length, ((M.snapshot τ w r).map
      (fun c => ((bet c).weight (w.get r) : ℝ))).getD 0
  else 0

def gale (μ : Mass) (s : ℝ) (w : Word) : ℝ := (2 : ℝ) ^ (s * w.length) * μ w

def succeeds (strong : Bool) (μ : Mass) (s : ℝ) (x : Tape) : Prop :=
  if strong then Multihead.StrongSuccess (gale μ s) x else Multihead.Success (gale μ s) x

/-- For an arbitrary class the infimum of an empty set of success exponents is infinity. -/
def extendedDim (strong : Bool) (A : Set Mass) (x : Tape) : ℝ≥0∞ :=
  sInf {v | ∃ (s : ℝ) (μ : Mass), μ ∈ A ∧ 0 ≤ s ∧ succeeds strong μ s x ∧ v = ENNReal.ofReal s}

/-- Real dimension for classes containing the uniform finite-state gambler. -/
def dimension (strong : Bool) (A : Set Mass) (x : Tape) : ℝ :=
  (extendedDim strong A x).toReal

abbrev fairLaw := LetterDistribution.uniform 2 (by decide)
def fsDim (strong : Bool) (x : Tape) : ℝ :=
  if strong then finiteStateStrongDimension fairLaw x else finiteStateDimension fairLaw x

/-- Probability mass assigned by a finite-state gambler, undoing the uniform capital
normalization of its fair multipliers. -/
def finiteMass {Q : Type} (F : WeightedGambler fairLaw Q) (w : Word) : ℝ :=
  fairLaw.wordMass w * F.capital F.start w

abbrev fsMasses : Set Mass :=
  {μ | ∃ (Q : Type) (_ : Fintype Q) (G : WeightedGambler fairLaw Q),
    G.RationalWagers ∧ μ = finiteMass G}

/-- Stack words are stored top first. The current top is separated from the
remaining word so every configuration has positive height. -/
structure StackConfig (Q Γ : Type) where
  state : Q
  top : Γ
  tail : List Γ

structure Pushdown where
  states : ℕ
  symbols : ℕ
  start : StackConfig (Fin states) (Fin symbols)
  table : Fin states → Fin symbols → Option Bit → Option (Fin states × List (Fin symbols))
  exclusive : ∀ q a, (table q a none).isSome = true → ∀ b, table q a (some b) = none

namespace Pushdown

abbrev Config (M : Pushdown) := StackConfig (Fin M.states) (Fin M.symbols)

def control (M : Pushdown) : Control M.Config where
  initial := M.start
  silent c := (M.table c.state c.top none).isSome
  advance c e := do
    let (q, replacement) ← M.table c.state c.top e
    match replacement ++ c.tail with
    | [] => none
    | a :: l => some ⟨q,a,l⟩

/-- Initialization by silent steps from a one-cell stack to the stable starting
configuration of an unbounded gambler. -/
def Initialized (M : Pushdown) : Prop :=
  M.control.silent M.start = false ∧
  ∃ (q : Fin M.states) (a : Fin M.symbols) (n : ℕ),
    ({M.control with initial := ⟨q,a,[]⟩} : Control M.Config).trace [] n = some (M.start,0)

end Pushdown

structure PushdownGambler extends Pushdown where
  timing : Timing
  start_late : timing = .late → toPushdown.control.silent start = false
  bet : Fin states → Fin symbols → Wager

def PushdownGambler.wordMass (G : PushdownGambler) : Mass :=
  mass G.toPushdown.control G.timing (fun c => G.bet c.state c.top)

def PushdownGambler.InClass (G : PushdownGambler) (τ : Timing) (bounded : Bool) : Prop :=
  G.timing = τ ∧
  (if bounded && decide (τ = .early) then G.start.tail = [] else G.toPushdown.Initialized) ∧
  (bounded = true → ∃ d, G.toPushdown.control.Bounded d)

def pdMasses (τ : Timing) (bounded : Bool) : Set Mass :=
  {μ | ∃ G : PushdownGambler, G.InClass τ bounded ∧ μ = G.wordMass}

def pdDim (τ : Timing) (bounded strong : Bool) := dimension strong (pdMasses τ bounded)

def logBits (v : ℝ) : ℝ := Real.log v / Real.log 2

/-- The existing empirical block law uses the index one less than the block count.
All finite-word statements quantify over positive block counts and exact-length words. -/
def alignedEntropy (w : Word) (k n : ℕ) : ℝ :=
  (empiricalBlockLaw (fun i => (w[i]?).getD 0) k (n-1)).entropyBits

end
end Agafonov.Algthermo.Storage
