module
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Logic.Relation
@[expose] public section

/-!
# One-way multi-head finite automata recognizing languages

The model of Yao and Rivest, *k+1 heads are better than k*, J. ACM 25 (1978), Section 1,
also used by Ďuriš, Královič and Pardubská, *Tight hierarchy of data-independent multi-head
automata*, J. Comput. System Sci. 114 (2020), and by Holzer, TCS 286 (2002).

A machine has a finite control `Fin q`, `k` heads on the input word followed by an endmarker
cell, a halting table, and a transition table that depends on the current state and on the
view of the heads: the symbol under each head (`none` on the endmarker) and, for machines
that may sense coincidence of heads, which pairs of heads share a cell. Heads move only to the
right. Positions are zero-based; the endmarker cell has index `w.length`.

Nondeterministic machines have a finite set of actions in each view, deterministic ones at most
one. Language classes `R` (nondeterministic) and `RD` (deterministic) carry a Boolean flag
telling whether coincidence sensing is allowed: with the flag off the coincidence part of the
view is the constant `false`.

This is a contract module: definitions and the exact statements of the head hierarchy of
Yao and Rivest (`headHierarchyStatement` and companions) as `Prop`-valued definitions.
-/

namespace Agafonov.MultiheadLanguage

/-- What the control sees: the symbol under each head (`none` on the endmarker) and which pairs
of heads share a cell (all `false` if sensing is disabled). -/
structure View (α : Type) (k : ℕ) where
  letters : Fin k → Option α
  coincident : Fin k → Fin k → Bool

/-- A control action: the next state and which heads advance by one cell. -/
abbrev Action (q k : ℕ) := Fin q × (Fin k → Bool)

/-- A one-way `k`-head automaton with `q` states. `halt s = some true` accepts, `some false`
rejects, `none` continues. A nondeterministic machine may offer several actions in a view. -/
structure Machine (α : Type) (k q : ℕ) where
  start : Fin q
  halt : Fin q → Option Bool
  delta : Fin q → View α k → Finset (Action q k)

/-- A configuration: control state and the zero-based head positions. -/
structure Config (k q : ℕ) where
  state : Fin q
  pos : Fin k → ℕ

/-- The initial configuration: start state, all heads on the first cell. -/
def initial {α : Type} {k q : ℕ} (A : Machine α k q) : Config k q :=
  ⟨A.start, fun _ => 0⟩

/-- What the heads see on the input `w` in a configuration. The cell `w.length` is the
endmarker. Coincidence is only reported if `sense` is on. -/
def observe {α : Type} {k q : ℕ} (sense : Bool) (w : List α) (c : Config k q) : View α k :=
  ⟨fun i => w[c.pos i]?, fun i j => if sense then decide (c.pos i = c.pos j) else false⟩

/-- One computation step. The machine moves only from a non-halting state, picks an action
offered in its view, and advances the chosen heads; no head moves past the endmarker. -/
def Step {α : Type} {k q : ℕ} (sense : Bool) (A : Machine α k q) (w : List α)
    (c d : Config k q) : Prop :=
  A.halt c.state = none ∧
    ∃ a ∈ A.delta c.state (observe sense w c),
      d.state = a.1 ∧ (∀ i, d.pos i = c.pos i + (a.2 i).toNat) ∧ ∀ i, d.pos i ≤ w.length

/-- The input is accepted: some finite computation from the initial configuration reaches a
state with halting value `some true`. -/
def Accepts {α : Type} {k q : ℕ} (sense : Bool) (A : Machine α k q) (w : List α) : Prop :=
  ∃ c, Relation.ReflTransGen (Step sense A w) (initial A) c ∧ A.halt c.state = some true

/-- The language recognized by a machine. -/
def language {α : Type} {k q : ℕ} (sense : Bool) (A : Machine α k q) : Set (List α) :=
  {w | Accepts sense A w}

/-- At most one action in every view. -/
def Deterministic {α : Type} {k q : ℕ} (A : Machine α k q) : Prop :=
  ∀ (s : Fin q) (v : View α k) (a b : Action q k), a ∈ A.delta s v → b ∈ A.delta s v → a = b

/-- Languages recognized by one-way nondeterministic `k`-head automata (`R_k`). -/
def R (α : Type) (k : ℕ) (sense : Bool) : Set (Set (List α)) :=
  {L | ∃ (q : ℕ) (A : Machine α k q), language sense A = L}

/-- Languages recognized by one-way deterministic `k`-head automata (`R_k^D`). -/
def RD (α : Type) (k : ℕ) (sense : Bool) : Set (Set (List α)) :=
  {L | ∃ (q : ℕ) (A : Machine α k q), Deterministic A ∧ language sense A = L}

/-! ### The separation languages of Yao and Rivest -/

/-- The alphabet `{0, 1, *}` as `Fin 3`; the letter `2` is the separator `*`. -/
abbrev Sigma3 := Fin 3

/-- The separator letter `*`. -/
def sep : Sigma3 := 2

/-- `L_b`: a word `w_1 * ... * w_{2b}` of `2b` binary fields in which field `i` equals field
`2b + 1 - i`, i.e. the list of fields is a palindrome. Fields may be empty or of unequal
length. -/
def langPal (b : ℕ) : Set (List Sigma3) :=
  {w | (w.splitOn sep).length = 2 * b ∧ (w.splitOn sep).reverse = w.splitOn sep}

/-- Yao and Rivest, Theorem 1: for `k, b ≥ 1`, `L_b` is recognized by a one-way `k`-head
automaton iff `b ≤ C(k, 2)`. The sufficient direction holds for deterministic machines
without coincidence sensing, the necessary one even for nondeterministic machines that
sense coincidence. -/
def headCountStatement : Prop :=
  ∀ k b : ℕ, 1 ≤ k → 1 ≤ b →
    (b ≤ k.choose 2 → langPal b ∈ RD Sigma3 k false) ∧
    (langPal b ∈ R Sigma3 k true → b ≤ k.choose 2)

/-- Yao and Rivest, consequence of Theorem 1 (p. 339): for every `k ≥ 1` the language
`L_{C(k+1, 2)}` is accepted by a deterministic `(k+1)`-head automaton without sensing and by
no `k`-head automaton, even a nondeterministic one with coincidence sensing. -/
def headHierarchyStatement : Prop :=
  ∀ k : ℕ, 1 ≤ k →
    langPal ((k + 1).choose 2) ∈ RD Sigma3 (k + 1) false ∧
    langPal ((k + 1).choose 2) ∉ R Sigma3 k true

end Agafonov.MultiheadLanguage
