module
public import Agafonov.Holzer.BranchingProgram
public import Agafonov.Holzer.PackingStatement
public import Agafonov.Holzer.Trajectory
@[expose] public section

/-!
# Layered branching programs over arbitrary finite alphabets

Holzer, *Multi-head finite automata: data-independent versus
data-dependent computations*, TCS 286 (2002), 97–116,
Lemma 12 and Lemmas 20–21.

The node and layer discipline is that of BranchingProgram. A query
now has one successor for each ordinary input symbol. There are no
queries at either external tape marker: their outcomes can be
represented by relays. In particular a zero-length input has no
query variables. Acceptance is at depth exhaustion, not on first
visiting a designated slot. Determinism excludes split nodes even
in unreachable slots.

The three proposition-valued contracts below are intended suppliers
for the existing packing statements. To obtain
HolzerLemmaTwentyStatement, instantiate HolzerGenLemmaTwelveStatement
at the original alphabet and head count k*l, and at the tuple
alphabet and head count l, with the same determinism flag. Both
head counts are positive. The tuple alphabet is finite because
the marked alphabet is finite and the component index type is
Fin k; it is nonempty because the constant Left tuple exists.
Rewriting both class occurrences by these equalities gives exactly
HolzerGenPackingStatement. The same argument at k*l+1 and l+1,
using HolzerGenPackingPlusStatement, gives
HolzerLemmaTwentyOneStatement. Finite and Nonempty witnesses can
be supplied locally in these applications, using the given
Fintype and Nonempty witnesses on the original alphabet.

The packed language is the exact image in the entire tuple-word
space as in PackingStatement. In particular its recognizer must
reject malformed tuple words, not merely compute on the image.
No conversion to binary words or change to the original binary
branching-program model is imposed here.
-/

namespace Agafonov.Holzer

/-- Lemma 12: a query at an actual input index has one successor
for each letter of the alphabet. Splits and relays have exactly
the same meaning as in the binary branching-program model. -/
inductive HolzerGenNode (α : Type) (n b : ℕ) where
  | query (index : Fin n) (next : α → Fin b)
  | split (left right : Fin b)
  | relay (target : Fin b)

/-- Lemma 12: a layered program with depth many nonterminal layers,
each with width many slots. The start slot enforces positive width;
every edge goes to the immediately following layer. At depth
exhaustion precisely the designated terminal slots accept. -/
structure HolzerGenProgram (α : Type) (n : ℕ) where
  width : ℕ
  depth : ℕ
  start : Fin width
  final : Finset (Fin width)
  nodes : Fin depth → Fin width → HolzerGenNode α n width

/-- Lemma 12: follow the successor selected by the input letter at
a query, either successor at a split, or the unique relay edge. -/
def HolzerGenBranchStep {α : Type} {n b : ℕ} (x : Fin n → α)
    (v : HolzerGenNode α n b) (s : Fin b) : Prop :=
  match v with
  | .query i f => s = f (x i)
  | .split l r => s = l ∨ s = r
  | .relay a => s = a

/-- Lemma 12: deterministic programs contain no split nodes.
This applies also to unreachable slots in padded layers. -/
def HolzerGenBPDeterministic {α : Type} {n : ℕ}
    (B : HolzerGenProgram α n) : Prop :=
  ∀ t s, match B.nodes t s with
    | .split _ _ => False
    | _ => True

/-- Lemma 12: reachability after exactly t adjacent-layer edges.
A successor layer may be reached only from a nonterminal layer. -/
def HolzerGenBPReach {α : Type} {n : ℕ} (B : HolzerGenProgram α n)
    (x : Fin n → α) : ℕ → Fin B.width → Prop
  | 0, s => s = B.start
  | t + 1, s =>
    ∃ (h : t < B.depth) (r : Fin B.width),
      HolzerGenBPReach B x t r ∧ HolzerGenBranchStep x (B.nodes ⟨t, h⟩ r) s

/-- Lemma 12: acceptance is existential reachability of an
accepting slot after all layers have been executed. -/
def HolzerGenBPAccepts {α : Type} {n : ℕ} (B : HolzerGenProgram α n)
    (x : Fin n → α) : Prop :=
  ∃ s, HolzerGenBPReach B x B.depth s ∧ s ∈ B.final

/-- Lemma 12: the input variables are the actual letters of the
word at zero-based indices, without dummy or marker variables. -/
def HolzerGenBPInput {α : Type} (w : List α) : Fin w.length → α :=
  fun i => w.get i

/-- Lemma 12: nonuniform layered program families over a finite
nonempty alphabet, with width O((n+2)^k) and polynomial depth.
The positive constants C and D and the depth exponent e are
common to the whole length-indexed family. The determinism flag
has the same interpretation as in HolzerNuClass. -/
def HolzerGenBPClass (α : Type) (k : ℕ) (det : Bool) :
    Set (Set (List α)) :=
  {L | Finite α ∧ Nonempty α ∧ 0 < k ∧
    ∃ (B : (n : ℕ) → HolzerGenProgram α n) (C D e : ℕ),
      0 < C ∧ 0 < D ∧
      (∀ n, (B n).width ≤ C * (n + 2) ^ k ∧
        (B n).depth ≤ D * (n + 1) ^ e ∧
        (det = true → HolzerGenBPDeterministic (B n))) ∧
      ∀ w, w ∈ L ↔ HolzerGenBPAccepts (B w.length) (HolzerGenBPInput w)}

/-- Lemma 12 over arbitrary finite nonempty alphabets: ordinary
two-way Nu and adjacent-layer branching-program classes agree at
the same positive head-count/width exponent, independently for
each determinism flag. -/
def HolzerGenLemmaTwelveStatement : Prop :=
  ∀ (α : Type) [Finite α] [Nonempty α] (k : ℕ), 0 < k → ∀ det : Bool,
    HolzerNuClass α k det false = HolzerGenBPClass α k det

/-- Lemma 20 at the branching-program level. Packing by k trades
the width exponent k*l on the original word for exponent l on
the tuple word. The exact image language, including rejection
of malformed inputs, is required. -/
def HolzerGenPackingStatement : Prop :=
  ∀ (α : Type) [Fintype α] [Nonempty α] (k l : ℕ),
    0 < k → 0 < l → ∀ (det : Bool) (L : Set (List α)),
      L ∈ HolzerGenBPClass α (k * l) det ↔
      HolzerPackLanguage k L ∈ HolzerGenBPClass (HolzerTupleAlphabet α k) l det

/-- Lemma 21 at the branching-program level: packing with one
additional unit of the original width exponent gives at most
one additional unit of the packed exponent. For positive k the
inequality k*l+1 ≤ k*(l+1) suffices for the forward direction.
No converse is asserted. -/
def HolzerGenPackingPlusStatement : Prop :=
  ∀ (α : Type) [Fintype α] [Nonempty α] (k l : ℕ),
    0 < k → 0 < l → ∀ (det : Bool) (L : Set (List α)),
      L ∈ HolzerGenBPClass α (k * l + 1) det →
      HolzerPackLanguage k L ∈ HolzerGenBPClass (HolzerTupleAlphabet α k) (l + 1) det

end Agafonov.Holzer
