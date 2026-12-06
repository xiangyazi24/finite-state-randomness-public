module
public import Agafonov.Holzer.PackingTheorems
public import Agafonov.Holzer.ComplexityStatement
public import Mathlib.Data.Set.Card
@[expose] public section

/-!
# Branching-program width and alphabet scope

Holzer, *Multi-head finite automata: data-independent versus data-dependent
computations*, Corollaries 11 and 23, Lemma 12, and Theorem 22.
-/

namespace Agafonov.Holzer

/-- Reachability in exactly the given number of edges from the source,
before fixing the input bits (Section 2). -/
def holzerDagReachAt {n : ℕ} (B : HolzerDagProgram n) :
    ℕ → Fin B.size → Prop
  | 0, v => v = B.start
  | t + 1, v => ∃ u, holzerDagReachAt B t u ∧ HolzerDagEdge B u v

/-- Level membership by graph distance from the source in an acyclic
branching program. Edges can join nodes at nonconsecutive levels. -/
def holzerDagLevel {n : ℕ} (B : HolzerDagProgram n) (t : ℕ) :
    Set (Fin B.size) :=
  {v | holzerDagReachAt B t v ∧ ∀ j < t, ¬ holzerDagReachAt B j v}

/-- General acyclic programs with width bounded by a power of the
input length and polynomial depth (Section 2). Exponent zero is
constant width. Bounds include the finitely many short inputs. -/
def HolzerDagWidthClass (k : ℕ) (det : Bool) : HolzerBinaryClass :=
  {L | ∃ (B : (n : ℕ) → HolzerDagProgram n) (C D e : ℕ),
    0 < C ∧ 0 < D ∧
    (∀ n, HolzerDagOrdered (B n) ∧
      (det = true → HolzerDagDeterministic (B n)) ∧
      (∀ t, (holzerDagLevel (B n) t).ncard ≤ C * (n + 2)^k) ∧
      (∀ t v, holzerDagReachAt (B n) t v → t ≤ D * (n + 1)^e)) ∧
    ∀ w, w ∈ L ↔ HolzerDagAccepts (B w.length) (HolzerBPInput w)}

/-- Lemma 12 using width defined on arbitrary acyclic programs. -/
def HolzerDagWidthLemmaTwelveStatement : Prop :=
  ∀ k det, 0 < k → HolzerNuClass Bool k det false = HolzerDagWidthClass k det

/-- Corollary 11 using distance levels in arbitrary acyclic programs. -/
def HolzerDagWidthCorollaryElevenStatement : Prop :=
  ∀ det L,
    (∃ k, 0 < k ∧ L ∈ HolzerNuDiClass Bool k det false .definedTime) ↔
    L ∈ HolzerDagWidthClass 0 det

/-- Theorem 22 with the equality interpreted on the binary alphabet of Section 2. -/
def HolzerBinaryTheoremTwentyTwoStatement : Prop :=
  ∀ k l r det, 0 < k → 0 < l → 0 < r →
    HolzerNuClass Bool l det false = HolzerNuClass Bool r det false →
    HolzerNuClass Bool (k * l) det false = HolzerNuClass Bool (k * r) det false

/-- Corollary 23 with the collapse premise on the binary alphabet alone. -/
def HolzerBinaryCorollaryTwentyThreeStatement : Prop :=
  ∀ k det, 0 < k →
    HolzerNuClass Bool k det false = HolzerNuClass Bool (2 * k) det false →
    ∀ j, k ≤ j → HolzerNuClass Bool j det false = HolzerNuClass Bool k det false

end Agafonov.Holzer
