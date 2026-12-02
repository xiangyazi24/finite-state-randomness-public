import Agafonov.Holzer.HierarchyProof
import Agafonov.Holzer.UniformTheoremEight
import Agafonov.Holzer.UnaryAlgFinDone

/-!
# Uniform head classes at defined times

Holzer, *Multi-head finite automata: data-independent versus data-dependent
computations*, Definition 1, Theorems 8, 17 and 19, and Corollary 9.
-/

namespace Agafonov.Holzer

open Logspace

/-- Theorem 8 under the schedule condition of Definition 1 at defined times. -/
def HolzerDefinedTimeTheoremEightStatement : Prop :=
  HolzerUniformNCClass = HolzerDiUnion .definedTime

/-- Corollary 9 for the defined-time interpretation of Definition 1. -/
def HolzerDefinedTimeCorollaryNineStatement : Prop :=
  (HolzerUniformNCClass = LogspaceL ↔
    HolzerUniformClass Bool 2 true true ⊆ HolzerDiUnion .definedTime) ∧
  (HolzerUniformNCClass = LogspaceNL ↔
    HolzerUniformClass Bool 2 false true ⊆ HolzerDiUnion .definedTime)

/-- Theorem 17 includes both ordinary two-way hierarchies; the witness alphabet is binary. -/
def HolzerTheoremSeventeenStatement : Prop :=
  ∀ k : ℕ, 0 < k → ∀ det : Bool,
    HolzerProperInclusion (HolzerUniformClass Bool k det false)
      (HolzerUniformClass Bool (k + 1) det false)

/-- The deterministic half of Theorem 17 over any nonempty finite alphabet. -/
def HolzerDeterministicTheoremSeventeenStatement : Prop :=
  ∀ (α : Type) (_ : Fintype α) (_ : Nonempty α) (k : ℕ), 0 < k →
    HolzerProperInclusion (HolzerUniformClass α k true false)
      (HolzerUniformClass α (k + 1) true false)

/-- The unary diagonal carries over to the ordinary deterministic classes. -/
theorem holzerDeterministicTheoremSeventeen_holds :
    HolzerDeterministicTheoremSeventeenStatement := by
  intro α hf hn k hk
  letI : Fintype α := hf
  letI : Nonempty α := hn
  obtain ⟨U, hU, hnot⟩ := Alg.unaryHierarchySupplier k hk
  obtain ⟨L, hL, hnL⟩ := unary_separation_lift α k hk U hU hnot .full (Or.inr rfl)
  obtain ⟨hf', hn', hk', q, M, hd, hw, _, he⟩ := hL
  exact ⟨holzerUniform_det_mono (Nat.le_succ k),
    L, ⟨hf', hn', hk', q, M, hd, hw, he⟩, hnL⟩

/-- Theorem 19 for the defined-time interpretation of Definition 1. -/
def HolzerDefinedTimeTheoremNineteenStatement : Prop :=
  (∃ k : ℕ, 2 ≤ k ∧
    HolzerUniformDiClass Bool k true false .definedTime =
      HolzerUniformClass Bool k true false) →
  HolzerUniformNCClass = LogspaceL

#print axioms holzerDeterministicTheoremSeventeen_holds

end Agafonov.Holzer
