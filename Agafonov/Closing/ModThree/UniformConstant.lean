module
public import Agafonov.FSD.CircuitQueryMachine
public import Agafonov.FSD.StatementsDLLM
@[expose] public section

/-!
# A logspace-uniform circuit for the all-one sequence

The one-gate circuit uses the empty conjunction. Its direct queries in the
model of Dai, Lathrop, Lutz and Mayordomo (2004), Section 2, are three fixed
patterns of unary tuples.
-/

namespace Agafonov.Closing.ModThree

open Agafonov.FSD Agafonov.Holzer Agafonov.Holzer.Logspace

private def oneCircuit (n : ℕ) : BooleanCircuit n where
  size := 1
  output := 0
  gate _ := .conjunction
  wire _ _ := false
  level _ := 0
  wire_increases _ _ h := by contradiction
  literal_no_wires _ _ _ _ _ := rfl

private def oneQuery (tag arg : ℕ) (a : Fin 3 → ℕ) : Prop := a 1 = tag ∧ a 2 = arg

private instance (tag arg : ℕ) : DecidablePred (oneQuery tag arg) :=
  fun a => inferInstanceAs (Decidable (a 1 = tag ∧ a 2 = arg))

private theorem oneQuery_register (tag arg : ℕ) : IndReg (oneQuery tag arg) := by
  have h₁ : IndReg (fun a => a 1 = tag) := IndReg.eq (RegComp.coord 3 1) (RegComp.const 3 tag)
  have h₂ : IndReg (fun a => a 2 = arg) := IndReg.eq (RegComp.coord 3 2) (RegComp.const 3 arg)
  refine RegComp.of_eq (fun a => ?_) (RegComp.mul h₁ h₂)
  by_cases htag : a 1 = tag <;> by_cases harg : a 2 = arg <;> simp [oneQuery, htag, harg]

private theorem one_direct :
    directConnections oneCircuit = circuitTupleLanguage (oneQuery 0 1) ∪
      (circuitTupleLanguage (oneQuery 1 0) ∪ circuitTupleLanguage (oneQuery 4 0)) := by
  ext w
  constructor
  · rintro ⟨n, q, rfl, h⟩
    cases q with
    | size s =>
        exact Or.inl ⟨![n, 0, s], rfl, rfl, h⟩
    | output g =>
        exact Or.inr (Or.inl ⟨![n, 1, g], rfl, rfl, h⟩)
    | conjunction g =>
        obtain ⟨u, rfl, _⟩ := h
        have hlt : u.val < 1 := u.isLt
        have hu : u.val = 0 := by omega
        exact Or.inr (Or.inr ⟨![n, 4, u.val], rfl, rfl, hu⟩)
    | disjunction g => simp [CircuitFact.Holds, oneCircuit] at h
    | wire g h' => simp [CircuitFact.Holds, oneCircuit] at h
    | literal g i b => simp [CircuitFact.Holds, oneCircuit] at h
  · rintro (⟨a, rfl, ht, ha⟩ | ⟨a, rfl, ht, ha⟩ | ⟨a, rfl, ht, ha⟩)
    · exact ⟨a 0, .size (a 2), by simp [holzerTuple, List.ofFn_succ, CircuitFact.fields, ht], ha⟩
    · exact ⟨a 0, .output (a 2), by simp [holzerTuple, List.ofFn_succ, CircuitFact.fields, ht], ha⟩
    · exact ⟨a 0, .conjunction (a 2),
        by simp [holzerTuple, List.ofFn_succ, CircuitFact.fields, ht], ⟨(oneCircuit (a 0)).output, ha.symm, rfl⟩⟩

/-- A single empty conjunction computes the all-one stream. Its true
direct-connection queries are three fixed unary tuple patterns. -/
theorem allOne_uniform : LogspaceUniformACZero (sequenceLanguage (fun _ => true)) := by
  refine ⟨oneCircuit, ⟨0, 1, 0, by decide, ?_⟩, ?_, ?_⟩
  · intro n
    simp [oneCircuit]
  · intro n x
    refine ⟨fun _ => true, ?_, ?_⟩
    · intro g
      simp [oneCircuit]
    · rfl
  · rw [one_direct]
    exact tupleQuery_logspace _ _ _ (oneQuery_register 0 1) (oneQuery_register 1 0)
      (oneQuery_register 4 0)

end Agafonov.Closing.ModThree
