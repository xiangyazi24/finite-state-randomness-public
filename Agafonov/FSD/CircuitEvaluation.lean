import Agafonov.FSD.StatementsDLLM

/-!
# Total Boolean circuit evaluation

Dai, Lathrop, Lutz and Mayordomo (2004), Section 2 and Theorems 6.2–6.3.
The levels make the Boolean equations recursive along incoming wires.
-/

namespace Agafonov.FSD

namespace BooleanCircuit

/-- Evaluate an input literal or aggregate the values on the incoming wires. -/
noncomputable def eval {n : ℕ} (C : BooleanCircuit n) (x : Fin n → Bool)
    (g : Fin C.size) : Bool := by
  classical
  exact match C.gate g with
  | .literal a b => if b then !(x a) else x a
  | .conjunction =>
      decide (∀ i : {i // C.wire i g = true}, eval C x i.val = true)
  | .disjunction =>
      decide (∃ i : {i // C.wire i g = true}, eval C x i.val = true)
termination_by C.level g
decreasing_by
  all_goals
    first
    | exact C.wire_increases _ _ i.property
    | exact C.wire_increases _ _ a.property

/-- The recursive values satisfy the Boolean equations at every gate. -/
theorem eval_evaluation {n : ℕ} (C : BooleanCircuit n) (x : Fin n → Bool) :
    C.Evaluation x (C.eval x) := by
  classical
  intro g
  rw [eval]
  cases C.gate g with
  | literal a b => rfl
  | conjunction =>
      simp only [decide_eq_true_eq]
      exact ⟨fun h i hi => h ⟨i, hi⟩, fun h i => h i.val i.property⟩
  | disjunction =>
      simp only [decide_eq_true_eq]
      exact ⟨fun ⟨i, hi⟩ => ⟨i.val, i.property, hi⟩, fun ⟨i, hw, hi⟩ => ⟨⟨i, hw⟩, hi⟩⟩

/-- Evaluation is determined at every gate by its predecessors. -/
theorem evaluation_unique {n : ℕ} (C : BooleanCircuit n) (x : Fin n → Bool)
    {v w : Fin C.size → Bool} (hv : C.Evaluation x v) (hw : C.Evaluation x w) : v = w := by
  funext g
  suffices h : ∀ m : ℕ, ∀ i : Fin C.size, C.level i = m → v i = w i from h _ g rfl
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
      intro i hi
      have hp : ∀ j, C.wire j i = true → v j = w j := by
        intro j hj
        exact ih _ (hi ▸ C.wire_increases _ _ hj) _ rfl
      have hvi := hv i
      have hwi := hw i
      cases hg : C.gate i with
      | literal a b =>
          simp only [hg] at hvi hwi
          exact hvi.trans hwi.symm
      | conjunction =>
          simp only [hg] at hvi hwi
          apply Bool.eq_iff_iff.mpr
          rw [hvi, hwi]
          constructor
          · intro h j hj
            rw [← hp j hj]
            exact h j hj
          · intro h j hj
            rw [hp j hj]
            exact h j hj
      | disjunction =>
          simp only [hg] at hvi hwi
          apply Bool.eq_iff_iff.mpr
          rw [hvi, hwi]
          constructor
          · rintro ⟨j, hj, h⟩
            exact ⟨j, hj, hp j hj ▸ h⟩
          · rintro ⟨j, hj, h⟩
            exact ⟨j, hj, (hp j hj).symm ▸ h⟩

end BooleanCircuit
end Agafonov.FSD

#print axioms Agafonov.FSD.BooleanCircuit.eval_evaluation
#print axioms Agafonov.FSD.BooleanCircuit.evaluation_unique
