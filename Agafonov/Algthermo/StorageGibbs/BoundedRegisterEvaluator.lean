module
public import Agafonov.Algthermo.StorageGibbs.RegisterRecursion
public import Agafonov.Algthermo.StorageAlternatives
public import Mathlib.Computability.PartrecCode
@[expose] public section

/-!
# Bounded code evaluation in registers

A single partial-recursive code supplies the tape generator in
Proposition 7.4 of the half-barrier paper. Its total bounded evaluator
compiles by primitive recursion, and completeness of the bounded
evaluator ensures that the outer fuel search terminates.
-/

namespace Agafonov.Algthermo.StorageGibbs

open Algthermo.Storage

noncomputable section

/-- Every primitive-recursive vector operation has a finite register program. -/
theorem registerEvaluates_of_primrec {n : ℕ} {f : List.Vector ℕ n → ℕ}
    (hf : Nat.Primrec' f) : RegisterEvaluates f := by
  induction hf with
  | zero => exact registerEvaluates_const 0 0
  | succ => exact registerEvaluates_succ
  | get i => exact registerEvaluates_get i
  | comp _ _ _ hf hg => exact registerEvaluates_comp hf hg
  | prec _ _ hf hg => exact registerEvaluates_prec hf hg

/-- Extract the fixed partial-recursive code for the given digit function. -/
theorem exists_digitCode (x : Tape) (hc : Computable (fun n => (x n).val)) :
    ∃ c : Nat.Partrec.Code, ∀ n, c.eval n = Part.some (x n).val := by
  obtain ⟨c,hc'⟩ := Nat.Partrec.Code.exists_code.mp (Partrec.nat_iff.mp hc.partrec)
  exact ⟨c, fun n => congrFun hc' n⟩

/-- Evaluate the fixed code at the indicated finite fuel. -/
def digitEvalAt (c : Nat.Partrec.Code) (v : List.Vector ℕ 2) : Option ℕ :=
  c.evaln v.tail.head v.head

private theorem digitEvalAt_primrec (c : Nat.Partrec.Code) : Primrec (digitEvalAt c) :=
  Nat.Partrec.Code.primrec_evaln.comp
    (((Primrec.vector_head.comp Primrec.vector_tail).pair (Primrec.const c)).pair Primrec.vector_head)

/-- The first register argument is the input and the second is the fuel.
The guard is 1 before the evaluator has enough fuel and 0 after success. -/
def digitFuelGuard (c : Nat.Partrec.Code) (v : List.Vector ℕ 2) : ℕ :=
  Option.casesOn (digitEvalAt c v) 1 (fun _ => 0)

/-- The digit at a successful fuel value. -/
def digitFuelValue (c : Nat.Partrec.Code) (v : List.Vector ℕ 2) : ℕ :=
  (digitEvalAt c v).getD 0

/-- The guard is an ordinary total register program. -/
theorem registerEvaluates_digitFuelGuard (c : Nat.Partrec.Code) :
    RegisterEvaluates (digitFuelGuard c) :=
  registerEvaluates_of_primrec (Nat.Primrec'.of_prim
    (Primrec.option_casesOn (digitEvalAt_primrec c) (Primrec.const 1) ((Primrec.const 0).to₂)))

/-- The digit result is an ordinary total register program. -/
theorem registerEvaluates_digitFuelValue (c : Nat.Partrec.Code) :
    RegisterEvaluates (digitFuelValue c) :=
  registerEvaluates_of_primrec (Nat.Primrec'.of_prim
    (Primrec.option_getD.comp (digitEvalAt_primrec c) (Primrec.const 0)))

/-- A total digit code has a least successful fuel on each input. That
fuel exceeds the input, and every successful evaluation reads the same digit. -/
theorem leastDigitFuel (c : Nat.Partrec.Code) (n a : ℕ) (h : c.eval n = Part.some a) :
    ∃ k, n < k ∧ c.evaln k n = some a ∧ ∀ j < k, c.evaln j n = none := by
  have hmem : a ∈ c.eval n := by rw [h]; exact Part.mem_some _
  have hex : ∃ k, a ∈ c.evaln k n := Nat.Partrec.Code.evaln_complete.mp hmem
  let k := Nat.find hex
  have hs : a ∈ c.evaln k n := Nat.find_spec hex
  refine ⟨k,Nat.Partrec.Code.evaln_bound hs,hs,?_⟩
  intro j hj
  cases he : c.evaln j n with
  | none => rfl
  | some b =>
      have hb : b ∈ c.eval n := Nat.Partrec.Code.evaln_sound he
      have hab := Part.mem_unique hmem hb
      exact (Nat.find_min hex hj (hab.symm ▸ he)).elim

end

end Agafonov.Algthermo.StorageGibbs
