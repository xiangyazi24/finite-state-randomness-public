module
public import Agafonov.Closing.ModThree.BooleanDegree
public import Agafonov.Closing.ModThree.LinearTests
public import Agafonov.FSD.CircuitEvaluation
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
@[expose] public section

/-!
# Low-degree approximation of bounded-depth circuits

Razborov–Smolensky polynomial approximation on the Boolean circuit model of
Dai, Lathrop, Lutz and Mayordomo (2004), Section 2. An error set at each gate
is counted against its true predecessor values.
-/

namespace Agafonov.Closing.ModThree

open Agafonov.FSD

variable {K : Type*} [Field K]

/-- Constant functions have degree zero. -/
theorem constant_mem_degreeSpace {α : Type*} [Fintype α] (c : K) (d : ℕ) :
    (fun _ : α → Bool => c) ∈ degreeSpace (K := K) α d := by
  have h : monomial (K := K) (∅ : Finset α) ∈ degreeSpace (K := K) α d :=
    monomial_mem_degreeSpace (by simp)
  convert Submodule.smul_mem _ c h using 1
  funext x
  simp

/-- Coordinate functions have degree at most one on the Boolean cube. -/
theorem coordinate_mem_degreeSpace {α : Type*} [Fintype α] (a : α) :
    (fun x : α → Bool => bitValue (K := K) (x a)) ∈ degreeSpace (K := K) α 1 := by
  classical
  convert monomial_mem_degreeSpace (K := K) (s := {a}) (d := 1) (by simp) using 1
  funext x
  simp [monomial, bitValue]

private theorem one_sub_mem_degreeSpace {α : Type*} [Fintype α] {d : ℕ}
    {f : (α → Bool) → K} (hf : f ∈ degreeSpace (K := K) α d) :
    1 - f ∈ degreeSpace (K := K) α d :=
  Submodule.sub_mem _ (constant_mem_degreeSpace 1 d) hf

private theorem prod_mem_degreeSpace {α I : Type*} [Fintype α] (s : Finset I)
    {f : I → (α → Bool) → K} (a : ℕ)
    (hf : ∀ i ∈ s, f i ∈ degreeSpace (K := K) α a) :
    (∏ i ∈ s, f i) ∈ degreeSpace (K := K) α (s.card * a) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp only [Finset.prod_empty, Finset.card_empty, Nat.zero_mul]
      exact constant_mem_degreeSpace (α := α) (1 : K) 0
  | insert i s hi ih =>
      rw [Finset.prod_insert hi, Finset.card_insert_of_notMem hi, Nat.succ_mul, Nat.add_comm]
      exact mul_mem_degreeSpace (hf i (Finset.mem_insert_self _ _))
        (ih (fun j hj => hf j (Finset.mem_insert_of_mem hj)))

private theorem testedDisjunction_mem_degreeSpace {α I : Type*} [Fintype α] [Fintype I]
    {t : ℕ} (r : Fin t → I → Bool) (f : I → (α → Bool) → K) (a : ℕ)
    (hf : ∀ i, f i ∈ degreeSpace (K := K) α a) :
    (fun x => testedDisjunction (K := K) r (fun i => f i x)) ∈
      degreeSpace (K := K) α (t * a) := by
  let L (k : Fin t) : (α → Bool) → K := ∑ i, (if r k i then (1 : K) else 0) • f i
  have hL (k : Fin t) : L k ∈ degreeSpace (K := K) α a :=
    Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hf i)
  have hp := prod_mem_degreeSpace (Finset.univ : Finset (Fin t)) a
    (f := fun k => 1 - L k) (fun k _ => one_sub_mem_degreeSpace (hL k))
  simp only [Finset.card_univ, Fintype.card_fin] at hp
  have h := one_sub_mem_degreeSpace hp
  convert h using 1
  funext x
  simp only [testedDisjunction, L, Pi.sub_apply, Pi.one_apply,
    Finset.prod_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]

private abbrev Incoming {m : ℕ} (C : BooleanCircuit m) (g : Fin C.size) :=
  {i : Fin C.size // C.wire i g = true}

private noncomputable def circuitApprox {α : Type*} {m t : ℕ} (C : BooleanCircuit m)
    (input : (α → Bool) → Fin m → Bool) (rows : (g : Fin C.size) → Fin t → Incoming C g → Bool)
    (g : Fin C.size) (x : α → Bool) : K :=
  match C.gate g with
  | .literal j b => bitValue (if b then !(input x j) else input x j)
  | .conjunction =>
      1 - testedDisjunction (rows g) (fun i => 1 - circuitApprox C input rows i.val x)
  | .disjunction =>
      testedDisjunction (rows g) (fun i => circuitApprox C input rows i.val x)
termination_by C.level g
decreasing_by all_goals exact C.wire_increases _ _ i.property

private theorem circuitApprox_gate_degree {α : Type*} [Fintype α] {m t : ℕ}
    (C : BooleanCircuit m) (input : (α → Bool) → Fin m → Bool)
    (rows : (g : Fin C.size) → Fin t → Incoming C g → Bool) (g : Fin C.size)
    {a b : ℕ} (hb : 1 ≤ b) (ha : t * a ≤ b)
    (hinput : ∀ j, (fun x => bitValue (K := K) (input x j)) ∈ degreeSpace (K := K) α 1)
    (hpred : ∀ i : Incoming C g,
      circuitApprox (K := K) C input rows i.val ∈ degreeSpace (K := K) α a) :
    circuitApprox (K := K) C input rows g ∈ degreeSpace (K := K) α b := by
  cases hgate : C.gate g with
  | literal j neg =>
      have he (x : α → Bool) : circuitApprox (K := K) C input rows g x =
          bitValue (K := K) (if neg then !(input x j) else input x j) := by
        rw [circuitApprox, hgate]
      rw [funext he]
      apply degreeSpace_mono hb
      cases neg
      · exact hinput j
      · have hf : (fun x : α → Bool => bitValue (K := K) (if true then !(input x j) else input x j)) =
            (1 - fun x => bitValue (K := K) (input x j)) := by
          funext x
          simp [bitValue_not]
        rw [hf]
        exact one_sub_mem_degreeSpace (hinput j)
  | conjunction =>
      let f : Incoming C g → (α → Bool) → K := fun i => 1 - circuitApprox C input rows i.val
      have hf (i : Incoming C g) : f i ∈ degreeSpace (K := K) α a :=
        one_sub_mem_degreeSpace (hpred i)
      have hdeg := testedDisjunction_mem_degreeSpace (rows g) f a hf
      have he : circuitApprox (K := K) C input rows g =
          1 - (fun x => testedDisjunction (rows g) (fun i => f i x)) := by
        funext x
        rw [circuitApprox, hgate]
        rfl
      rw [he]
      exact degreeSpace_mono ha (one_sub_mem_degreeSpace hdeg)
  | disjunction =>
      let f : Incoming C g → (α → Bool) → K := fun i => circuitApprox C input rows i.val
      have hf (i : Incoming C g) : f i ∈ degreeSpace (K := K) α a := hpred i
      have hdeg := testedDisjunction_mem_degreeSpace (rows g) f a hf
      have he : circuitApprox (K := K) C input rows g =
          fun x => testedDisjunction (rows g) (fun i => f i x) := by
        funext x
        rw [circuitApprox, hgate]
      rw [he]
      exact degreeSpace_mono ha hdeg

private theorem circuitApprox_degree {α : Type*} [Fintype α] {m t : ℕ} (C : BooleanCircuit m)
    (input : (α → Bool) → Fin m → Bool) (rows : (g : Fin C.size) → Fin t → Incoming C g → Bool)
    (ht : 1 ≤ t)
    (hinput : ∀ j, (fun x => bitValue (K := K) (input x j)) ∈ degreeSpace (K := K) α 1) :
    ∀ g, circuitApprox (K := K) C input rows g ∈ degreeSpace (K := K) α (t ^ C.level g) := by
  suffices bound : ∀ l : ℕ, ∀ g, C.level g = l →
      circuitApprox (K := K) C input rows g ∈ degreeSpace (K := K) α (t ^ l) by
    intro g
    exact bound _ g rfl
  intro l
  induction l using Nat.strongRecOn with
  | ind l ih =>
    intro g hg
    let a := if l = 0 then 0 else t ^ (l - 1)
    have ha : t * a ≤ t ^ l := by
      cases l with
      | zero => simp [a]
      | succ l => simp [a, pow_succ, Nat.mul_comm]
    apply circuitApprox_gate_degree C input rows g (one_le_pow₀ ht) ha hinput
    intro i
    have hi := (C.wire_increases _ _ i.property).trans_eq hg
    refine degreeSpace_mono ?_ (ih _ hi i.val rfl)
    dsimp [a]
    rw [ite_eq_right (by omega : l ≠ 0)]
    exact Nat.pow_le_pow_right ht (by omega)

private theorem eval_disjunction {m : ℕ} (C : BooleanCircuit m) (x : Fin m → Bool)
    (g : Fin C.size) (h : C.gate g = .disjunction) :
    C.eval x g = decide (∃ i : Incoming C g, C.eval x i.val = true) := by
  classical
  have hv := C.eval_evaluation x g
  rw [h] at hv
  change C.eval x g = true ↔ ∃ i, C.wire i g = true ∧ C.eval x i = true at hv
  apply Bool.eq_iff_iff.mpr
  rw [hv, decide_eq_true_eq]
  exact ⟨fun ⟨i, hw, hi⟩ => ⟨⟨i, hw⟩, hi⟩, fun ⟨i, hi⟩ => ⟨i.val, i.property, hi⟩⟩

private theorem eval_conjunction {m : ℕ} (C : BooleanCircuit m) (x : Fin m → Bool)
    (g : Fin C.size) (h : C.gate g = .conjunction) :
    C.eval x g = !(decide (∃ i : Incoming C g, Bool.not (C.eval x i.val) = true)) := by
  classical
  have hv := C.eval_evaluation x g
  rw [h] at hv
  change C.eval x g = true ↔ ∀ i, C.wire i g = true → C.eval x i = true at hv
  apply Bool.eq_iff_iff.mpr
  rw [hv]
  simp only [Bool.not_eq_true', decide_eq_false_iff_not]
  constructor
  · intro he
    rintro ⟨i, hi⟩
    rw [he i.val i.property] at hi
    contradiction
  · intro he i hiw
    cases hi : C.eval x i
    · exact (he ⟨⟨i, hiw⟩, hi⟩).elim
    · rfl

variable [CharP K 2]

/-- A circuit of level at most `d` has a degree-`t^d` approximation,
with at most `size / 2^t` of all inputs in its error set. Each external input
may be substituted by a constant or a coordinate of the Boolean cube. -/
theorem exists_circuitApprox {α : Type*} [Fintype α] {m : ℕ} (C : BooleanCircuit m)
    (input : (α → Bool) → Fin m → Bool) (t d : ℕ) (ht : 1 ≤ t)
    (hlevel : ∀ g, C.level g ≤ d)
    (hinput : ∀ j, (fun x => bitValue (K := K) (input x j)) ∈ degreeSpace (K := K) α 1) :
    ∃ (p : (α → Bool) → K) (E : Finset (α → Bool)),
      p ∈ degreeSpace (K := K) α (t ^ d) ∧
      2 ^ t * E.card ≤ C.size * 2 ^ Fintype.card α ∧
      ∀ x ∉ E, p x = bitValue (C.eval (input x) C.output) := by
  classical
  let y (g : Fin C.size) (x : α → Bool) (i : Incoming C g) :=
    match C.gate g with
    | .conjunction => !(C.eval (input x) i.val)
    | _ => C.eval (input x) i.val
  choose rows errors hsize hexact using
    fun g : Fin C.size => exists_testedDisjunction (K := K) (y g) t
  let E := Finset.univ.biUnion errors
  refine ⟨circuitApprox C input rows C.output, E, ?_, ?_, ?_⟩
  · exact degreeSpace_mono (Nat.pow_le_pow_right ht (hlevel _))
      (circuitApprox_degree C input rows ht hinput _)
  · have hc : ∀ g, 2 ^ t * (errors g).card ≤ 2 ^ Fintype.card α := by
      intro g
      simpa [Fintype.card_fun] using hsize g
    calc
      2 ^ t * E.card ≤ 2 ^ t * ∑ g, (errors g).card :=
        Nat.mul_le_mul_left _ Finset.card_biUnion_le
      _ = ∑ g, 2 ^ t * (errors g).card := Finset.mul_sum _ _ _
      _ ≤ ∑ _g : Fin C.size, 2 ^ Fintype.card α :=
        Finset.sum_le_sum fun g _ => hc g
      _ = _ := by simp
  · intro x hx
    suffices all : ∀ l : ℕ, ∀ g, C.level g = l →
        circuitApprox (K := K) C input rows g x = bitValue (C.eval (input x) g) from
      all _ _ rfl
    intro l
    induction l using Nat.strongRecOn with
    | ind l ih =>
      intro g hg
      have hp (i : Incoming C g) :
          circuitApprox (K := K) C input rows i.val x =
            bitValue (C.eval (input x) i.val) :=
        ih _ ((C.wire_increases _ _ i.property).trans_eq hg) _ rfl
      have hm : x ∉ errors g :=
        fun he => hx (Finset.mem_biUnion.mpr ⟨g, Finset.mem_univ _, he⟩)
      have he := hexact g x hm
      rw [circuitApprox]
      cases hgate : C.gate g with
      | literal j b =>
          have hv := C.eval_evaluation (input x) g
          rw [hgate] at hv
          exact congrArg (bitValue (K := K)) hv.symm
      | conjunction =>
          rw [eval_conjunction C (input x) g hgate, bitValue_not]
          have hneg (i : Incoming C g) : 1 - circuitApprox (K := K) C input rows i.val x =
              bitValue (Bool.not (C.eval (input x) i.val)) := by
            rw [hp, bitValue_not]
          simp only [y, hgate] at he
          simpa only [hneg] using congrArg (fun z : K => 1 - z) he
      | disjunction =>
          rw [eval_disjunction C (input x) g hgate]
          simpa only [y, hgate, hp] using he

end Agafonov.Closing.ModThree
