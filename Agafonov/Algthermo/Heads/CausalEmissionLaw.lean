module
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Basic.Real.Basic
@[expose] public section

/-!
# Finite word mass for a causal emission rule

The noisy copy test in the restricted blind separator (§2.3)
uses independent primitive draws. On a prescribed target word,
each draw must pass the test at the prescribed earlier prefix.
Summing the independent draws gives the exact product law.
-/

namespace Agafonov.Algthermo.Heads

open scoped BigOperators Classical

noncomputable section

/-- Generate a finite word from one primitive draw per step
with a rule allowed to inspect the already emitted prefix. -/
def causalEmitWord {A B : Type*} (emit : List B → A → B) (input : ℕ → A) : ℕ → List B
  | 0 => []
  | n+1 =>
      let u := causalEmitWord emit input n
      u++[emit u (input n)]

/-- The causal rule emits precisely one letter per draw. -/
theorem causalEmitWord_length {A B : Type*} (emit : List B → A → B) (input : ℕ → A) (n : ℕ) :
    (causalEmitWord emit input n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [causalEmitWord,List.length_append,List.length_singleton,ih]

private theorem causalEmitWord_take {A B : Type*} (emit : List B → A → B) (input : ℕ → A) (n m : ℕ)
    (h : m ≤ n) : (causalEmitWord emit input n).take m = causalEmitWord emit input m := by
  induction n with
  | zero =>
      have hm : m = 0 := by omega
      subst m
      rfl
  | succ n ih =>
      by_cases hm : m ≤ n
      · have hm' : m ≤ (causalEmitWord emit input n).length := by rwa [causalEmitWord_length]
        rw [causalEmitWord,List.take_append_of_le_length hm',ih hm]
      · have he : m = n+1 := by omega
        rw [he]
        exact List.take_of_length_le (causalEmitWord_length emit input (n+1)).le

/-- A prescribed word fixes every pre-read emission test. -/
theorem causalEmitWord_eq_iff {A B : Type*} (emit : List B → A → B) (input : ℕ → A) (w : List B) :
    causalEmitWord emit input w.length = w ↔ ∀ i : Fin w.length,
      emit (w.take i.val) (input i.val) = w[i.val] := by
  constructor
  · intro h i
    have htake (m : ℕ) (hm : m ≤ w.length) : causalEmitWord emit input m = w.take m := by
      rw [← causalEmitWord_take emit input w.length m hm,h]
    have H := htake (i.val+1) i.isLt
    rw [causalEmitWord,htake i.val i.isLt.le,List.take_succ_eq_append_getElem i.isLt] at H
    exact List.singleton_inj.mp (List.append_cancel_left H)
  · intro h
    have H (m : ℕ) (hm : m ≤ w.length) : causalEmitWord emit input m = w.take m := by
      induction m with
      | zero => rfl
      | succ n ih =>
          have hp : n < w.length := hm
          rw [causalEmitWord,ih hp.le,List.take_succ_eq_append_getElem hp,h ⟨n,hp⟩]
    exact (H w.length le_rfl).trans List.take_length

/-- Extend finitely many primitive draws by their default value. -/
def finiteEmissionDraws {A : Type*} [Inhabited A] {n : ℕ} (v : Fin n → A) (i : ℕ) : A :=
  if h : i < n then v ⟨i,h⟩ else default

/-- The mass of a prescribed emitted word is the product of the
single-step masses computed at its prescribed prefixes. -/
theorem causalEmitWord_mass {A B : Type*} [Fintype A] [Inhabited A] (p : A → ℝ)
    (emit : List B → A → B) (w : List B) :
    (∑ v : Fin w.length → A, (∏ i, p (v i))*
      (if causalEmitWord emit (finiteEmissionDraws v) w.length = w then 1 else 0)) =
      ∏ i : Fin w.length, ∑ a : A, if emit (w.take i.val) a = w[i.val] then p a else 0 := by
  let f (i : Fin w.length) (a : A) := if emit (w.take i.val) a = w[i.val] then p a else 0
  change _ = ∏ i, ∑ a, f i a
  rw [Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro v _
  have he : causalEmitWord emit (finiteEmissionDraws v) w.length = w ↔ ∀ i : Fin w.length,
      emit (w.take i.val) (v i) = w[i.val] := by
    rw [causalEmitWord_eq_iff]
    simp only [finiteEmissionDraws,dite_eq_left (Fin.isLt _),Fin.eta]
  by_cases hv : causalEmitWord emit (finiteEmissionDraws v) w.length = w
  · rw [ite_eq_left hv,mul_one]
    exact Finset.prod_congr rfl (fun i _ => (ite_eq_left (he.mp hv i)).symm)
  · rw [ite_eq_right hv,mul_zero]
    obtain ⟨i,hi⟩ := not_forall.mp (fun h => hv (he.mpr h))
    exact (Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)).symm

end
end Agafonov.Algthermo.Heads
