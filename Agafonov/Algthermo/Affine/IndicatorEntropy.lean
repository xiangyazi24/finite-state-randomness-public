module
public import Agafonov.Algthermo.Affine.WindowEntropy
@[expose] public section

/-!
# Conditional subadditivity for finite empirical observations

The chain rule and deterministic coarsening give subadditivity for a finite
vector over the `[1,N]` sample. A finite-valued observation has the same
fibers as its vector of symbol indicators, giving note 35, §3.1, Lemma L3.
-/

namespace Agafonov.Algthermo.Affine

open Agafonov.Algthermo
open scoped BigOperators

/-- The normalized empirical chain rule for a pair of observations. -/
theorem conditionalBits_pair_chain {A B C : Type*} (x : ℕ → A) (y : ℕ → B)
    (c : ℕ → C) (N : ℕ) :
    conditionalBits (fun t => (x t, y t)) c N =
      conditionalBits x c N + conditionalBits y (fun t => (c t, x t)) N := by
  by_cases hN : N = 0
  · simp [hN, conditionalBits]
  · have H := sampleConditionalBitSum_prod (Finset.Icc 1 N) x y c
    simp only [sampleConditionalBitSum_Icc, ← mul_add] at H
    exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr hN) H

/-- Conditional entropy of a pair is bounded by the sum of the individual entropies. -/
theorem conditionalBits_pair_le {A B C : Type*} (x : ℕ → A) (y : ℕ → B)
    (c : ℕ → C) (N : ℕ) :
    conditionalBits (fun t => (x t, y t)) c N ≤ conditionalBits x c N + conditionalBits y c N := by
  rw [conditionalBits_pair_chain]
  apply add_le_add_right
  exact empiricalBits_factor y (fun t => (c t, x t)) Prod.fst N

/-- Conditional entropy is subadditive over an ordered vector of observed coordinates. -/
theorem conditionalBits_vector_le {A C : Type*} {m : ℕ} (x : ℕ → Fin m → A)
    (c : ℕ → C) (N : ℕ) :
    conditionalBits x c N ≤ ∑ i, conditionalBits (fun t => x t i) c N := by
  by_cases hN : N = 0
  · simp [hN, conditionalBits]
  have hp : 0 < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
  apply (mul_le_mul_iff_of_pos_left hp).mp
  rw [← sampleConditionalBitSum_Icc, sampleConditionalBitSum_vector, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [sampleConditionalBitSum_Icc]
  apply mul_le_mul_of_nonneg_left _ hp.le
  exact empiricalBits_factor (fun t => x t i)
    (fun t => (c t, fun j : Fin i.val => x t ⟨j.val, j.isLt.trans i.isLt⟩)) Prod.fst N

/-- A finite mask's conditional entropy is at most the sum of the entropies
of its Boolean symbol indicators. -/
theorem conditionalBits_le_sum_indicators {A C : Type*} [Fintype A] [DecidableEq A]
    (x : ℕ → A) (c : ℕ → C) (N : ℕ) :
    conditionalBits x c N ≤ ∑ a, conditionalBits (fun t => decide (x t = a)) c N := by
  classical
  let e := (Fintype.equivFin A).symm
  let v (t : ℕ) (i : Fin (Fintype.card A)) : Bool := decide (x t = e i)
  have hencode (s t : ℕ) : x s = x t ↔ v s = v t := by
    constructor
    · intro h
      funext i
      simp only [v, h]
    · intro h
      have he := congrFun h (e.symm (x s))
      simp only [v, Equiv.apply_symm_apply, decide_true] at he
      exact (of_decide_eq_true he.symm).symm
  rw [conditionalBits_congr_observations x v c N hencode]
  calc
    _ ≤ ∑ i, conditionalBits (fun t => v t i) c N := conditionalBits_vector_le v c N
    _ = _ := Fintype.sum_equiv e _ _ (fun _ => rfl)

end Agafonov.Algthermo.Affine
