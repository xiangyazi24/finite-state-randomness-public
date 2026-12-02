import Agafonov.Algthermo.SelectorFreshWords
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

namespace Agafonov.Algthermo

open scoped BigOperators Classical

noncomputable section

/-- A multiplier on a finite continuation uses the factor determined
by the consumed history before each new letter. -/
def causalWordMultiplier (factor : List (Fin 2) → Fin 2 → ℝ) :
    List (Fin 2) → List (Fin 2) → ℝ
  | _, [] => 1
  | u, a :: w => factor u a * causalWordMultiplier factor (u ++ [a]) w

theorem causalWordMultiplier_nonneg (factor : List (Fin 2) → Fin 2 → ℝ)
    (hf : ∀ u a, 0 ≤ factor u a) (u w : List (Fin 2)) :
    0 ≤ causalWordMultiplier factor u w := by
  induction w generalizing u with
  | nil => exact zero_le_one
  | cons a w ih => exact mul_nonneg (hf u a) (ih (u ++ [a]))

/-- The complete uniform sum of causal fair multipliers is exactly
the number of possible words, regardless of the initial history. -/
theorem causalWordMultiplier_sum (factor : List (Fin 2) → Fin 2 → ℝ)
    (hf : ∀ u, ∑ a : Fin 2, factor u a = 2)
    (n : ℕ) (u : List (Fin 2)) :
    (∑ w : Fin n → Fin 2, causalWordMultiplier factor u (List.ofFn w)) =
      (2 : ℝ) ^ n := by
  classical
  induction n generalizing u with
  | zero => simp [causalWordMultiplier]
  | succ n ih =>
      calc
        _ = ∑ p : Fin 2 × (Fin n → Fin 2),
            causalWordMultiplier factor u (List.ofFn (Fin.cons p.1 p.2)) :=
          (Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (n+1) => Fin 2))
            (fun p => causalWordMultiplier factor u (List.ofFn (Fin.cons p.1 p.2)))
            (fun w => causalWordMultiplier factor u (List.ofFn w))
            (by intro p; rfl)).symm
        _ = ∑ a : Fin 2, ∑ w : Fin n → Fin 2,
            factor u a * causalWordMultiplier factor (u ++ [a]) (List.ofFn w) := by
          rw [Fintype.sum_prod_type]
          simp only [List.ofFn_cons, causalWordMultiplier]
        _ = ∑ a : Fin 2, factor u a *
            ∑ w : Fin n → Fin 2, causalWordMultiplier factor (u ++ [a]) (List.ofFn w) := by
          apply Finset.sum_congr rfl
          intro a _
          rw [Finset.mul_sum]
        _ = ∑ a : Fin 2, factor u a * (2 : ℝ)^n := by
          apply Finset.sum_congr rfl
          intro a _
          rw [ih]
        _ = _ := by rw [← Finset.sum_mul, hf, pow_succ, mul_comm]

/-- A uniform source assignment passed through a fresh causal reader
gives mean one to every fair continuation multiplier. -/
theorem freshQuery_multiplier_mean {I : Type*} [Fintype I]
    (read : List (Fin 2) → I) (n : ℕ)
    (hread : ∀ x : ℕ → Fin 2,
      Function.Injective (fun j : Fin n => read (prefixList x j.val)))
    (factor : List (Fin 2) → Fin 2 → ℝ)
    (hf : ∀ u, ∑ a : Fin 2, factor u a = 2) (u : List (Fin 2)) :
    (∑ ω : I → Fin 2, ((1 : ℝ) / 2 ^ Fintype.card I) *
      causalWordMultiplier factor u (freshQueryWord read ω n)) = 1 := by
  have hword (ω : I → Fin 2) :
      List.ofFn (freshQueryTuple read ω n) = freshQueryWord read ω n :=
    freshQueryTape_word read ω n
  have H := freshQueryTuple_mean read n hread
    (fun a => causalWordMultiplier factor u (List.ofFn a))
  simp only [hword, causalWordMultiplier_sum factor hf n u] at H
  rw [H]
  exact one_div_mul_cancel (pow_ne_zero n (by norm_num : (2 : ℝ) ≠ 0))

/-- Paying separately for each possible exit description controls
a nonnegative continuation test. The bound is on the joint mass of
the exit and source, not on the source conditional on that exit. -/
theorem exitPair_mean_bound {E B : Type*} [Fintype E] [Fintype B]
    (mass : E → B → ℝ) (μ : B → ℝ) (test : E → B → ℝ) (C : ℝ)
    (hjoint : ∀ e b, mass e b ≤ μ b)
    (htest : ∀ e b, 0 ≤ test e b)
    (hrow : ∀ e, (∑ b, μ b * test e b) ≤ C) :
    (∑ e, ∑ b, mass e b * test e b) ≤ (Fintype.card E : ℝ) * C := by
  calc
    _ ≤ ∑ e, ∑ b, μ b * test e b := by
      apply Finset.sum_le_sum
      intro e _
      apply Finset.sum_le_sum
      intro b _
      exact mul_le_mul_of_nonneg_right (hjoint e b) (htest e b)
    _ ≤ ∑ _e : E, C := Finset.sum_le_sum (fun e _ => hrow e)
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- A fair continuation tested only on valid outcomes has mean at
most one. Summing over finitely many possible exits incurs only
the number of exits, not the size of the source alphabet. -/
theorem exitPair_freshMultiplier_bound {E I : Type*} [Fintype E] [Fintype I]
    (n : ℕ) (read : E → List (Fin 2) → I)
    (hread : ∀ e x, Function.Injective
      (fun j : Fin n => read e (prefixList x j.val)))
    (factor : E → List (Fin 2) → Fin 2 → ℝ)
    (hfair : ∀ e u, ∑ a : Fin 2, factor e u a = 2)
    (hfactor : ∀ e u a, 0 ≤ factor e u a)
    (u : E → List (Fin 2)) (mass : E → (I → Fin 2) → ℝ)
    (hjoint : ∀ e ω, mass e ω ≤ (1 : ℝ) / 2 ^ Fintype.card I)
    (valid : E → (I → Fin 2) → Prop) :
    (∑ e, ∑ ω : I → Fin 2, mass e ω *
      (if valid e ω then causalWordMultiplier (factor e) (u e)
        (freshQueryWord (read e) ω n) else 0)) ≤ (Fintype.card E : ℝ) := by
  classical
  let test : E → (I → Fin 2) → ℝ := fun e ω =>
    if valid e ω then causalWordMultiplier (factor e) (u e)
      (freshQueryWord (read e) ω n) else 0
  have htest (e : E) (ω : I → Fin 2) : 0 ≤ test e ω := by
    unfold test
    split
    · exact causalWordMultiplier_nonneg (factor e) (hfactor e) _ _
    · exact le_rfl
  have hrow (e : E) :
      (∑ ω : I → Fin 2, ((1 : ℝ) / 2 ^ Fintype.card I) * test e ω) ≤ 1 := by
    calc
      _ ≤ ∑ ω : I → Fin 2, ((1 : ℝ) / 2 ^ Fintype.card I) *
          causalWordMultiplier (factor e) (u e) (freshQueryWord (read e) ω n) := by
        apply Finset.sum_le_sum
        intro ω _
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        unfold test
        split
        · exact le_rfl
        · exact causalWordMultiplier_nonneg (factor e) (hfactor e) _ _
      _ = 1 := freshQuery_multiplier_mean (read e) n (hread e)
        (factor e) (hfair e) (u e)
  have H := exitPair_mean_bound mass (fun _ => (1 : ℝ) / 2 ^ Fintype.card I)
    test 1 hjoint htest hrow
  simpa only [mul_one] using H

/-- The joint-mass argument transfers a uniform conditional
point or band bound, allowing a finite choice of entry state. -/
theorem exitPair_event_bound {E B : Type*} [Fintype E] [Fintype B]
    (mass : E → B → ℝ) (μ : B → ℝ) (event : E → B → Prop)
    (p : ℝ) (hjoint : ∀ e b, mass e b ≤ μ b)
    (hrow : ∀ e, (∑ b, if event e b then μ b else 0) ≤ p) :
    (∑ e, ∑ b, if event e b then mass e b else 0) ≤
      (Fintype.card E : ℝ) * p := by
  classical
  let test : E → B → ℝ := fun e b => if event e b then 1 else 0
  have H (e : E) (b : B) (z : ℝ) :
      z * test e b = if event e b then z else 0 := by
    unfold test
    split <;> simp
  have htest (e : E) (b : B) : 0 ≤ test e b := by
    unfold test
    split
    · exact zero_le_one
    · exact le_rfl
  have hr (e : E) : (∑ b, μ b * test e b) ≤ p := by
    simp_rw [H]
    exact hrow e
  have hb := exitPair_mean_bound mass μ test p hjoint htest hr
  simp_rw [H] at hb
  exact hb

/-- Finite Markov bound for a nonnegative test with a possibly
subprobability joint mass. -/
theorem exitPair_markov {E B : Type*} [Fintype E] [Fintype B]
    (mass test : E → B → ℝ) (T C : ℝ)
    (hmass : ∀ e b, 0 ≤ mass e b)
    (htest : ∀ e b, 0 ≤ test e b)
    (hT : 0 < T)
    (hmean : (∑ e, ∑ b, mass e b * test e b) ≤ C) :
    (∑ e, ∑ b, if T ≤ test e b then mass e b else 0) ≤ C / T := by
  classical
  apply (le_div_iff₀ hT).mpr
  calc
    _ = ∑ e, ∑ b, (if T ≤ test e b then mass e b else 0) * T := by
      simp only [Finset.sum_mul]
    _ ≤ ∑ e, ∑ b, mass e b * test e b := by
      apply Finset.sum_le_sum
      intro e _
      apply Finset.sum_le_sum
      intro b _
      by_cases h : T ≤ test e b
      · rw [if_pos h]
        exact mul_le_mul_of_nonneg_left h (hmass e b)
      · rw [if_neg h, zero_mul]
        exact mul_nonneg (hmass e b) (htest e b)
    _ ≤ C := hmean

end
end Agafonov.Algthermo

#print axioms Agafonov.Algthermo.causalWordMultiplier_nonneg
#print axioms Agafonov.Algthermo.causalWordMultiplier_sum
#print axioms Agafonov.Algthermo.freshQuery_multiplier_mean
#print axioms Agafonov.Algthermo.exitPair_mean_bound
#print axioms Agafonov.Algthermo.exitPair_freshMultiplier_bound
#print axioms Agafonov.Algthermo.exitPair_event_bound
#print axioms Agafonov.Algthermo.exitPair_markov
