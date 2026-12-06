module
public import Agafonov.Algthermo.StorageGibbs.EmissionMass
@[expose] public section

/-!
# Finite hidden Markov marginals

Summing all labelled products of a fixed length gives a power of
the total transition matrix. These identities give the consistent
word marginals in *Gibbs-generic likelihood ratios*, §2.
-/

namespace Agafonov.Algthermo.StorageGibbs

open Algthermo
open scoped BigOperators Matrix

noncomputable section

/-- The hidden transition matrix after forgetting the emitted letter. -/
def hiddenTransition {b d : ℕ} (M : Fin b → Matrix (Fin d) (Fin d) ℝ) :
    Matrix (Fin d) (Fin d) ℝ := ∑ a, M a

/-- The nonnegative emissions with unit row mass give a stochastic hidden transition. -/
theorem hiddenTransition_rowStochastic {b d : ℕ}
    (M : Fin b → Matrix (Fin d) (Fin d) ℝ) (hm : ∀ a i j, 0 ≤ M a i j)
    (hs : ∀ i, (∑ a, ∑ j, M a i j) = 1) : hiddenTransition M ∈ Matrix.rowStochastic ℝ (Fin d) := by
  rw [Matrix.mem_rowStochastic_iff_sum]
  constructor
  · intro i j
    simp only [hiddenTransition, Matrix.sum_apply]
    exact Finset.sum_nonneg fun a _ => hm a i j
  · intro i
    simp only [hiddenTransition, Matrix.sum_apply]
    rw [Finset.sum_comm]
    exact hs i

/-- Marginalizing over words of length n amounts to taking n hidden steps. -/
theorem emissionProduct_sum_eq_pow {b d : ℕ}
    (M : Fin b → Matrix (Fin d) (Fin d) ℝ) (n : ℕ) :
    (∑ w : Fin n → Fin b, emissionProduct M (List.ofFn w)) = hiddenTransition M ^ n := by
  classical
  induction n with
  | zero => simp [emissionProduct, List.ofFn_zero]
  | succ n ih =>
      let e := Fin.consEquiv (fun _ : Fin (n+1) => Fin b)
      calc
        _ = ∑ z : Fin b × (Fin n → Fin b), emissionProduct M (List.ofFn (e z)) :=
          (Fintype.sum_equiv e (fun z => emissionProduct M (List.ofFn (e z)))
            (fun w => emissionProduct M (List.ofFn w)) (fun _ => rfl)).symm
        _ = ∑ a : Fin b, M a *
            (∑ w : Fin n → Fin b, emissionProduct M (List.ofFn w)) := by
          rw [Fintype.sum_prod_type]
          simp only [e, Fin.consEquiv, Equiv.coe_fn_mk, List.ofFn_succ, Fin.cons_zero, Fin.cons_succ]
          simp only [emissionProduct, List.map_cons, List.prod_cons, Finset.mul_sum]
        _ = _ := by rw [ih, ← Finset.sum_mul, ← hiddenTransition, pow_succ']

/-- The likelihood from a single specified initial hidden state. -/
def stateEmissionMass {b d : ℕ} (M : Fin b → Matrix (Fin d) (Fin d) ℝ)
    (i : Fin d) (w : List (Fin b)) : ℝ := ∑ j, emissionProduct M w i j

/-- Appending all suffixes of a fixed length preserves the state likelihood. -/
theorem stateEmissionMass_sum_suffix {b d : ℕ}
    (M : Fin b → Matrix (Fin d) (Fin d) ℝ)
    (hP : hiddenTransition M ∈ Matrix.rowStochastic ℝ (Fin d))
    (i : Fin d) (u : List (Fin b)) (k : ℕ) :
    (∑ v : Fin k → Fin b, stateEmissionMass M i (u++List.ofFn v)) = stateEmissionMass M i u := by
  have hrow (q : Fin d) : ∑ j, (hiddenTransition M ^ k) q j = 1 :=
    Matrix.sum_row_of_mem_rowStochastic ((Matrix.rowStochastic ℝ (Fin d)).pow_mem hP k) q
  simp only [stateEmissionMass, emissionProduct_append, Matrix.mul_apply]
  calc
    _ = ∑ q, emissionProduct M u i q *
        (∑ j, (∑ v : Fin k → Fin b, emissionProduct M (List.ofFn v)) q j) := by
      simp only [Matrix.sum_apply, Finset.mul_sum]
      calc
        _ = ∑ v : Fin k → Fin b, ∑ q, ∑ j,
              emissionProduct M u i q * emissionProduct M (List.ofFn v) q j := by
          apply Finset.sum_congr rfl
          intro v _
          rw [Finset.sum_comm]
        _ = ∑ q, ∑ v : Fin k → Fin b, ∑ j,
              emissionProduct M u i q * emissionProduct M (List.ofFn v) q j := Finset.sum_comm
        _ = _ := by
          apply Finset.sum_congr rfl
          intro q _
          rw [Finset.sum_comm]
    _ = _ := by simp only [emissionProduct_sum_eq_pow, hrow, mul_one]

/-- A consistent state law mixed with a fixed initial row stays consistent. -/
theorem emissionMass_sum_suffix {b d : ℕ} (M : Fin b → Matrix (Fin d) (Fin d) ℝ)
    (hP : hiddenTransition M ∈ Matrix.rowStochastic ℝ (Fin d)) (π : Fin d → ℝ)
    (u : List (Fin b)) (k : ℕ) :
    (∑ v : Fin k → Fin b, emissionMass M π (u++List.ofFn v)) = emissionMass M π u := by
  simp only [emissionMass, ← Finset.mul_sum]
  change (∑ v : Fin k → Fin b, ∑ i, π i * stateEmissionMass M i (u++List.ofFn v)) =
    ∑ i, π i * stateEmissionMass M i u
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, stateEmissionMass_sum_suffix M hP]

end

end Agafonov.Algthermo.StorageGibbs
