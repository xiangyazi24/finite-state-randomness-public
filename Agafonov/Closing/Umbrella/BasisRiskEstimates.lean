module
public import Agafonov.MatrixNormality.WordRiskCompensation
public import Agafonov.MatrixNormality.StableCapitalGeometry
public import Agafonov.MatrixNormality.UniformWordConcentration
public import Agafonov.NivenEquivalence
public import Agafonov.MatrixNormality.StableCapitalGrowth
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
@[expose] public section

/-!
# Risk estimates for basis rows

Bienvenu–Cifuentes–Gimbert, Proposition 29, Claim 4.
-/

namespace Agafonov
open Filter Topology
open scoped BigOperators Classical

private theorem caseOne_matrix_mass {m : ℕ}
    (W : Matrix (Fin m) (Fin m) ℝ)
    (v : Fin m → ℝ) :
    (∑ j : Fin m, Matrix.vecMul v W j) =
      ∑ i : Fin m, v i * ∑ j : Fin m, W i j := by
  simp only [Matrix.vecMul, dotProduct]
  rw [Finset.sum_comm]
  simp only [Finset.mul_sum]
private theorem caseOne_basis_controls_row {m : ℕ}
    (W : Matrix (Fin m) (Fin m) ℝ)
    (c : ℝ) (h : ∀ i : Fin m, (∑ j : Fin m, W i j) ≤ c)
    (v : Fin m → ℝ) (hv : ∀ i, 0 ≤ v i) :
    (∑ j : Fin m, Matrix.vecMul v W j) ≤ c * ∑ i : Fin m, v i := by
  rw [caseOne_matrix_mass]
  calc
    (∑ i : Fin m, v i * ∑ j : Fin m, W i j) ≤
        ∑ i : Fin m, v i * c := by
      apply Finset.sum_le_sum
      intro i _
      exact mul_le_mul_of_nonneg_left (h i) (hv i)
    _ = c * ∑ i : Fin m, v i := by
      rw [← Finset.sum_mul]
      ring
/-- Claim 4 with the necessary positive-alphabet hypothesis.
No sign assumption on matrix entries or the threshold is needed
for the basis-to-row linearity argument. -/
theorem caseOne_all_rows_of_basis_pos {q m : ℕ}
    (hq : 0 < q)
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (_hM : ∀ a i j, 0 ≤ M a i j)
    (N : ℕ) (c p : ℝ) (_hc : 0 ≤ c)
    (h : ∀ i : Fin m,
      1 - p ≤ wordProb N
        (fun w : Fin N → Fin q => ∑ j, wordMatrix M w i j ≤ c)) :
    1 - (m : ℝ) * p ≤ wordProb N (fun w : Fin N → Fin q =>
      ∀ v : Fin m → ℝ, (∀ i, 0 ≤ v i) →
        ∑ j, Matrix.vecMul v (wordMatrix M w) j ≤ c * ∑ i, v i) := by
  classical
  let U : Finset (Fin N → Fin q) := Finset.univ
  let P : Fin m → (Fin N → Fin q) → Prop :=
    fun i w => (∑ j : Fin m, wordMatrix M w i j) ≤ c
  let G : Finset (Fin N → Fin q) := U.filter (fun w => ∀ i, P i w)
  let D : Finset (Fin N → Fin q) := U.filter (fun w => ¬ ∀ i, P i w)
  let Bad : Fin m → Finset (Fin N → Fin q) :=
    fun i => U.filter (fun w => ¬ P i w)
  have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hden : (0 : ℝ) < (q : ℝ) ^ N := pow_pos hqR _
  have hcardU : U.card = q ^ N := by simp [U]
  have hsplit (i : Fin m) :
      (U.filter (P i)).card + (Bad i).card = q ^ N := by
    simpa only [Bad, hcardU] using
      (Finset.card_filter_add_card_filter_not (s := U) (P i))
  have hbad (i : Fin m) :
      ((Bad i).card : ℝ) ≤ p * (q : ℝ) ^ N := by
    have hi : 1 - p ≤
        (((U.filter (P i)).card : ℝ) / (q : ℝ) ^ N) := by
      simpa only [wordProb, U, P] using h i
    have hbound :
        (1 - p) * (q : ℝ) ^ N ≤ ((U.filter (P i)).card : ℝ) :=
      (le_div_iff₀ hden).mp hi
    have hcast :
        ((U.filter (P i)).card : ℝ) + ((Bad i).card : ℝ) =
          (q : ℝ) ^ N := by
      exact_mod_cast hsplit i
    nlinarith
  have hcover :
      D ⊆ Finset.univ.biUnion (fun i : Fin m => Bad i) := by
    intro w hw
    have hnot : ¬ ∀ i : Fin m, P i w :=
      (Finset.mem_filter.mp hw).2
    push Not at hnot
    obtain ⟨i, hi⟩ := hnot
    apply Finset.mem_biUnion.mpr
    exact ⟨i, Finset.mem_univ i,
      Finset.mem_filter.mpr
        ⟨(Finset.mem_filter.mp hw).1, hi⟩⟩
  have hD :
      (D.card : ℝ) ≤ (m : ℝ) * p * (q : ℝ) ^ N := by
    have hNat : D.card ≤ ∑ i : Fin m, (Bad i).card :=
      (Finset.card_le_card hcover).trans Finset.card_biUnion_le
    have hReal : (D.card : ℝ) ≤ ∑ i : Fin m, ((Bad i).card : ℝ) := by
      exact_mod_cast hNat
    calc
      (D.card : ℝ) ≤ ∑ i : Fin m, ((Bad i).card : ℝ) := hReal
      _ ≤ ∑ _i : Fin m, (p * (q : ℝ) ^ N) :=
        Finset.sum_le_sum (fun i _ => hbad i)
      _ = (m : ℝ) * p * (q : ℝ) ^ N := by
        simp [nsmul_eq_mul]
        ring
  have hcount : G.card + D.card = q ^ N := by
    simpa only [G, D, hcardU] using
      (Finset.card_filter_add_card_filter_not (s := U) (fun w => ∀ i, P i w))
  have hG :
      (1 - (m : ℝ) * p) * (q : ℝ) ^ N ≤ (G.card : ℝ) := by
    have hcast : (G.card : ℝ) + (D.card : ℝ) = (q : ℝ) ^ N := by
      exact_mod_cast hcount
    nlinarith [hD]
  have hsubset :
      G ⊆ U.filter (fun w =>
        ∀ v : Fin m → ℝ, (∀ i, 0 ≤ v i) →
          (∑ j, Matrix.vecMul v (wordMatrix M w) j) ≤
            c * ∑ i, v i) := by
    intro w hw
    have hb := (Finset.mem_filter.mp hw).2
    apply Finset.mem_filter.mpr
    exact ⟨(Finset.mem_filter.mp hw).1,
      fun v hv => caseOne_basis_controls_row (wordMatrix M w)
        c (fun i => hb i) v hv⟩
  have hsubsetCard :
      (G.card : ℝ) ≤
        ((U.filter (fun w =>
          ∀ v : Fin m → ℝ, (∀ i, 0 ≤ v i) →
            (∑ j, Matrix.vecMul v (wordMatrix M w) j) ≤
              c * ∑ i, v i)).card : ℝ) := by
    exact_mod_cast Finset.card_le_card hsubset
  change (1 - (m : ℝ) * p) ≤
    ((U.filter (fun w =>
      ∀ v : Fin m → ℝ, (∀ i, 0 ≤ v i) →
        ∑ j, Matrix.vecMul v (wordMatrix M w) j ≤ c * ∑ i, v i)).card : ℝ) /
        (q : ℝ) ^ N
  exact (le_div_iff₀ hden).mpr (hG.trans hsubsetCard)
/-- Claim 4 with the positive-alphabet hypothesis, in the named
basis-to-all-rows interface. Bienvenu–Cifuentes–Gimbert, Claim 4. -/
theorem caseOne_all_rows_of_basis {q m : ℕ}
    (hq : 0 < q)
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (hM : ∀ a i j, 0 ≤ M a i j)
    (N : ℕ) (c p : ℝ) (hc : 0 ≤ c)
    (h : ∀ i : Fin m,
      1 - p ≤ wordProb N
        (fun w : Fin N → Fin q => ∑ j, wordMatrix M w i j ≤ c)) :
    1 - (m : ℝ) * p ≤ wordProb N (fun w : Fin N → Fin q =>
      ∀ v : Fin m → ℝ, (∀ i, 0 ≤ v i) →
        ∑ j, Matrix.vecMul v (wordMatrix M w) j ≤ c * ∑ i, v i) :=
  caseOne_all_rows_of_basis_pos hq M hM N c p hc h

end Agafonov
