module
public import Agafonov.MatrixNormality.PositiveEigenrow
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Tactic.Ring
@[expose] public section

/-!
# Modulus bound for complex eigenvalues of positive matrices

For a strictly positive real matrix, the eigenvalue belonging to its
positive left eigenrow bounds the modulus of every complex eigenvalue.
This is clause (1) of Lemma 35 of Bienvenu, Cifuentes, and Gimbert,
*Characterizing normality via automata and random matrix products*,
arXiv:2604.12457v1, pp. 32--33.

The proof obtains a positive right eigenvector from the transpose,
identifies its eigenvalue by a positive dot product, and pairs the
coordinatewise complex triangle inequality with that eigenvector.
-/

namespace Agafonov

open scoped BigOperators

/-- A positive matrix has a strictly positive right eigenvector. -/
private theorem positiveMatrix_exists_positive_right_eigenvector
    {m : ℕ} (hm : 0 < m)
    (A : Matrix (Fin m) (Fin m) ℝ)
    (hA : ∀ i j, 0 < A i j) :
    ∃ u : Fin m → ℝ, ∃ c' : ℝ,
      (∀ i, 0 < u i) ∧
        Matrix.mulVec A u = fun i => c' * u i := by
  have hAT : ∀ i j, 0 < A.transpose i j := by
    intro i j
    simpa using hA j i
  obtain ⟨u, c', hu, _huMass, _hc', huA, _hUnique⟩ :=
    positiveMatrix_unique_positive_eigenrow hm A.transpose hAT
  refine ⟨u, c', hu, ?_⟩
  simpa only [Matrix.vecMul_transpose] using huA

/-- Scaling either argument of a real dot product factors out of the sum. -/
private theorem positiveMatrix_dotProduct_smul_left
    {m : ℕ} (r : ℝ) (v w : Fin m → ℝ) :
    dotProduct (fun i => r * v i) w = r * dotProduct v w := by
  change (∑ i : Fin m, (r * v i) * w i) =
    r * (∑ i : Fin m, v i * w i)
  calc
    (∑ i : Fin m, (r * v i) * w i) =
        ∑ i : Fin m, r * (v i * w i) := by
      apply Finset.sum_congr rfl
      intro i _hi
      ring
    _ = r * (∑ i : Fin m, v i * w i) := by
      rw [Finset.mul_sum]

/-- Scaling the second argument of a real dot product factors out of the sum. -/
private theorem positiveMatrix_dotProduct_smul_right
    {m : ℕ} (r : ℝ) (v w : Fin m → ℝ) :
    dotProduct v (fun i => r * w i) = r * dotProduct v w := by
  change (∑ i : Fin m, v i * (r * w i)) =
    r * (∑ i : Fin m, v i * w i)
  calc
    (∑ i : Fin m, v i * (r * w i)) =
        ∑ i : Fin m, r * (v i * w i) := by
      apply Finset.sum_congr rfl
      intro i _hi
      ring
    _ = r * (∑ i : Fin m, v i * w i) := by
      rw [Finset.mul_sum]

/-- The dot product of two strictly positive finite vectors is positive. -/
private theorem positiveMatrix_dotProduct_pos
    {m : ℕ} (hm : 0 < m)
    (v w : Fin m → ℝ)
    (hv : ∀ i, 0 < v i) (hw : ∀ i, 0 < w i) :
    0 < dotProduct v w := by
  change 0 < ∑ i : Fin m, v i * w i
  rw [Finset.sum_pos_iff_of_nonneg]
  · exact ⟨⟨0, hm⟩, Finset.mem_univ _, mul_pos (hv _) (hw _)⟩
  · intro i _hi
    exact (mul_pos (hv i) (hw i)).le

/-- The positive left and right eigenvectors have the same eigenvalue. -/
private theorem positiveMatrix_right_eigenvalue_eq
    {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ)
    (hm : 0 < m)
    (x : Fin m → ℝ) (c : ℝ)
    (hx : ∀ i, 0 < x i)
    (hxA : Matrix.vecMul x A = fun i => c * x i)
    (u : Fin m → ℝ) (c' : ℝ)
    (hu : ∀ i, 0 < u i)
    (huA : Matrix.mulVec A u = fun i => c' * u i) :
    c' = c := by
  have hxu : 0 < dotProduct x u :=
    positiveMatrix_dotProduct_pos hm x u hx hu
  have hdot : dotProduct x (Matrix.mulVec A u) =
      dotProduct (Matrix.vecMul x A) u :=
    Matrix.dotProduct_mulVec x A u
  have hleft : dotProduct x (Matrix.mulVec A u) =
      c' * dotProduct x u := by
    rw [huA]
    exact positiveMatrix_dotProduct_smul_right c' x u
  have hright : dotProduct (Matrix.vecMul x A) u =
      c * dotProduct x u := by
    rw [hxA]
    exact positiveMatrix_dotProduct_smul_left c x u
  have hproduct : c' * dotProduct x u = c * dotProduct x u := by
    calc
      c' * dotProduct x u = dotProduct x (Matrix.mulVec A u) :=
        hleft.symm
      _ = dotProduct (Matrix.vecMul x A) u := hdot
      _ = c * dotProduct x u := hright
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact (ne_of_lt (mul_lt_mul_of_pos_right hlt hxu)) hproduct
  · exact (ne_of_lt (mul_lt_mul_of_pos_right hgt hxu)) hproduct.symm

/-- The complex eigen-equation gives a triangle bound in each coordinate. -/
private theorem positiveMatrix_complex_coordinate_bound
    {m : ℕ}
    (A : Matrix (Fin m) (Fin m) ℝ)
    (hA : ∀ i j, 0 < A i j)
    (μ : ℂ) (z : Fin m → ℂ)
    (hzA : Matrix.vecMul z
      (A.map (fun a : ℝ => (a : ℂ))) = fun i => μ * z i)
    (i : Fin m) :
    ‖μ‖ * ‖z i‖ ≤ ∑ j : Fin m, ‖z j‖ * A j i := by
  have hcoord := congrFun hzA i
  change (∑ j : Fin m, z j * (A j i : ℂ)) = μ * z i at hcoord
  calc
    ‖μ‖ * ‖z i‖ = ‖μ * z i‖ := by
      rw [Complex.norm_mul]
    _ = ‖∑ j : Fin m, z j * (A j i : ℂ)‖ := by
      rw [← hcoord]
    _ ≤ ∑ j : Fin m, ‖z j * (A j i : ℂ)‖ :=
      norm_sum_le (Finset.univ : Finset (Fin m)) _
    _ = ∑ j : Fin m, ‖z j‖ * A j i := by
      apply Finset.sum_congr rfl
      intro j _hj
      rw [Complex.norm_mul, Complex.norm_of_nonneg (hA j i).le]

/-- Pairing all coordinate bounds with a positive right eigenvector. -/
private theorem positiveMatrix_complex_pairing_bound
    {m : ℕ}
    (A : Matrix (Fin m) (Fin m) ℝ)
    (hA : ∀ i j, 0 < A i j)
    (μ : ℂ) (z : Fin m → ℂ)
    (hzA : Matrix.vecMul z
      (A.map (fun a : ℝ => (a : ℂ))) = fun i => μ * z i)
    (u : Fin m → ℝ) (hu : ∀ i, 0 < u i)
    (c' : ℝ)
    (huA : Matrix.mulVec A u = fun i => c' * u i) :
    ‖μ‖ * dotProduct (fun i => ‖z i‖) u ≤
      c' * dotProduct (fun i => ‖z i‖) u := by
  let a : Fin m → ℝ := fun i => ‖z i‖
  change ‖μ‖ * dotProduct a u ≤ c' * dotProduct a u
  have hterm (i : Fin m) :
      (‖μ‖ * a i) * u i ≤ (Matrix.vecMul a A i) * u i := by
    have hcoord := positiveMatrix_complex_coordinate_bound A hA μ z hzA i
    have hcoord' : ‖μ‖ * a i ≤ Matrix.vecMul a A i := by
      change ‖μ‖ * ‖z i‖ ≤ ∑ j : Fin m, ‖z j‖ * A j i
      exact hcoord
    exact mul_le_mul_of_nonneg_right hcoord' (hu i).le
  have hsum :
      (∑ i : Fin m, (‖μ‖ * a i) * u i) ≤
        ∑ i : Fin m, (Matrix.vecMul a A i) * u i := by
    apply Finset.sum_le_sum
    intro i _hi
    exact hterm i
  calc
    ‖μ‖ * dotProduct a u =
        ∑ i : Fin m, (‖μ‖ * a i) * u i := by
      symm
      exact positiveMatrix_dotProduct_smul_left ‖μ‖ a u
    _ ≤ ∑ i : Fin m, (Matrix.vecMul a A i) * u i := hsum
    _ = dotProduct (Matrix.vecMul a A) u := rfl
    _ = dotProduct a (Matrix.mulVec A u) :=
      (Matrix.dotProduct_mulVec a A u).symm
    _ = dotProduct a (fun i => c' * u i) := by
      rw [huA]
    _ = c' * dotProduct a u :=
      positiveMatrix_dotProduct_smul_right c' a u

/-- A nonzero complex vector has positive norm pairing with a positive vector. -/
private theorem positiveMatrix_complex_norm_pairing_pos
    {m : ℕ} (u : Fin m → ℝ) (hu : ∀ i, 0 < u i)
    (z : Fin m → ℂ) (hz : z ≠ 0) :
    0 < dotProduct (fun i => ‖z i‖) u := by
  classical
  have hsome : ∃ i, z i ≠ 0 := by
    by_contra hnone
    apply hz
    funext i
    by_contra hzi
    exact hnone ⟨i, hzi⟩
  obtain ⟨i, hzi⟩ := hsome
  have hnorm : ‖z i‖ ≠ 0 := by
    intro hzero
    exact hzi (Complex.norm_eq_zero_iff.mp hzero)
  have hai : 0 < ‖z i‖ :=
    lt_of_le_of_ne (Complex.norm_nonneg _) (Ne.symm hnorm)
  change 0 < ∑ j : Fin m, ‖z j‖ * u j
  rw [Finset.sum_pos_iff_of_nonneg]
  · exact ⟨i, Finset.mem_univ _, mul_pos hai (hu i)⟩
  · intro j _hj
    exact mul_nonneg (Complex.norm_nonneg _) (hu j).le

/-- Every complex eigenvalue of a strictly positive matrix is bounded in
modulus by the eigenvalue of its positive left eigenrow.

This is the modulus bound in clause (1) of Lemma 35 of Bienvenu, Cifuentes,
and Gimbert, arXiv:2604.12457v1, pp. 32--33; the uniqueness of the
maximal-modulus eigenvalue is `positiveMatrix_eigenvalue_norm_lt`. -/
theorem positiveMatrix_eigenvalue_norm_le
    {m : ℕ} (hm : 0 < m)
    (A : Matrix (Fin m) (Fin m) ℝ)
    (hA : ∀ i j, 0 < A i j)
    (x : Fin m → ℝ) (c : ℝ)
    (hx : ∀ i, 0 < x i)
    (hxA : Matrix.vecMul x A = fun i => c * x i)
    (μ : ℂ) (z : Fin m → ℂ) (hz : z ≠ 0)
    (hzA : Matrix.vecMul z
      (A.map (fun a : ℝ => (a : ℂ))) = fun i => μ * z i) :
    ‖μ‖ ≤ c := by
  obtain ⟨u, c', hu, huA⟩ :=
    positiveMatrix_exists_positive_right_eigenvector hm A hA
  have hceq :=
    positiveMatrix_right_eigenvalue_eq A hm x c hx hxA u c' hu huA
  have hpair :=
    positiveMatrix_complex_pairing_bound A hA μ z hzA u hu c' huA
  have hpos := positiveMatrix_complex_norm_pairing_pos u hu z hz
  have hbound :
      ‖μ‖ * dotProduct (fun i => ‖z i‖) u ≤
        c * dotProduct (fun i => ‖z i‖) u := by
    calc
      ‖μ‖ * dotProduct (fun i => ‖z i‖) u ≤
          c' * dotProduct (fun i => ‖z i‖) u := hpair
      _ = c * dotProduct (fun i => ‖z i‖) u := by
        rw [hceq]
  by_contra hnot
  have hlt : c < ‖μ‖ := lt_of_not_ge hnot
  exact (not_lt_of_ge hbound) (mul_lt_mul_of_pos_right hlt hpos)

end Agafonov
