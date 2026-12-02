import Agafonov.MatrixNormality.PositiveEigenrow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Spectral consequences of a positive eigenrow

This module proves the one-dimensionality of the real eigenspace
belonging to a positive eigenrow of a strictly positive matrix, and
the associated sign obstruction for other real eigenrows. These are
the real-eigenspace clauses of Bienvenu--Cifuentes--Gimbert,
Lemma 35 (pp. 32--33). The complex spectral-radius clause (every
complex eigenvalue has modulus at most the positive eigenvalue) is
`positiveMatrix_eigenvalue_norm_le` in `PositiveEigenvalueModulus`.
-/

namespace Agafonov

open scoped BigOperators

private theorem positiveRow_mass_pos {m : ℕ} (hm : 0 < m)
    (v : Fin m → ℝ) (hv : ∀ i, 0 < v i) :
    0 < RowMass v := by
  change 0 < ∑ i : Fin m, v i
  apply Finset.sum_pos
  · intro i _hi
    exact hv i
  · exact ⟨⟨0, hm⟩, Finset.mem_univ _⟩

private theorem positiveRow_mass_smul {m : ℕ}
    (a : ℝ) (v : Fin m → ℝ) :
    RowMass (a • v) = a * RowMass v := by
  simp [RowMass, Finset.mul_sum]

/-- Every real left eigenrow for the positive eigenvalue associated
with a strictly positive eigenrow is a scalar multiple of that row.
This is the one-dimensional eigenspace assertion in Lemma 35. -/
theorem positiveMatrix_eigenrow_eigenspace_rank_one
    {m : ℕ} (hm : 0 < m)
    (A : Matrix (Fin m) (Fin m) ℝ)
    (hA : ∀ i j, 0 < A i j)
    (x : Fin m → ℝ) (c : ℝ)
    (hx : ∀ i, 0 < x i)
    (hxA : Matrix.vecMul x A = fun i => c * x i)
    (y : Fin m → ℝ)
    (hyA : Matrix.vecMul y A = fun i => c * y i) :
    ∃ t : ℝ, y = fun i => t * x i := by
  classical
  obtain ⟨i₀, _hi₀, hmin⟩ :=
    Finset.exists_min_image Finset.univ (fun i : Fin m => y i / x i)
      ⟨⟨0, hm⟩, Finset.mem_univ _⟩
  let t : ℝ := y i₀ / x i₀
  let r : Fin m → ℝ := y - t • x
  have hrNonneg : ∀ i, 0 ≤ r i := by
    intro i
    have hratio := hmin i (Finset.mem_univ i)
    have hmul := (le_div_iff₀ (hx i)).mp hratio
    change 0 ≤ y i - t * x i
    dsimp [t]
    linarith
  have hrZeroAtMin : r i₀ = 0 := by
    dsimp [r, t]
    simp [ne_of_gt (hx i₀)]
  have hrEigen : Matrix.vecMul r A = fun i => c * r i := by
    change Matrix.vecMul (y - t • x) A = _
    rw [Matrix.sub_vecMul, Matrix.smul_vecMul, hyA, hxA]
    ext i
    simp only [r, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hsumZero : (∑ j : Fin m, r j * A j i₀) = 0 := by
    have h := congrFun hrEigen i₀
    change (∑ j : Fin m, r j * A j i₀) = c * r i₀ at h
    rw [hrZeroAtMin] at h
    simpa using h
  have hrAllZero : ∀ j, r j = 0 := by
    intro j
    have hterm :
        r j * A j i₀ ≤ 0 := by
      calc
        r j * A j i₀ ≤ ∑ k : Fin m, r k * A k i₀ :=
          Finset.single_le_sum
            (fun k _ => mul_nonneg (hrNonneg k) (hA k i₀).le)
            (Finset.mem_univ j)
        _ = 0 := hsumZero
    have hprod : r j * A j i₀ = 0 :=
      le_antisymm hterm (mul_nonneg (hrNonneg j) (hA j i₀).le)
    exact (mul_eq_zero.mp hprod).resolve_right (ne_of_gt (hA j i₀))
  refine ⟨t, ?_⟩
  funext i
  have h := hrAllZero i
  change y i - t * x i = 0 at h
  linarith

/-- A real eigenrow of a strictly positive matrix that is not
proportional to its positive eigenrow cannot be strictly positive.
Equivalently, at least one coordinate is nonpositive. This is the
sign consequence of the uniqueness clause in Lemma 35. -/
theorem positiveMatrix_eigenvector_not_positive
    {m : ℕ} (hm : 0 < m)
    (A : Matrix (Fin m) (Fin m) ℝ)
    (hA : ∀ i j, 0 < A i j)
    (x : Fin m → ℝ) (c : ℝ)
    (hx : ∀ i, 0 < x i)
    (hxA : Matrix.vecMul x A = fun i => c * x i)
    (y : Fin m → ℝ) (ν : ℝ)
    (hyA : Matrix.vecMul y A = fun i => ν * y i)
    (hNotMultiple : ¬ ∃ t : ℝ, y = fun i => t * x i) :
    ∃ i : Fin m, y i ≤ 0 := by
  by_contra h
  have hy : ∀ i, 0 < y i := by
    intro i
    exact lt_of_not_ge (fun hle => h ⟨i, hle⟩)
  have hc : 0 < c :=
    positiveMatrix_positive_eigenvalue hm A hA x hx c hxA
  let sx : ℝ := RowMass x
  let sy : ℝ := RowMass y
  have hsx : 0 < sx := positiveRow_mass_pos hm x hx
  have hsy : 0 < sy := positiveRow_mass_pos hm y hy
  let xn : Fin m → ℝ := sx⁻¹ • x
  let yn : Fin m → ℝ := sy⁻¹ • y
  have hxnPos : ∀ i, 0 < xn i := by
    intro i
    exact mul_pos (inv_pos.mpr hsx) (hx i)
  have hynPos : ∀ i, 0 < yn i := by
    intro i
    exact mul_pos (inv_pos.mpr hsy) (hy i)
  have hxnMass : RowMass xn = 1 := by
    change RowMass (sx⁻¹ • x) = 1
    rw [positiveRow_mass_smul]
    exact inv_mul_cancel₀ (ne_of_gt hsx)
  have hynMass : RowMass yn = 1 := by
    change RowMass (sy⁻¹ • y) = 1
    rw [positiveRow_mass_smul]
    exact inv_mul_cancel₀ (ne_of_gt hsy)
  have hxnEigen : Matrix.vecMul xn A = fun i => c * xn i := by
    change Matrix.vecMul (sx⁻¹ • x) A = _
    rw [Matrix.smul_vecMul, hxA]
    ext i
    simp only [xn, Pi.smul_apply, smul_eq_mul]
    ring
  have hynEigen : Matrix.vecMul yn A = fun i => ν * yn i := by
    change Matrix.vecMul (sy⁻¹ • y) A = _
    rw [Matrix.smul_vecMul, hyA]
    ext i
    simp only [yn, Pi.smul_apply, smul_eq_mul]
    ring
  have hnorm := positiveMatrix_normalized_eigenrow_unique
    hm A hA xn yn hxnPos hynPos hxnMass hynMass c ν hc hxnEigen hynEigen
  have hcross (i : Fin m) : sx * y i = sy * x i := by
    have hcoord := congrFun hnorm i
    change sy⁻¹ * y i = sx⁻¹ * x i at hcoord
    field_simp [ne_of_gt hsx, ne_of_gt hsy] at hcoord
    nlinarith
  apply hNotMultiple
  refine ⟨sy / sx, ?_⟩
  funext i
  have hcoord : y i = sy / sx * x i := by
    field_simp [ne_of_gt hsx]
    linarith [hcross i]
  exact hcoord

#print axioms Agafonov.positiveMatrix_eigenrow_eigenspace_rank_one
#print axioms Agafonov.positiveMatrix_eigenvector_not_positive

end Agafonov
