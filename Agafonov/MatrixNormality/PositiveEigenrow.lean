import Agafonov.MatrixNormality.ProjectiveConvergence
import Agafonov.MatrixNormality.StableCapitalGeometry

/-!
# Positive normalized eigenrows of strictly positive matrices

The positive-eigenvector uniqueness clause of Lemma 35 in
Bienvenu, Cifuentes, and Gimbert, *Characterizing normality via automata
and random matrix products*, arXiv:2604.12457v1, pp. 32–33.

The matrix has a strictly positive, normalized left eigenrow and every
other strictly positive, normalized left eigenrow agrees with it.
Existence is supplied by the geometric projective-convergence theorem.
Uniqueness follows from strict Hilbert-projective contraction and the
Hilbert-to-L1 estimate for unit-mass rows.  No algebraicity assumption
or spectral-radius statement is needed for this clause.
-/

namespace Agafonov

open scoped BigOperators

/-- A strictly positive square matrix pseudo-mixes the full index set.
This specializes the pseudo-mixing hypothesis of Proposition 26 to
the matrix appearing in Lemma 35. -/
theorem positiveMatrix_pseudoMixes {m : ℕ} (hm : 0 < m)
    (A : Matrix (Fin m) (Fin m) ℝ)
    (hA : ∀ i j, 0 < A i j) :
    PseudoMixes A (Finset.univ : Finset (Fin m)) := by
  constructor
  · intro j
    constructor
    · intro _h
      exact Finset.mem_univ j
    · intro _hj
      exact ⟨⟨0, hm⟩, Finset.mem_univ _, hA ⟨0, hm⟩ j⟩
  · intro i _hi
    left
    intro j
    constructor
    · intro _h
      exact Finset.mem_univ j
    · intro _hj
      exact hA i j

private theorem positiveMatrix_posSupport_univ {m : ℕ}
    (u : Fin m → ℝ) (hu : ∀ i, 0 < u i) :
    HasPosSupport (Finset.univ : Finset (Fin m)) u := by
  constructor
  · intro i _hi
    exact hu i
  · intro i hi
    exact False.elim (hi (Finset.mem_univ i))

/-- A positive left eigenrow of a strictly positive matrix has a
strictly positive eigenvalue. This is the positive-eigenvalue part of
the positive-direction clause of Lemma 35. -/
theorem positiveMatrix_positive_eigenvalue {m : ℕ} (hm : 0 < m)
    (A : Matrix (Fin m) (Fin m) ℝ)
    (hA : ∀ i j, 0 < A i j)
    (y : Fin m → ℝ) (hy : ∀ i, 0 < y i)
    (μ : ℝ) (hEigen : Matrix.vecMul y A = fun i => μ * y i) :
    0 < μ := by
  have hNonneg : ∀ i j, 0 ≤ A i j :=
    fun i j => (hA i j).le
  have hSupport :
      HasPosSupport (Finset.univ : Finset (Fin m)) y :=
    positiveMatrix_posSupport_univ y hy
  have hOutput :
      HasPosSupport (Finset.univ : Finset (Fin m))
        (Matrix.vecMul y A) :=
    pseudoMixes_vecMul_support A hNonneg Finset.univ
      (positiveMatrix_pseudoMixes hm A hA) y hSupport
  have hPos :
      0 < Matrix.vecMul y A (⟨0, hm⟩ : Fin m) :=
    hOutput.1 _ (Finset.mem_univ _)
  rw [congrFun hEigen (⟨0, hm⟩ : Fin m)] at hPos
  by_contra hNot
  have hμ : μ ≤ 0 := le_of_not_gt hNot
  have hMul : μ * y (⟨0, hm⟩ : Fin m) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg hμ (hy _).le
  exact (not_lt_of_ge hMul) hPos

/-- Any two positive unit-mass left eigenrows of a strictly positive
matrix coincide. This proves the direction-uniqueness part of
Bienvenu–Cifuentes–Gimbert, Lemma 35, using Proposition 26. -/
theorem positiveMatrix_normalized_eigenrow_unique
    {m : ℕ} (hm : 0 < m)
    (A : Matrix (Fin m) (Fin m) ℝ)
    (hA : ∀ i j, 0 < A i j)
    (x y : Fin m → ℝ)
    (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i)
    (hxMass : RowMass x = 1) (hyMass : RowMass y = 1)
    (c μ : ℝ) (hc : 0 < c)
    (hxEigen : Matrix.vecMul x A = fun i => c * x i)
    (hyEigen : Matrix.vecMul y A = fun i => μ * y i) :
    y = x := by
  classical
  let E : Finset (Fin m) := Finset.univ
  have hE : E.Nonempty :=
    ⟨⟨0, hm⟩, Finset.mem_univ _⟩
  have hNonneg : ∀ i j, 0 ≤ A i j :=
    fun i j => (hA i j).le
  have hMix : PseudoMixes A E :=
    positiveMatrix_pseudoMixes hm A hA
  have hxSupport : HasPosSupport E x :=
    positiveMatrix_posSupport_univ x hx
  have hySupport : HasPosSupport E y :=
    positiveMatrix_posSupport_univ y hy
  have hμ : 0 < μ :=
    positiveMatrix_positive_eigenvalue hm A hA y hy μ hyEigen
  obtain ⟨τ, _hτpos, hτlt, hContract⟩ :=
    pseudoMixes_contraction A hNonneg E hE hMix
  have hScale :
      HilbertDist E (Matrix.vecMul x A) (Matrix.vecMul y A) =
        HilbertDist E x y := by
    rw [hxEigen, hyEigen]
    exact hilbert_scale E x y hxSupport hySupport c μ hc hμ
  have hContracted :
      HilbertDist E x y ≤ τ * HilbertDist E x y := by
    calc
      HilbertDist E x y =
          HilbertDist E (Matrix.vecMul x A)
            (Matrix.vecMul y A) := hScale.symm
      _ ≤ τ * HilbertDist E x y :=
        hContract x y hxSupport hySupport
  have hDistZero : HilbertDist E x y = 0 := by
    apply le_antisymm ?_ (hilbert_nonneg E hE x y)
    by_contra hNot
    have hPos : 0 < HilbertDist E x y := lt_of_not_ge hNot
    have hStrict :
        τ * HilbertDist E x y < HilbertDist E x y := by
      simpa only [one_mul] using
        (mul_lt_mul_of_pos_right hτlt hPos)
    exact (not_lt_of_ge hContracted) hStrict
  have hxOne : (∑ i : Fin m, x i) = 1 := hxMass
  have hyOne : (∑ i : Fin m, y i) = 1 := hyMass
  have hSumZero : (∑ i : Fin m, |x i - y i|) = 0 := by
    have hBound :=
      hilbert_lone_le E hE x y hxSupport hySupport hxOne hyOne
    rw [hDistZero] at hBound
    exact le_antisymm hBound
      (Finset.sum_nonneg (fun i _ => abs_nonneg (x i - y i)))
  funext i
  have hCoord : |x i - y i| ≤ 0 := by
    calc
      |x i - y i| ≤ ∑ j : Fin m, |x j - y j| :=
        Finset.single_le_sum
          (fun j _ => abs_nonneg (x j - y j))
          (Finset.mem_univ i)
      _ = 0 := hSumZero
  have hAbs : |x i - y i| = 0 :=
    le_antisymm hCoord (abs_nonneg _)
  have hEq : x i - y i = 0 := abs_eq_zero.mp hAbs
  linarith

/-- The positive-eigenrow uniqueness clause of Lemma 35 of
Bienvenu–Cifuentes–Gimbert (arXiv:2604.12457v1, pp. 32–33).
The left eigenrow is positive, has total mass one, and is the
only such positive normalized eigenrow, regardless of the
eigenvalue proposed for another row. -/
theorem positiveMatrix_unique_positive_eigenrow
    {m : ℕ} (hm : 0 < m)
    (A : Matrix (Fin m) (Fin m) ℝ)
    (hA : ∀ i j, 0 < A i j) :
    ∃ x : Fin m → ℝ, ∃ c : ℝ,
      (∀ i, 0 < x i) ∧ RowMass x = 1 ∧ 0 < c ∧
      Matrix.vecMul x A = (fun i => c * x i) ∧
      ∀ (y : Fin m → ℝ) (μ : ℝ),
        (∀ i, 0 < y i) → RowMass y = 1 →
          Matrix.vecMul y A = (fun i => μ * y i) → y = x := by
  classical
  let E : Finset (Fin m) := Finset.univ
  have hE : E.Nonempty :=
    ⟨⟨0, hm⟩, Finset.mem_univ _⟩
  have hNonneg : ∀ i j, 0 ≤ A i j :=
    fun i j => (hA i j).le
  have hMix : PseudoMixes A E :=
    positiveMatrix_pseudoMixes hm A hA
  obtain ⟨x, hxSupport, hxUnit, ⟨c, hc, hxEigen⟩, _hRate⟩ :=
    pseudoMixes_geometric_convergence A hNonneg E hE hMix
  have hx : ∀ i, 0 < x i := by
    intro i
    exact hxSupport.1 i (Finset.mem_univ _)
  have hxMass : RowMass x = 1 := hxUnit
  refine ⟨x, c, hx, hxMass, hc, hxEigen, ?_⟩
  intro y μ hy hyMass hyEigen
  exact positiveMatrix_normalized_eigenrow_unique
    hm A hA x y hx hy hxMass hyMass c μ hc hxEigen hyEigen

end Agafonov

#print axioms Agafonov.positiveMatrix_pseudoMixes
#print axioms Agafonov.positiveMatrix_positive_eigenvalue
#print axioms Agafonov.positiveMatrix_normalized_eigenrow_unique
#print axioms Agafonov.positiveMatrix_unique_positive_eigenrow
