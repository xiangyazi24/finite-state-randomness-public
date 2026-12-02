import Agafonov.MatrixNormality.T36PolynomialConditions
import Agafonov.MatrixNormality.ProjectiveConvergence
import Agafonov.MatrixNormality.ProjectiveMixing
import Agafonov.MatrixNormality.HilbertProjectiveMetric

/-!
# The supported pseudo-mixing eigenrow and its geometric rate

Theorem 36 and Lemma 35 of Bienvenu, Cifuentes, and Gimbert
(arXiv:2604.12457v1) characterize a distinguished positive
eigenrow by polynomial conditions. Proposition 27 supplies a
uniform geometric Hilbert-distance estimate for one such row.

On a fixed nonempty pseudo-mixed support, strict projective
contraction makes the positive unit-mass eigenrow unique. This
identifies the row obtained by Proposition 27 with any row
satisfying the polynomial eigenrow conditions.
-/

namespace Agafonov

open scoped BigOperators

/-- A pseudo-mixing list word has a pseudo-mixing matrix product,
using the tuple/list correspondence of Theorem 36 and Proposition 27
of Bienvenu, Cifuentes, and Gimbert (arXiv:2604.12457v1). -/
theorem t36_listPseudoMixes_wordMatrix {q m : ℕ}
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (hM : ∀ a i j, 0 ≤ M a i j)
    (F : Finset (Fin m)) (w : List (Fin q))
    (hpseudo : ListPseudoMixes M F w) :
    PseudoMixes (wordMatrixList M w) F := by
  have hTuple : WordPseudoMixes M F w.get :=
    (wordPseudoMixes_iff_list M hM F w.get).2
      (by simpa only [List.ofFn_get] using hpseudo)
  change PseudoMixes (wordMatrix M w.get) F at hTuple
  rw [wordMatrix_eq_wordMatrixList, List.ofFn_get] at hTuple
  exact hTuple

/-- Any two supported positive unit-mass left eigenrows of the same
pseudo-mixing matrix coincide. Positive eigenvalues allow projective
scale invariance, strict contraction forces zero Hilbert distance,
and the unit-mass version of Lemma 11 gives equality of coordinates.
This is the support-general uniqueness fact needed by Lemma 35 and
Theorem 36 of Bienvenu, Cifuentes, and Gimbert
(arXiv:2604.12457v1). -/
theorem t36_pseudoMixes_normalized_eigenrow_unique {m : ℕ}
    (W : Matrix (Fin m) (Fin m) ℝ)
    (hW : ∀ i j, 0 ≤ W i j)
    (F : Finset (Fin m)) (hF : F.Nonempty)
    (hmix : PseudoMixes W F)
    (x y : Fin m → ℝ)
    (hx : HasPosSupport F x) (hy : HasPosSupport F y)
    (hxMass : RowMass x = 1) (hyMass : RowMass y = 1)
    (ρ σ : ℝ) (hρ : 0 < ρ) (hσ : 0 < σ)
    (hxEigen : Matrix.vecMul x W = fun j => ρ * x j)
    (hyEigen : Matrix.vecMul y W = fun j => σ * y j) :
    x = y := by
  obtain ⟨τ, _hτpos, hτlt, hContract⟩ :=
    pseudoMixes_contraction W hW F hF hmix
  have hScale :
      HilbertDist F (Matrix.vecMul x W) (Matrix.vecMul y W) =
        HilbertDist F x y := by
    rw [hxEigen, hyEigen]
    exact hilbert_scale F x y hx hy ρ σ hρ hσ
  have hContracted :
      HilbertDist F x y ≤ τ * HilbertDist F x y := by
    calc
      HilbertDist F x y =
          HilbertDist F (Matrix.vecMul x W)
            (Matrix.vecMul y W) := hScale.symm
      _ ≤ τ * HilbertDist F x y :=
        hContract x y hx hy
  have hDistZero : HilbertDist F x y = 0 := by
    apply le_antisymm ?_ (hilbert_nonneg F hF x y)
    by_contra hNot
    have hPos : 0 < HilbertDist F x y := lt_of_not_ge hNot
    have hStrict :
        τ * HilbertDist F x y < HilbertDist F x y := by
      simpa only [one_mul] using
        (mul_lt_mul_of_pos_right hτlt hPos)
    exact (not_lt_of_ge hContracted) hStrict
  have hxOne : (∑ i : Fin m, x i) = 1 := hxMass
  have hyOne : (∑ i : Fin m, y i) = 1 := hyMass
  have hSumZero : (∑ i : Fin m, |x i - y i|) = 0 := by
    have hBound :=
      hilbert_lone_le F hF x y hx hy hxOne hyOne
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
  exact sub_eq_zero.mp (abs_eq_zero.mp hAbs)

/-- Every normalized supported eigenrow satisfying the polynomial
system for one pseudo-mixing word is the direction of the uniform
geometric estimate of Proposition 27. The support, unit-mass,
positive-eigenvalue, and coordinatewise eigenrow-equation conjuncts
of the polynomial conditions are all used. Coordinatewise
nonnegativity follows from supported positivity and is not an
additional conjunct. This is the analytic eigenrow input of
Theorem 36 of Bienvenu, Cifuentes, and Gimbert
(arXiv:2604.12457v1). -/
theorem t36_eigenrow_geometric_rate {q m : ℕ}
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (hM : ∀ a i j, 0 ≤ M a i j)
    (F : Finset (Fin m)) (hF : F.Nonempty)
    (w : List (Fin q)) (hpseudo : ListPseudoMixes M F w)
    (x : Fin m → ℝ) (ρ : ℝ)
    (hEigen : PseudoMixerEigenrowPolynomialConditions M F w x ρ) :
    ∃ c τ : ℝ, 0 < c ∧ 0 < τ ∧ τ < 1 ∧
      ∀ u : Fin m → ℝ, HasPosSupport F u →
        ∀ k : ℕ, 1 ≤ k →
          HilbertDist F
            (Matrix.vecMul u ((wordMatrixList M w) ^ k)) x ≤
              c * τ ^ k := by
  have hW : ∀ i j, 0 ≤ wordMatrixList M w i j := by
    intro i j
    exact wordMatrixList_nonneg M hM w i j
  have hmix : PseudoMixes (wordMatrixList M w) F :=
    t36_listPseudoMixes_wordMatrix M hM F w hpseudo
  rcases hEigen with ⟨hx, hxMass, hρ, hxEigenEqs⟩
  have hxEq : Matrix.vecMul x (wordMatrixList M w) =
      fun j => ρ * x j := by
    funext j
    exact sub_eq_zero.mp (hxEigenEqs j)
  obtain ⟨y, hy, hyMass, ⟨σ, hσ, hyEq⟩,
      c, τ, hc, hτpos, hτlt, hRate⟩ :=
    pseudoMixes_geometric_convergence
      (wordMatrixList M w) hW F hF hmix
  have hxy : x = y :=
    t36_pseudoMixes_normalized_eigenrow_unique
      (wordMatrixList M w) hW F hF hmix
      x y hx hy hxMass hyMass ρ σ hρ hσ hxEq hyEq
  refine ⟨c, τ, hc, hτpos, hτlt, ?_⟩
  intro u hu k hk
  rw [hxy]
  exact hRate u hu k hk

end Agafonov

#print axioms Agafonov.t36_listPseudoMixes_wordMatrix
#print axioms Agafonov.t36_pseudoMixes_normalized_eigenrow_unique
#print axioms Agafonov.t36_eigenrow_geometric_rate
