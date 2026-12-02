import Agafonov.MatrixNormality.T36Poly
import Agafonov.MatrixNormality.T36ETRFold
import Agafonov.MatrixNormality.T36ETRPolynomials
import Agafonov.MatrixNormality.StableCapitalGeometry
import Agafonov.MatrixNormality.T36PolynomialConditions

/-!
# Existential-real formulas for pseudo-mixing eigenrows

This module encodes nonnegative coordinates, a prescribed positive
support, unit mass, a positive eigenvalue, and the left-eigenrow
equations using computable polynomial expression trees. The formulas
are the finite eigenrow part of Theorem 36 of Bienvenu, Cifuentes,
and Gimbert, arXiv:2604.12457v1, pp. 33--35.
-/

namespace Agafonov

open scoped BigOperators

private theorem t36AndFinRange_eval {n m : ℕ}
    (f : Fin m → T36ETRFormula n) (v : Fin n → ℝ) :
    T36ETREval (t36AndList ((List.finRange m).map f)) v ↔
      ∀ i, T36ETREval (f i) v := by
  rw [t36AndList_eval]
  constructor
  · intro hall i
    exact hall (f i) (List.mem_map.mpr ⟨i, by simp, rfl⟩)
  · intro hall φ hφ
    rcases List.mem_map.mp hφ with ⟨i, _hi, rfl⟩
    exact hall i

private theorem t36EqZeroXEval {n : ℕ} (v : Fin n → ℝ)
    (i : Fin n) :
    T36ETREval (.eqZero (T36Poly.var i)) v ↔ v i = 0 :=
  Iff.rfl

private theorem t36NegXPosEval {n : ℕ} (v : Fin n → ℝ)
    (i : Fin n) :
    T36ETREval (.ltZero (T36Poly.neg (T36Poly.var i))) v ↔
      0 < v i := by
  change (T36Poly.neg (T36Poly.var i)).eval v < 0 ↔ 0 < v i
  rw [T36Poly.eval_neg, T36Poly.eval_var]
  exact neg_lt_zero

/-- The nonnegative-row formula uses, at each coordinate, the
disjunction x_i = 0 or -x_i < 0. Thus it encodes 0 ≤ x_i;
the strict atom alone would encode 0 < x_i. This is the row cone
used in Theorem 36 of Bienvenu, Cifuentes, and Gimbert. -/
def t36NonnegRowFormula {q m : ℕ} :
    T36ETRFormula (T36MatrixEntryVars q m) :=
  t36AndList ((List.finRange m).map fun i =>
    T36ETRFormula.or
      (.eqZero (.var (t36EigenrowVar i)))
      (.ltZero (.neg (.var (t36EigenrowVar i)))))

/-- Evaluation of the nonnegative-row formula is exactly coordinatewise
nonnegativity, as used in Theorem 36 of Bienvenu, Cifuentes, and Gimbert. -/
theorem t36NonnegRowFormula_eval {q m : ℕ}
    (v : Fin (T36MatrixEntryVars q m) → ℝ) :
    T36ETREval (t36NonnegRowFormula (q := q) (m := m)) v ↔
      NonnegRow (fun i => v (t36EigenrowVar i)) := by
  change
    T36ETREval
      (t36AndList ((List.finRange m).map fun i =>
        T36ETRFormula.or
          (.eqZero (.var (t36EigenrowVar i)))
          (.ltZero (.neg (.var (t36EigenrowVar i)))))) v ↔
      NonnegRow (fun i => v (t36EigenrowVar i))
  rw [t36AndFinRange_eval]
  constructor
  · intro hall i
    have hi := hall i
    change
      T36ETREval (.eqZero (T36Poly.var (t36EigenrowVar i))) v ∨
      T36ETREval
        (.ltZero (T36Poly.neg (T36Poly.var (t36EigenrowVar i)))) v at hi
    rw [t36EqZeroXEval, t36NegXPosEval] at hi
    rcases hi with hz | hp
    · change 0 ≤ v (t36EigenrowVar i)
      rw [hz]
    · exact hp.le
  · intro h i
    change
      T36ETREval (.eqZero (T36Poly.var (t36EigenrowVar i))) v ∨
      T36ETREval
        (.ltZero (T36Poly.neg (T36Poly.var (t36EigenrowVar i)))) v
    rw [t36EqZeroXEval, t36NegXPosEval]
    rcases eq_or_lt_of_le (h i) with hz | hp
    · exact Or.inl hz.symm
    · exact Or.inr hp

/-- The support formula uses -x_i < 0 on F and x_i = 0
off F. Both clauses are necessary for HasPosSupport in
Proposition 27 and Theorem 36 of Bienvenu, Cifuentes, and Gimbert. -/
def t36PosSupportFormula {q m : ℕ}
    (F : Finset (Fin m)) :
    T36ETRFormula (T36MatrixEntryVars q m) :=
  t36AndList ((List.finRange m).map fun i =>
    if i ∈ F then
      T36ETRFormula.ltZero (.neg (.var (t36EigenrowVar i)))
    else
      T36ETRFormula.eqZero (.var (t36EigenrowVar i)))

/-- Evaluation of the support formula is exactly positivity on F and
vanishing outside F. -/
theorem t36PosSupportFormula_eval {q m : ℕ}
    (F : Finset (Fin m))
    (v : Fin (T36MatrixEntryVars q m) → ℝ) :
    T36ETREval (t36PosSupportFormula F) v ↔
      HasPosSupport F (fun i => v (t36EigenrowVar i)) := by
  change
    T36ETREval
      (t36AndList ((List.finRange m).map fun i =>
        if i ∈ F then
          T36ETRFormula.ltZero (.neg (.var (t36EigenrowVar i)))
        else
          T36ETRFormula.eqZero (.var (t36EigenrowVar i)))) v ↔
      HasPosSupport F (fun i => v (t36EigenrowVar i))
  rw [t36AndFinRange_eval]
  constructor
  · intro hall
    refine ⟨?_, ?_⟩
    · intro i hi
      have hAtom := hall i
      simp only [if_pos hi] at hAtom
      exact (t36NegXPosEval v (t36EigenrowVar i)).mp hAtom
    · intro i hi
      have hAtom := hall i
      simp only [if_neg hi] at hAtom
      exact (t36EqZeroXEval v (t36EigenrowVar i)).mp hAtom
  · rintro ⟨hpos, hzero⟩ i
    by_cases hi : i ∈ F
    · simp only [if_pos hi]
      exact (t36NegXPosEval v (t36EigenrowVar i)).mpr (hpos i hi)
    · simp only [if_neg hi]
      exact (t36EqZeroXEval v (t36EigenrowVar i)).mpr (hzero i hi)

/-- The unit-mass formula is the single equation t36MassPoly = 0,
as in the normalized eigenrow clause of Theorem 36. -/
def t36MassFormula {q m : ℕ} :
    T36ETRFormula (T36MatrixEntryVars q m) :=
  T36ETRFormula.eqZero t36MassPoly

/-- Evaluation of the mass formula is equivalent to unit total mass. -/
theorem t36MassFormula_eval {q m : ℕ}
    (v : Fin (T36MatrixEntryVars q m) → ℝ) :
    T36ETREval (t36MassFormula (q := q) (m := m)) v ↔
      RowMass (fun i => v (t36EigenrowVar i)) = 1 := by
  change (t36MassPoly :
    T36Poly (T36MatrixEntryVars q m)).eval v = 0 ↔ _
  rw [t36MassPoly_eval v (fun i => v (t36EigenrowVar i)) (fun _ => rfl)]
  exact sub_eq_zero

/-- The positive-eigenvalue formula is the strict atom -rho < 0,
as in the eigenrow system of Theorem 36. -/
def t36EigenvaluePosFormula {q m : ℕ} :
    T36ETRFormula (T36MatrixEntryVars q m) :=
  T36ETRFormula.ltZero (.neg (.var t36EigenvalueVar))

/-- Evaluation of the eigenvalue formula is equivalent to positivity. -/
theorem t36EigenvaluePosFormula_eval {q m : ℕ}
    (v : Fin (T36MatrixEntryVars q m) → ℝ) :
    T36ETREval (t36EigenvaluePosFormula (q := q) (m := m)) v ↔
      0 < v t36EigenvalueVar :=
  t36NegXPosEval v t36EigenvalueVar

private def t36EigenrowResidualFormula {q m : ℕ}
    (W : Matrix (Fin m) (Fin m)
      (T36Poly (T36MatrixEntryVars q m))) :
    T36ETRFormula (T36MatrixEntryVars q m) :=
  t36AndList ((List.finRange m).map fun j =>
    T36ETRFormula.eqZero (t36EigenrowResidualPoly W j))

private theorem t36EigenrowResidualFormula_eval {q m : ℕ}
    (C : AlgebraicMatrixFamilyCode q m) (w : List (Fin q))
    (v : Fin (T36MatrixEntryVars q m) → ℝ)
    (W : Matrix (Fin m) (Fin m)
      (T36Poly (T36MatrixEntryVars q m)))
    (hW : W.map (fun p => p.eval v) =
        wordMatrixList (decodeAlgebraicMatrixFamily C) w)
    (x : Fin m → ℝ) (hx : ∀ k, v (t36EigenrowVar k) = x k)
    (ρ : ℝ) (hρ : v t36EigenvalueVar = ρ) :
    T36ETREval (t36EigenrowResidualFormula W) v ↔
      ∀ j : Fin m,
        Matrix.vecMul x (wordMatrixList (decodeAlgebraicMatrixFamily C) w) j -
          ρ * x j = 0 := by
  change
    T36ETREval
      (t36AndList ((List.finRange m).map fun j =>
        T36ETRFormula.eqZero (t36EigenrowResidualPoly W j))) v ↔
      ∀ j : Fin m,
        Matrix.vecMul x (wordMatrixList (decodeAlgebraicMatrixFamily C) w) j -
          ρ * x j = 0
  rw [t36AndFinRange_eval]
  constructor
  · intro hall j
    have hj := hall j
    change (t36EigenrowResidualPoly W j).eval v = 0 at hj
    rw [t36EigenrowResidualPoly_eval C w v W hW x hx ρ hρ j] at hj
    exact hj
  · intro hall j
    change (t36EigenrowResidualPoly W j).eval v = 0
    rw [t36EigenrowResidualPoly_eval C w v W hW x hx ρ hρ j]
    exact hall j

private theorem t36AndFour_eval {n : ℕ}
    (φ ψ χ θ : T36ETRFormula n) (v : Fin n → ℝ) :
    T36ETREval (t36AndList [φ, ψ, χ, θ]) v ↔
      T36ETREval φ v ∧ T36ETREval ψ v ∧
        T36ETREval χ v ∧ T36ETREval θ v := by
  rw [t36AndList_eval]
  simp

/-- The conjunction of support, nonnegativity, unit mass, positive
eigenvalue, and all left-eigenrow residual equations. This is the
pseudo-mixing eigenrow formula in Theorem 36 of Bienvenu, Cifuentes,
and Gimbert. -/
def t36EigenrowFormula {q m : ℕ}
    (W : Matrix (Fin m) (Fin m)
      (T36Poly (T36MatrixEntryVars q m)))
    (F : Finset (Fin m)) :
    T36ETRFormula (T36MatrixEntryVars q m) :=
  T36ETRFormula.and
    (t36AndList
      [t36PosSupportFormula F, t36NonnegRowFormula,
        t36MassFormula, t36EigenvaluePosFormula])
    (t36EigenrowResidualFormula W)

/-- Under the word-matrix evaluation identity and the prescribed
eigenrow/eigenvalue coordinates, this formula is exactly
PseudoMixerEigenrowPolynomialConditions of Theorem 36. -/
theorem t36EigenrowFormula_eval {q m : ℕ}
    (C : AlgebraicMatrixFamilyCode q m) (w : List (Fin q))
    (W : Matrix (Fin m) (Fin m)
      (T36Poly (T36MatrixEntryVars q m)))
    (F : Finset (Fin m))
    (v : Fin (T36MatrixEntryVars q m) → ℝ)
    (x : Fin m → ℝ) (ρ : ℝ)
    (hW : W.map (fun p => p.eval v) =
        wordMatrixList (decodeAlgebraicMatrixFamily C) w)
    (hx : ∀ k, v (t36EigenrowVar k) = x k)
    (hρ : v t36EigenvalueVar = ρ) :
    T36ETREval (t36EigenrowFormula W F) v ↔
      PseudoMixerEigenrowPolynomialConditions
        (decodeAlgebraicMatrixFamily C) F w x ρ := by
  have hrow : (fun i => v (t36EigenrowVar i)) = x := by
    funext i
    exact hx i
  change
    T36ETREval
      (t36AndList
        [t36PosSupportFormula F, t36NonnegRowFormula,
          t36MassFormula, t36EigenvaluePosFormula]) v ∧
      T36ETREval (t36EigenrowResidualFormula W) v ↔ _
  rw [t36AndFour_eval, t36EigenrowResidualFormula_eval C w v W hW x hx ρ hρ]
  rw [t36PosSupportFormula_eval, t36NonnegRowFormula_eval,
    t36MassFormula_eval, t36EigenvaluePosFormula_eval, hrow]
  constructor
  · rintro ⟨⟨hSupport, _hNonneg, hMass, hRho⟩, hResidual⟩
    exact ⟨hSupport, hMass, hρ ▸ hRho, hResidual⟩
  · rintro ⟨hSupport, hMass, hRho, hResidual⟩
    have hNonneg : NonnegRow x := by
      intro i
      by_cases hi : i ∈ F
      · exact (hSupport.1 i hi).le
      · rw [hSupport.2 i hi]
    refine ⟨⟨hSupport, hNonneg, hMass, hρ ▸ hRho⟩, ?_⟩
    exact hResidual

end Agafonov

#print axioms Agafonov.t36NonnegRowFormula_eval
#print axioms Agafonov.t36PosSupportFormula_eval
#print axioms Agafonov.t36MassFormula_eval
#print axioms Agafonov.t36EigenvaluePosFormula_eval
#print axioms Agafonov.t36EigenrowFormula_eval
