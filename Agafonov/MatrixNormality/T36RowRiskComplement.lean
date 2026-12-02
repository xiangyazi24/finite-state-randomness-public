import Agafonov.MatrixNormality.T36PolynomialConditions

/-!
# Complementarity of the fixed-row tests in Theorem 36

For a nonnegative superfair matrix family and a nonnegative starting row,
positive clipped Jensen risk occurs along some word exactly when the
all-word normalized zero-risk condition fails. The zero row and extinct
descendants are included: their risk is zero by definition.

The finite polynomial complement follows from the short-word defect
characterizations in Bienvenu--Cifuentes--Gimbert, Theorem 36.
-/

namespace Agafonov

open scoped BigOperators

/-- Nonnegative letter matrices preserve nonnegativity along a word. -/
private theorem t36Complement_wordRow_nonneg {q m : ℕ}
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (hM : ∀ a i j, 0 ≤ M a i j)
    (x : Fin m → ℝ) (hx : NonnegRow x)
    (w : List (Fin q)) :
    NonnegRow (Matrix.vecMul x (wordMatrixList M w)) := by
  intro j
  change 0 ≤ ∑ i : Fin m, x i * wordMatrixList M w i j
  exact Finset.sum_nonneg (fun i _ =>
    mul_nonneg (hx i) (wordMatrixList_nonneg M hM w i j))

/-- Positive risk of a reached nonnegative row requires positive mass. -/
private theorem t36Complement_posMass_of_posRisk {q m : ℕ}
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (hM : ∀ a i j, 0 ≤ M a i j)
    (x : Fin m → ℝ) (hx : NonnegRow x)
    (w : List (Fin q))
    (hrisk : 0 < wordRisk M (Matrix.vecMul x (wordMatrixList M w))) :
    0 < RowMass (Matrix.vecMul x (wordMatrixList M w)) := by
  let y : Fin m → ℝ := Matrix.vecMul x (wordMatrixList M w)
  have hy : NonnegRow y :=
    t36Complement_wordRow_nonneg M hM x hx w
  have hmassNonneg : 0 ≤ RowMass y := by
    change 0 ≤ ∑ i : Fin m, y i
    exact Finset.sum_nonneg (fun i _ => hy i)
  have hmassNe : RowMass y ≠ 0 := by
    intro hzero
    have hzeroRisk : wordRisk M y = 0 := by
      simp [wordRisk, hzero]
    change 0 < wordRisk M y at hrisk
    exact (ne_of_gt hrisk) hzeroRisk
  exact lt_of_le_of_ne hmassNonneg (Ne.symm hmassNe)

/-- Absence of positive risk gives zero normalized risk on every
positive-mass descendant, as in the Case 1/Case 2 split of Proposition 33. -/
private theorem t36Complement_caseTwo_of_not_caseOne {q m : ℕ}
    (hq : 0 < q)
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (hM : ∀ a i j, 0 ≤ M a i j)
    (hsf : SuperfairRows M)
    (x : Fin m → ℝ) (hx : NonnegRow x) :
    ¬ CaseOneRiskCondition M x → CaseTwoRiskCondition M x := by
  intro hnoCaseOne w hmass
  let y : Fin m → ℝ := Matrix.vecMul x (wordMatrixList M w)
  have hy : NonnegRow y :=
    t36Complement_wordRow_nonneg M hM x hx w
  have hriskNonneg : 0 ≤ wordRisk M y :=
    wordRisk_nonneg hq M hM hsf y hy
  have hriskNonpos : wordRisk M y ≤ 0 := by
    apply le_of_not_gt
    intro hpositive
    exact hnoCaseOne ⟨w, hpositive⟩
  have hriskZero : wordRisk M y = 0 :=
    le_antisymm hriskNonpos hriskNonneg
  change wordRisk M ((RowMass y)⁻¹ • y) = 0
  exact (wordRisk_smul hq M y (RowMass y)⁻¹
    (inv_pos.mpr hmass)).trans hriskZero

/-- At a fixed nonnegative row, Case 1 positive risk is precisely the
negation of Case 2 zero normalized risk. This is the fixed-row
dichotomy underlying Bienvenu--Cifuentes--Gimbert, Theorem 36. -/
theorem t36_caseOneRisk_iff_not_caseTwoRisk {q m : ℕ}
    (hq : 0 < q)
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (hM : ∀ a i j, 0 ≤ M a i j)
    (hsf : SuperfairRows M)
    (x : Fin m → ℝ) (hx : NonnegRow x) :
    CaseOneRiskCondition M x ↔ ¬ CaseTwoRiskCondition M x := by
  constructor
  · rintro ⟨w, hpositive⟩ hcaseTwo
    have hmass : 0 < RowMass (Matrix.vecMul x (wordMatrixList M w)) :=
      t36Complement_posMass_of_posRisk M hM x hx w hpositive
    have hzero := hcaseTwo w hmass
    rw [wordRisk_smul hq M
      (Matrix.vecMul x (wordMatrixList M w))
      (RowMass (Matrix.vecMul x (wordMatrixList M w)))⁻¹
      (inv_pos.mpr hmass)] at hzero
    exact (ne_of_gt hpositive) hzero
  · intro hnotTwo
    by_contra hnotOne
    exact hnotTwo
      (t36Complement_caseTwo_of_not_caseOne hq M hM hsf x hx hnotOne)

/-- The two finite defect tests are complementary at every nonnegative
row of a nonnegative superfair family. This is the polynomial
short-word formulation in Bienvenu--Cifuentes--Gimbert, Theorem 36. -/
theorem t36_caseOnePolynomial_iff_not_caseTwoPolynomial {q m : ℕ}
    (hq : 0 < q)
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (hM : ∀ a i j, 0 ≤ M a i j)
    (hsf : SuperfairRows M)
    (x : Fin m → ℝ) (hx : NonnegRow x) :
    CaseOnePolynomialConditions M x ↔
      ¬ CaseTwoPolynomialConditions M x := by
  have hOne :=
    caseOnePolynomialConditions_iff_positiveRisk hq M hM hsf x hx
  have hTwo :=
    caseTwoPolynomialConditions_iff_riskZero hq M hM hsf x hx
  have hComplement :=
    t36_caseOneRisk_iff_not_caseTwoRisk hq M hM hsf x hx
  constructor
  · intro hOnePoly hTwoPoly
    exact (hComplement.mp (hOne.mpr hOnePoly)) (hTwo.mpr hTwoPoly)
  · intro hNotTwoPoly
    exact hOne.mp (hComplement.mpr
      (fun hTwoRisk => hNotTwoPoly (hTwo.mp hTwoRisk)))

end Agafonov

#print axioms Agafonov.t36_caseOneRisk_iff_not_caseTwoRisk
#print axioms Agafonov.t36_caseOnePolynomial_iff_not_caseTwoPolynomial
