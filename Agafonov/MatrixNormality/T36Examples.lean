import Agafonov.MatrixNormality.T36PolynomialConditions
import Agafonov.MatrixNormality.T36FiniteDecisionSpec
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Small witnesses for the finite cases

Concrete rational matrix families illustrate the Case 0 support test
and the Case 1 and Case 2 defect conditions in Theorem 36 of
Bienvenu, Cifuentes, and Gimbert, arXiv:2604.12457v1, pp. 33--35.
The same two-state family admits Case 1 and Case 2 witnesses at
different rows, illustrating that the cases need not be exclusive.
-/

namespace Agafonov

open scoped BigOperators

/-- A one-state family whose two letters both annihilate the state.
It is the smallest support-automaton example for Case 0. -/
def t36CaseZeroExample : Fin 2 → Matrix (Fin 1) (Fin 1) ℝ :=
  fun _ => 0

/-- The one-state annihilating family has nonnegative entries. -/
theorem t36CaseZeroExample_nonneg :
    ∀ a i j, 0 ≤ t36CaseZeroExample a i j := by
  intro a i j
  simp [t36CaseZeroExample]

/-- The one-state annihilating family is superfair. -/
theorem t36CaseZeroExample_superfair :
    SuperfairRows t36CaseZeroExample := by
  intro v hv
  have hmass : 0 ≤ RowMass v := by
    unfold RowMass
    exact Finset.sum_nonneg (fun i _ => hv i)
  simpa [t36CaseZeroExample, RowMass] using
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hmass)

/-- The one-state annihilating family satisfies Case 0.
The singleton support reaches the empty support, and the empty support
cannot reach back; hence no nonempty reachable state is closed.
This is the Case 0 condition of Theorem 36, pp. 33:24--30. -/
theorem t36CaseZeroExample_caseZero :
    CaseZero t36CaseZeroExample := by
  classical
  intro _i E _hreach hclosed
  by_cases hE : E = ∅
  · exact hE
  have hmem : (0 : Fin 1) ∈ E := by
    obtain ⟨j, hj⟩ := Finset.nonempty_iff_ne_empty.mpr hE
    have hj0 : j = 0 := Fin.ext (by omega)
    simpa [hj0] using hj
  have hEeq : E = ({0} : Finset (Fin 1)) := by
    apply Finset.ext
    intro j
    have hj0 : j = 0 := Fin.ext (by omega)
    subst j
    simp [hmem]
  subst E
  have htoEmpty :
      (supportSelector t36CaseZeroExample).Reaches
        ({0} : Finset (Fin 1)) ∅ := by
    refine ⟨[0], ?_⟩
    change (supportSelector t36CaseZeroExample).step {0} 0 = ∅
    simp [supportSelector, t36CaseZeroExample]
  have hback := hclosed ∅ htoEmpty
  have hnoBack :
      ¬ (supportSelector t36CaseZeroExample).Reaches
        ∅ ({0} : Finset (Fin 1)) := by
    rintro ⟨w, hw⟩
    have hrun :
        (supportSelector t36CaseZeroExample).run ∅ w = ∅ := by
      induction w with
      | nil => rfl
      | cons a w ih =>
          change (supportSelector t36CaseZeroExample).run
            ((supportSelector t36CaseZeroExample).step ∅ a) w = ∅
          rw [show (supportSelector t36CaseZeroExample).step ∅ a = ∅ by
            simp [supportSelector, t36CaseZeroExample]]
          exact ih hw
    rw [hrun] at hw
    simp at hw
  exact False.elim (hnoBack hback)

/-- The two-state family has letter matrices diag(2,1) and diag(0,1).
All entries are rational and nonnegative. -/
def t36ExampleFamily : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ :=
  fun a => Matrix.diagonal
    (fun i => if i = 0 then if a = 0 then 2 else 0 else 1)

/-- The first row witnesses positive risk; it is the vector (1,0). -/
def t36CaseOneRow : Fin 2 → ℝ :=
  Pi.single (0 : Fin 2) 1

/-- The second row is invariant under both letters; it is the vector (0,1). -/
def t36CaseTwoRow : Fin 2 → ℝ :=
  Pi.single (1 : Fin 2) 1

/-- The two-state example has nonnegative entries. -/
theorem t36ExampleFamily_nonneg :
    ∀ a i j, 0 ≤ t36ExampleFamily a i j := by
  intro a i j
  fin_cases a <;> fin_cases i <;> fin_cases j <;>
    norm_num [t36ExampleFamily]

/-- The two-state example is fair, hence superfair.
The row sums of the two letter matrices add coordinatewise to (2,2),
as required by Definition 6. -/
theorem t36ExampleFamily_superfair :
    SuperfairRows t36ExampleFamily := by
  intro v _hv
  have hzero :
      RowMass (Matrix.vecMul v (t36ExampleFamily 0)) =
        v 0 * 2 + v 1 := by
    simp [RowMass, t36ExampleFamily, Matrix.vecMul_diagonal]
  have hone :
      RowMass (Matrix.vecMul v (t36ExampleFamily 1)) =
        v 1 := by
    simp [RowMass, t36ExampleFamily, Matrix.vecMul_diagonal]
  have hsum :
      (∑ a : Fin 2,
        RowMass (Matrix.vecMul v (t36ExampleFamily a))) =
        RowMass (Matrix.vecMul v (t36ExampleFamily 0)) +
          RowMass (Matrix.vecMul v (t36ExampleFamily 1)) := by
    simp
  calc
    ∑ a : Fin 2, RowMass (Matrix.vecMul v (t36ExampleFamily a)) =
        RowMass (Matrix.vecMul v (t36ExampleFamily 0)) +
          RowMass (Matrix.vecMul v (t36ExampleFamily 1)) := hsum
    _ = (2 : ℝ) * RowMass v := by
      rw [hzero, hone, RowMass, Fin.sum_univ_two]
      ring
  norm_num

/-- The first row is nonnegative. -/
theorem t36CaseOneRow_nonneg : NonnegRow t36CaseOneRow := by
  intro i
  fin_cases i <;> simp [t36CaseOneRow]

/-- The second row is nonnegative. -/
theorem t36CaseTwoRow_nonneg : NonnegRow t36CaseTwoRow := by
  intro i
  fin_cases i <;> simp [t36CaseTwoRow]

/-- The first row satisfies the finite positive-defect condition:
the empty prefix followed by the second letter loses its entire mass.
This is the Case 1 polynomial condition in Theorem 36, pp. 33--35. -/
theorem t36Example_caseOnePolynomial :
    CaseOnePolynomialConditions t36ExampleFamily t36CaseOneRow := by
  classical
  refine ⟨⟨[], by norm_num⟩, 1, ?_⟩
  rw [t36DefectPolynomialValue_eq_massDifference]
  norm_num [t36CaseOneRow, t36ExampleFamily, wordMatrixList,
    RowMass, Matrix.vecMul_diagonal]

/-- The first row has positive risk, by the finite Case 1 polynomial
characterization of Theorem 36, pp. 33--35. -/
theorem t36Example_caseOneRisk :
    CaseOneRiskCondition t36ExampleFamily t36CaseOneRow := by
  exact
    (caseOnePolynomialConditions_iff_positiveRisk
      (by norm_num) t36ExampleFamily t36ExampleFamily_nonneg
      t36ExampleFamily_superfair t36CaseOneRow
      t36CaseOneRow_nonneg).mpr t36Example_caseOnePolynomial

/-- The second row is fixed by each letter matrix. -/
private theorem t36CaseTwoRow_letter (a : Fin 2) :
    Matrix.vecMul t36CaseTwoRow (t36ExampleFamily a) =
      t36CaseTwoRow := by
  fin_cases a <;> simp [t36CaseTwoRow, t36ExampleFamily]

/-- The second row is fixed by every finite word matrix. -/
private theorem t36CaseTwoRow_word (w : List (Fin 2)) :
    Matrix.vecMul t36CaseTwoRow (wordMatrixList t36ExampleFamily w) =
      t36CaseTwoRow := by
  induction w with
  | nil =>
      simp [wordMatrixList]
  | cons a w ih =>
      simp only [wordMatrixList, List.map_cons, List.prod_cons]
      rw [← Matrix.vecMul_vecMul, t36CaseTwoRow_letter]
      simpa only [wordMatrixList] using ih

/-- Every short-word defect vanishes on the invariant second row.
This is the Case 2 polynomial condition in Theorem 36, pp. 33--35. -/
theorem t36Example_caseTwoPolynomial :
    CaseTwoPolynomialConditions t36ExampleFamily t36CaseTwoRow := by
  classical
  intro w a
  rw [t36DefectPolynomialValue_eq_massDifference]
  rw [t36CaseTwoRow_word, t36CaseTwoRow_letter]
  simp [RowMass, t36CaseTwoRow]

/-- The invariant second row has zero normalized risk on every
positive-mass word, by the finite Case 2 polynomial characterization
of Theorem 36, pp. 33--35. -/
theorem t36Example_caseTwoRisk :
    CaseTwoRiskCondition t36ExampleFamily t36CaseTwoRow := by
  exact
    (caseTwoPolynomialConditions_iff_riskZero
      (by norm_num) t36ExampleFamily t36ExampleFamily_nonneg
      t36ExampleFamily_superfair t36CaseTwoRow
      t36CaseTwoRow_nonneg).mpr t36Example_caseTwoPolynomial

/-- Case 1 and Case 2 both hold for this same two-state family:
the first row (1,0) witnesses Case 1, while the distinct invariant
second row (0,1) witnesses Case 2. This realizes the simultaneous-cases
remark in Theorem 36. -/
theorem t36Example_simultaneousCases :
    CaseOneRiskCondition t36ExampleFamily t36CaseOneRow ∧
      CaseTwoRiskCondition t36ExampleFamily t36CaseTwoRow :=
  ⟨t36Example_caseOneRisk, t36Example_caseTwoRisk⟩

#print axioms Agafonov.t36CaseZeroExample_nonneg
#print axioms Agafonov.t36CaseZeroExample_superfair
#print axioms Agafonov.t36CaseZeroExample_caseZero
#print axioms Agafonov.t36ExampleFamily_nonneg
#print axioms Agafonov.t36ExampleFamily_superfair
#print axioms Agafonov.t36CaseOneRow_nonneg
#print axioms Agafonov.t36CaseTwoRow_nonneg
#print axioms Agafonov.t36Example_caseOnePolynomial
#print axioms Agafonov.t36Example_caseOneRisk
#print axioms Agafonov.t36Example_caseTwoPolynomial
#print axioms Agafonov.t36Example_caseTwoRisk
#print axioms Agafonov.t36Example_simultaneousCases

end Agafonov
