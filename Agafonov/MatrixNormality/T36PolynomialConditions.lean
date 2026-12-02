import Agafonov.MatrixNormality.AlgebraicRealEncoding
import Agafonov.MatrixNormality.ShortWordDefectTest
import Agafonov.MatrixNormality.SupportReachabilityBound
import Agafonov.MatrixNormality.SupportBottomComponent
import Agafonov.MatrixNormality.CaseTwoLiveDecay
import Agafonov.MatrixNormality.StronglyConnectedCapital
import Agafonov.MatrixNormality.PositiveEigenrow
import Agafonov.MatrixNormality.PositiveEigenrowSpectral
import Agafonov.MatrixNormality.PositiveEigenvalueModulus
import Agafonov.MatrixNormality.ProjectiveConvergence
import Mathlib.Tactic.Linarith

/-!
# Polynomial conditions for the finite classification

For a strictly positive matrix, Lemma 35 gives a unique positive
unit-mass left eigenrow. Its formula is expressed by finitely many
polynomial equalities and strict inequalities, including the
existential eigenvalue. The spectral and one-dimensional eigenspace
clauses use the compiled Lemma 35 results.

For a fixed pseudo-mixing support and word, Proposition 27 supplies
a supported positive eigenrow. Theorem 36 reduces Cases 1 and 2 to
the finite family of defect tests of length at most m - 1. Case 0
uses the finite support test of length at most 2^m - 1. These are
mathematical finite formulas; no decision procedure for arbitrary
real matrix entries is asserted. The pseudo-mixing word is a supplied
finite witness, and no uniform numerical bound for its length is claimed.

Bienvenu, Cifuentes, and Gimbert, arXiv:2604.12457v1,
Lemma 35, Proposition 27, and Theorem 36.
-/

namespace Agafonov

open scoped BigOperators
/-- The residual in the left-eigenrow equation. For fixed A, it is
bilinear in the candidate coordinates and matrix entries, and linear
in the eigenvalue. -/
def positiveEigenrowDefect {m : ℕ}
    (A : Matrix (Fin m) (Fin m) ℝ)
    (x : Fin m → ℝ) (lamProfile : ℝ) (j : Fin m) : ℝ :=
  Matrix.vecMul x A j - lamProfile * x j

/-- The polynomial system for a positive normalized left eigenrow:
positive coordinates, unit total mass, positive eigenvalue, and one
polynomial equation for each column. This is Lemma 35's formula,
pp. 32--33. -/
def PositiveEigenrowPolynomialSystem {m : ℕ}
    (A : Matrix (Fin m) (Fin m) ℝ)
    (x : Fin m → ℝ) (lamProfile : ℝ) : Prop :=
  (∀ i : Fin m, 0 < x i) ∧
    RowMass x = 1 ∧
    (0 < lamProfile) ∧
    (∀ j : Fin m, positiveEigenrowDefect A x lamProfile j = 0)

/-- The existential-real formula defining the unique positive normalized
left eigenrow of a strictly positive matrix. -/
def PositiveEigenrowPolynomialFormula {m : ℕ}
    (A : Matrix (Fin m) (Fin m) ℝ)
    (x : Fin m → ℝ) : Prop :=
  ∃ lamProfile : ℝ, PositiveEigenrowPolynomialSystem A x lamProfile

/-- The residual equations are exactly the left-eigenrow equation. -/
theorem positiveEigenrowPolynomialSystem_iff_eigenrow {m : ℕ}
    (A : Matrix (Fin m) (Fin m) ℝ)
    (x : Fin m → ℝ) (lamProfile : ℝ) :
    PositiveEigenrowPolynomialSystem A x lamProfile ↔
      (∀ i : Fin m, 0 < x i) ∧
        RowMass x = 1 ∧
        (0 < lamProfile) ∧
        Matrix.vecMul x A = (fun j => lamProfile * x j) := by
  constructor
  · rintro ⟨hx, hmass, hlamProfile, hres⟩
    refine ⟨hx, hmass, hlamProfile, ?_⟩
    funext j
    exact sub_eq_zero.mp (hres j)
  · rintro ⟨hx, hmass, hlamProfile, hEigen⟩
    refine ⟨hx, hmass, hlamProfile, ?_⟩
    intro j
    have hj := congrFun hEigen j
    simp [positiveEigenrowDefect, hj]

/-- The existential formula is precisely positivity, normalization,
and existence of a positive eigenvalue satisfying the left-eigenrow
equations. -/
theorem positiveEigenrowPolynomialFormula_iff {m : ℕ}
    (A : Matrix (Fin m) (Fin m) ℝ)
    (x : Fin m → ℝ) :
    PositiveEigenrowPolynomialFormula A x ↔
      (∀ i : Fin m, 0 < x i) ∧
        RowMass x = 1 ∧
        (∃ lamProfile : ℝ, (0 < lamProfile) ∧
          Matrix.vecMul x A = (fun j => lamProfile * x j)) := by
  constructor
  · rintro ⟨lamProfile, hsystem⟩
    rcases (positiveEigenrowPolynomialSystem_iff_eigenrow A x lamProfile).mp hsystem with
      ⟨hx, hmass, hlamProfile, hEigen⟩
    exact ⟨hx, hmass, lamProfile, hlamProfile, hEigen⟩
  · rintro ⟨hx, hmass, lamProfile, hlamProfile, hEigen⟩
    exact ⟨lamProfile,
      (positiveEigenrowPolynomialSystem_iff_eigenrow A x lamProfile).mpr
        ⟨hx, hmass, hlamProfile, hEigen⟩⟩

/-- Lemma 35's positive eigenrow formula has exactly one solution vector
for every strictly positive real matrix. The eigenvalue is existentially
quantified in the formula, as in the paper. -/
theorem positiveEigenrowPolynomialFormula_exists_unique {m : ℕ}
    (hm : 0 < m)
    (A : Matrix (Fin m) (Fin m) ℝ)
    (hA : ∀ i j, 0 < A i j) :
    ∃! x : Fin m → ℝ, PositiveEigenrowPolynomialFormula A x := by
  obtain ⟨x, c, hx, hmass, hc, hEigen, hUnique⟩ :=
    positiveMatrix_unique_positive_eigenrow hm A hA
  refine ⟨x, ⟨c,
    (positiveEigenrowPolynomialSystem_iff_eigenrow A x c).mpr
      ⟨hx, hmass, hc, hEigen⟩⟩, ?_⟩
  intro y hy
  rcases hy with ⟨μ, hμ⟩
  rcases (positiveEigenrowPolynomialSystem_iff_eigenrow A y μ).mp hμ with
    ⟨hy, hmassY, hμpos, hEigenY⟩
  exact hUnique y μ hy hmassY hEigenY

/-- The positive eigenrow formula for a strictly positive algebraic
matrix has a unique solution after decoding its exact entries. -/
theorem positiveEigenrowPolynomialFormula_exists_unique_of_algebraic
    {m : ℕ} (hm : 0 < m)
    (C : AlgebraicSquareMatrixCode m)
    (hC : StrictPositiveAlgebraicSquareMatrixCode C) :
    ∃! x : Fin m → ℝ,
      PositiveEigenrowPolynomialFormula (decodeAlgebraicSquareMatrix C) x := by
  have hA : ∀ i j, 0 < decodeAlgebraicSquareMatrix C i j :=
    decodeAlgebraicSquareMatrix_positive C hC
  exact positiveEigenrowPolynomialFormula_exists_unique hm
    (decodeAlgebraicSquareMatrix C) hA

/-- Every real left eigenrow for the positive eigenvalue in the
polynomial system is a scalar multiple of the positive row. This is
the one-dimensional eigenspace clause of Lemma 35. -/
theorem positiveEigenrowSystem_eigenspace_rank_one {m : ℕ}
    (hm : 0 < m)
    (A : Matrix (Fin m) (Fin m) ℝ)
    (hA : ∀ i j, 0 < A i j)
    (x : Fin m → ℝ) (lamProfile : ℝ)
    (hSystem : PositiveEigenrowPolynomialSystem A x lamProfile)
    (y : Fin m → ℝ)
    (hyEigen : Matrix.vecMul y A = (fun i => lamProfile * y i)) :
    ∃ t : ℝ, y = (fun i => t * x i) := by
  rcases (positiveEigenrowPolynomialSystem_iff_eigenrow A x lamProfile).mp hSystem with
    ⟨hx, _hmass, _hEigenvalue, hxEigen⟩
  exact positiveMatrix_eigenrow_eigenspace_rank_one
    hm A hA x lamProfile hx hxEigen y hyEigen

/-- Every complex eigenvalue of a strictly positive matrix is bounded
in modulus by the eigenvalue appearing in its positive eigenrow
polynomial system. This is the spectral bound in Lemma 35. -/
theorem positiveEigenrowSystem_spectral_bound {m : ℕ}
    (hm : 0 < m)
    (A : Matrix (Fin m) (Fin m) ℝ)
    (hA : ∀ i j, 0 < A i j)
    (x : Fin m → ℝ) (lamProfile : ℝ)
    (hSystem : PositiveEigenrowPolynomialSystem A x lamProfile)
    (μ : ℂ) (z : Fin m → ℂ) (hz : z ≠ 0)
    (hzEigen : Matrix.vecMul z
      (A.map (fun a : ℝ => (a : ℂ))) = (fun i => μ * z i)) :
    ‖μ‖ ≤ lamProfile := by
  rcases (positiveEigenrowPolynomialSystem_iff_eigenrow A x lamProfile).mp hSystem with
    ⟨hx, _hmass, _hEigenvalue, hxEigen⟩
  exact positiveMatrix_eigenvalue_norm_le
    hm A hA x lamProfile hx hxEigen μ z hz hzEigen

/-- Polynomial eigenrow conditions for a pseudo-mixing word. The
coordinates are positive on the selected support and zero outside it;
the remaining conditions are unit mass, a positive eigenvalue, and
the finite left-eigenrow equations. This is the direction used in
Proposition 27 and Theorem 36. -/
def PseudoMixerEigenrowPolynomialConditions {q m : ℕ}
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (F : Finset (Fin m)) (w : List (Fin q))
    (x : Fin m → ℝ) (ρ : ℝ) : Prop :=
  HasPosSupport F x ∧
    RowMass x = 1 ∧
    0 < ρ ∧
    ∀ j : Fin m,
      Matrix.vecMul x (wordMatrixList M w) j - ρ * x j = 0

/-- Every nonempty pseudo-mixing support has a supported positive
unit-mass eigenrow satisfying the polynomial system. This is the
compiled Proposition 27 construction. -/
theorem pseudoMixerEigenrowPolynomialConditions_exists {q m : ℕ}
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (hM : ∀ a i j, 0 ≤ M a i j)
    (F : Finset (Fin m)) (hF : F.Nonempty)
    (w : List (Fin q)) (hpseudo : ListPseudoMixes M F w) :
    ∃ x : Fin m → ℝ, ∃ ρ : ℝ,
      PseudoMixerEigenrowPolynomialConditions M F w x ρ := by
  have hW : ∀ i j, 0 ≤ wordMatrixList M w i j := by
    intro i j
    exact wordMatrixList_nonneg M hM w i j
  have hTuple : WordPseudoMixes M F w.get :=
    (wordPseudoMixes_iff_list M hM F w.get).2
      (by simpa only [List.ofFn_get] using hpseudo)
  change PseudoMixes (wordMatrix M w.get) F at hTuple
  rw [wordMatrix_eq_wordMatrixList, List.ofFn_get] at hTuple
  obtain ⟨x, hx, hmass, ⟨ρ, hρ, hEigen⟩, _hRate⟩ :=
    pseudoMixes_geometric_convergence (wordMatrixList M w) hW F hF hTuple
  refine ⟨x, ρ, hx, hmass, hρ, ?_⟩
  intro j
  rw [congrFun hEigen j]
  simp

/-- The non-null bottom component and its pseudo-mixing words are
provided by Lemma 25. The final field records a pseudo-mixing word for
every support reachable from the selected component. -/
theorem lemma25_bottom_component_witness {q m : ℕ}
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (hM : ∀ a i j, 0 ≤ M a i j)
    (hstar : StarCondition M)
    (hnon : ∃ (i : Fin m) (E : Finset (Fin m)),
      (supportSelector M).Reaches {i} E ∧
        (supportSelector M).ClosedState E ∧ E ≠ ∅) :
    ∃ F : Finset (Fin m),
      F.Nonempty ∧
        (supportSelector M).ClosedState F ∧
        (∀ i : Fin m, ∃ E : Finset (Fin m),
          (supportSelector M).Reaches F E ∧ i ∈ E) ∧
        (∀ i : Fin m, (supportSelector M).Reaches {i} F) ∧
        (∀ (i : Fin m) (E : Finset (Fin m)),
          (supportSelector M).Reaches {i} E →
          (supportSelector M).ClosedState E →
          E ≠ ∅ →
          (supportSelector M).Reaches E F) ∧
        (∀ E : Finset (Fin m),
          (supportSelector M).Reaches F E →
          ∃ w : List (Fin q), ListPseudoMixes M E w) :=
  lemma25_bottom_component M hM hstar hnon

/-- Under the non-null bottom-component hypothesis, a nonempty closed
support and a nonempty pseudo-mixing word can be selected. This uses
the compiled Case 2 pseudo-mixer selector and the positive-word refinement. -/
theorem nonnullBottom_has_nonempty_pseudoMixer {q m : ℕ}
    (hq : 0 < q)
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (hM : ∀ a i j, 0 ≤ M a i j)
    (hstar : StarCondition M)
    (hnon : ∃ (i : Fin m) (E : Finset (Fin m)),
      (supportSelector M).Reaches {i} E ∧
        (supportSelector M).ClosedState E ∧ E ≠ ∅) :
    ∃ F : Finset (Fin m),
      F.Nonempty ∧
        (supportSelector M).ClosedState F ∧
        ∃ w : List (Fin q), 0 < w.length ∧ ListPseudoMixes M F w := by
  obtain ⟨F, hF, hFc, w, hpseudo⟩ :=
    caseTwo_choosePseudoMixer M hM hstar hnon
  obtain ⟨w', hw', hpseudo'⟩ :=
    listPseudoMixes_positive_word hq M F hF hFc w hpseudo
  exact ⟨F, hF, hFc, w', hw', hpseudo'⟩

/-- Combining Lemma 25, the positive-word refinement, and Proposition 27
gives a finite pseudo-mixing witness together with its polynomial
eigenrow conditions. -/
theorem nonnullBottom_has_polynomial_eigenrow {q m : ℕ}
    (hq : 0 < q)
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (hM : ∀ a i j, 0 ≤ M a i j)
    (hstar : StarCondition M)
    (hnon : ∃ (i : Fin m) (E : Finset (Fin m)),
      (supportSelector M).Reaches {i} E ∧
        (supportSelector M).ClosedState E ∧ E ≠ ∅) :
    ∃ F : Finset (Fin m), ∃ w : List (Fin q),
      ∃ x : Fin m → ℝ, ∃ ρ : ℝ,
        F.Nonempty ∧
        (supportSelector M).ClosedState F ∧
        0 < w.length ∧
        ListPseudoMixes M F w ∧
        PseudoMixerEigenrowPolynomialConditions M F w x ρ := by
  obtain ⟨F, hF, hFc, w, hw, hpseudo⟩ :=
    nonnullBottom_has_nonempty_pseudoMixer hq M hM hstar hnon
  obtain ⟨x, ρ, hEigen⟩ :=
    pseudoMixerEigenrowPolynomialConditions_exists M hM F hF w hpseudo
  exact ⟨F, w, x, ρ, hF, hFc, hw, hpseudo, hEigen⟩

/-- Case 0's finite polynomial/sign condition is the bounded support
test over words of length at most 2^m - 1. The support transitions are
determined by the signs of the matrix entries. -/
def CaseZeroPolynomialConditions {q m : ℕ}
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ) : Prop :=
  CaseZeroBoundedPaths M

/-- The finite support condition is equivalent to Case 0. -/
theorem caseZeroPolynomialConditions_iff_caseZero {q m : ℕ}
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ) :
    CaseZero M ↔ CaseZeroPolynomialConditions M := by
  exact caseZero_finite_decision_equiv M

/-- The value of the polynomial defect expression for a fixed word
and letter. For a fixed word, the word-matrix entries are finite sums
of products of matrix entries, so this is a polynomial in those entries
and the initial-row coordinates. -/
noncomputable def T36DefectPolynomialValue {q m : ℕ}
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (x : Fin m → ℝ) (w : List (Fin q)) (a : Fin q) : ℝ :=
  Matrix.vecMul x (wordMatrixList M w) ⬝ᵥ riskDefectVector M a

/-- The defect polynomial is the one-step difference of row masses. -/
theorem t36DefectPolynomialValue_eq_massDifference {q m : ℕ}
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (x : Fin m → ℝ) (w : List (Fin q)) (a : Fin q) :
    T36DefectPolynomialValue M x w a =
      RowMass (Matrix.vecMul x (wordMatrixList M w)) -
        RowMass
          (Matrix.vecMul (Matrix.vecMul x (wordMatrixList M w)) (M a)) := by
  exact (matrixDeficit_eq_mulVec_one_sub M
    (Matrix.vecMul x (wordMatrixList M w)) a).symm

/-- Case 1's infinite risk witness predicate for a fixed initial row. -/
def CaseOneRiskCondition {q m : ℕ}
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (x : Fin m → ℝ) : Prop :=
  ∃ w : List (Fin q),
    0 < wordRisk M (Matrix.vecMul x (wordMatrixList M w))

/-- Case 2's normalized zero-risk predicate for a fixed initial row. -/
def CaseTwoRiskCondition {q m : ℕ}
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (x : Fin m → ℝ) : Prop :=
  ∀ w : List (Fin q),
    0 < RowMass (Matrix.vecMul x (wordMatrixList M w)) →
      wordRisk M
        ((RowMass (Matrix.vecMul x (wordMatrixList M w)))⁻¹ •
          Matrix.vecMul x (wordMatrixList M w)) = 0

/-- The finite Case 1 polynomial/sign condition: one short word and
one letter have strictly positive mass defect. The word ranges over the
finite type of lengths at most m - 1. -/
def CaseOnePolynomialConditions {q m : ℕ}
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (x : Fin m → ℝ) : Prop :=
  ∃ w : BoundedSupportWord q (m - 1), ∃ a : Fin q,
    0 < T36DefectPolynomialValue M x w.1 a

/-- The finite Case 2 polynomial/equality condition: every short-word
mass defect vanishes for every letter. -/
def CaseTwoPolynomialConditions {q m : ℕ}
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (x : Fin m → ℝ) : Prop :=
  ∀ w : BoundedSupportWord q (m - 1), ∀ a : Fin q,
    T36DefectPolynomialValue M x w.1 a = 0

/-- Every row reached from a nonnegative row by a word of
entrywise-nonnegative matrices is nonnegative. -/
private theorem t36_rowWord_nonnegative {q m : ℕ}
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (hM : ∀ a i j, 0 ≤ M a i j)
    (x : Fin m → ℝ) (hx : NonnegRow x)
    (w : List (Fin q)) :
    NonnegRow (Matrix.vecMul x (wordMatrixList M w)) := by
  intro j
  change 0 ≤ ∑ i : Fin m, x i * wordMatrixList M w i j
  exact Finset.sum_nonneg (fun i _ =>
    mul_nonneg (hx i) (wordMatrixList_nonneg M hM w i j))

/-- Mass is nonnegative on a nonnegative row. -/
private theorem t36_rowMass_nonnegative {m : ℕ}
    (y : Fin m → ℝ) (hy : NonnegRow y) :
    0 ≤ RowMass y := by
  change 0 ≤ ∑ i : Fin m, y i
  exact Finset.sum_nonneg (fun i _ => hy i)

/-- One application of a nonnegative matrix preserves row
nonnegativity. -/
private theorem t36_singleStep_nonnegative {q m : ℕ}
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (hM : ∀ a i j, 0 ≤ M a i j)
    (y : Fin m → ℝ) (hy : NonnegRow y) (a : Fin q) :
    NonnegRow (Matrix.vecMul y (M a)) := by
  intro j
  change 0 ≤ ∑ i : Fin m, y i * M a i j
  exact Finset.sum_nonneg
    (fun i _ => mul_nonneg (hy i) (hM a i j))

/-- Superfairness makes the sum of the one-step defects nonnegative. -/
private theorem t36_defect_sum_nonnegative {q m : ℕ}
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (hsf : SuperfairRows M)
    (y : Fin m → ℝ) (hy : NonnegRow y) :
    0 ≤ ∑ a : Fin q, y ⬝ᵥ riskDefectVector M a := by
  have hsum :
      (∑ a : Fin q, y ⬝ᵥ riskDefectVector M a) =
        (q : ℝ) * RowMass y -
          ∑ a : Fin q, RowMass (Matrix.vecMul y (M a)) := by
    calc
      _ = ∑ a : Fin q,
          (RowMass y - RowMass (Matrix.vecMul y (M a))) := by
        apply Finset.sum_congr rfl
        intro a _
        exact (matrixDeficit_eq_mulVec_one_sub M y a).symm
      _ = _ := by
        rw [Finset.sum_sub_distrib]
        simp [nsmul_eq_mul]
  rw [hsum]
  exact sub_nonneg.mpr (hsf y hy)

/-- In a finite family of real numbers with nonnegative sum, a
nonzero member forces some member to be positive. -/
private theorem exists_pos_of_sum_nonneg_of_exists_ne_zero {q : ℕ}
    (f : Fin q → ℝ)
    (hsum : 0 ≤ ∑ a : Fin q, f a)
    (hne : ∃ a : Fin q, f a ≠ 0) :
    ∃ a : Fin q, 0 < f a := by
  by_contra h
  have hnonpos : ∀ a : Fin q, f a ≤ 0 := by
    intro a
    exact le_of_not_gt (fun hpos => h ⟨a, hpos⟩)
  obtain ⟨a, ha⟩ := hne
  have hstrict : f a < 0 := lt_of_le_of_ne (hnonpos a) ha
  have hsumlt : (∑ a : Fin q, f a) < 0 := by
    calc
      (∑ a : Fin q, f a) <
          ∑ _a : Fin q, (0 : ℝ) :=
        Finset.sum_lt_sum
          (fun a _ => hnonpos a)
          ⟨a, Finset.mem_univ a, hstrict⟩
      _ = 0 := by simp
  exact (not_lt_of_ge hsum) hsumlt

/-- The short-word defect equalities are equivalent to zero normalized
risk on every positive-mass word. This is the Case 2 finite reduction
in Theorem 36, pp. 33--35. -/
theorem caseTwoPolynomialConditions_iff_riskZero {q m : ℕ}
    (hq : 0 < q)
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (hM : ∀ a i j, 0 ≤ M a i j)
    (hsf : SuperfairRows M)
    (x : Fin m → ℝ) (hx : NonnegRow x) :
    CaseTwoRiskCondition M x ↔ CaseTwoPolynomialConditions M x := by
  have h := caseTwo_riskZero_iff_shortWordDefects hq M hM hsf x hx
  constructor
  · intro hr w a
    exact (h.mp hr) w.1 w.2 a
  · intro hp w hpos
    exact (h.mpr (fun v hv a => hp ⟨v, hv⟩ a)) w hpos

/-- Case 1's positive-risk witness is equivalent to a strictly positive
short-word defect. The proof uses the Case 2 finite-span equivalence,
the nonnegative sum of defects from superfairness, and the local
risk-defect identity of Theorem 36, pp. 33--35. -/
theorem caseOnePolynomialConditions_iff_positiveRisk {q m : ℕ}
    (hq : 0 < q)
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (hM : ∀ a i j, 0 ≤ M a i j)
    (hsf : SuperfairRows M)
    (x : Fin m → ℝ) (hx : NonnegRow x) :
    CaseOneRiskCondition M x ↔ CaseOnePolynomialConditions M x := by
  classical
  have hcaseTwo :=
    caseTwoPolynomialConditions_iff_riskZero hq M hM hsf x hx
  constructor
  · rintro ⟨w, hRisk⟩
    let y : Fin m → ℝ := Matrix.vecMul x (wordMatrixList M w)
    have hy : NonnegRow y :=
      t36_rowWord_nonnegative M hM x hx w
    have hmassNonneg : 0 ≤ RowMass y :=
      t36_rowMass_nonnegative y hy
    have hmassNe : RowMass y ≠ 0 := by
      intro hzero
      have hzeroRisk : wordRisk M y = 0 := by
        simp [wordRisk, hzero]
      change 0 < wordRisk M y at hRisk
      exact (ne_of_gt hRisk) hzeroRisk
    have hmass : 0 < RowMass y :=
      lt_of_le_of_ne hmassNonneg (Ne.symm hmassNe)
    have hnormalized : 0 < wordRisk M ((RowMass y)⁻¹ • y) := by
      rw [wordRisk_smul hq M y (RowMass y)⁻¹ (inv_pos.mpr hmass)]
      exact hRisk
    have hnotRiskZero : ¬ CaseTwoRiskCondition M x := by
      intro hzero
      have hz := hzero w hmass
      exact (ne_of_gt hnormalized) hz
    have hnotPolynomial : ¬ CaseTwoPolynomialConditions M x := by
      intro hpoly
      exact hnotRiskZero (hcaseTwo.mpr hpoly)
    have hne :
        ∃ w' : BoundedSupportWord q (m - 1), ∃ a : Fin q,
          T36DefectPolynomialValue M x w'.1 a ≠ 0 := by
      by_contra hne
      apply hnotPolynomial
      intro w' a
      by_contra hzero
      exact hne ⟨w', a, hzero⟩
    obtain ⟨w', a, hne'⟩ := hne
    let y' : Fin m → ℝ := Matrix.vecMul x (wordMatrixList M w'.1)
    have hy' : NonnegRow y' :=
      t36_rowWord_nonnegative M hM x hx w'.1
    have hsum := t36_defect_sum_nonnegative M hsf y' hy'
    have hsum' :
        0 ≤ ∑ a : Fin q, T36DefectPolynomialValue M x w'.1 a := by
      change 0 ≤ ∑ a : Fin q, y' ⬝ᵥ riskDefectVector M a
      exact hsum
    obtain ⟨a', ha'⟩ :=
      exists_pos_of_sum_nonneg_of_exists_ne_zero
        (fun a => T36DefectPolynomialValue M x w'.1 a)
        hsum' ⟨a, hne'⟩
    exact ⟨w', a', ha'⟩
  · rintro ⟨w, a, hpos⟩
    let y : Fin m → ℝ := Matrix.vecMul x (wordMatrixList M w.1)
    have hy : NonnegRow y :=
      t36_rowWord_nonnegative M hM x hx w.1
    have hmassNonneg : 0 ≤ RowMass y :=
      t36_rowMass_nonnegative y hy
    have hmass : 0 < RowMass y := by
      by_contra hnot
      have hzero : RowMass y = 0 :=
        le_antisymm (le_of_not_gt hnot) hmassNonneg
      have hchild : NonnegRow (Matrix.vecMul y (M a)) :=
        t36_singleStep_nonnegative M hM y hy a
      have hchildMass : 0 ≤ RowMass (Matrix.vecMul y (M a)) :=
        t36_rowMass_nonnegative _ hchild
      have hdefeq := matrixDeficit_eq_mulVec_one_sub M y a
      have hdefle : T36DefectPolynomialValue M x w.1 a ≤ 0 := by
        change y ⬝ᵥ riskDefectVector M a ≤ 0
        rw [← hdefeq, hzero]
        linarith
      exact (not_lt_of_ge hdefle) hpos
    have hRiskNonneg := wordRisk_nonneg hq M hM hsf y hy
    have hRiskNe : wordRisk M y ≠ 0 := by
      intro hzero
      have hdef :=
        (wordRisk_eq_zero_iff_all_wordDefects_zero
          hq M hM hsf y hy hmass).mp hzero
      have hpos' : 0 < y ⬝ᵥ riskDefectVector M a := by
        change 0 < y ⬝ᵥ riskDefectVector M a at hpos
        exact hpos
      exact (ne_of_gt hpos') (hdef a)
    have hRiskPos : 0 < wordRisk M y :=
      lt_of_le_of_ne hRiskNonneg (Ne.symm hRiskNe)
    exact ⟨w.1, hRiskPos⟩

/-- A positive-support row is entrywise nonnegative. -/
private theorem t36_nonnegative_of_hasPosSupport {m : ℕ}
    (F : Finset (Fin m)) (x : Fin m → ℝ)
    (hx : HasPosSupport F x) :
    NonnegRow x := by
  intro i
  by_cases hi : i ∈ F
  · exact (hx.1 i hi).le
  · exact le_of_eq (hx.2 i hi).symm

/-- The finite polynomial formula for Case 1, for a fixed supplied
pseudo-mixing support and word. -/
def CaseOnePolynomialFormula {q m : ℕ}
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (F : Finset (Fin m)) (w : List (Fin q)) : Prop :=
  ∃ x : Fin m → ℝ, ∃ ρ : ℝ,
    PseudoMixerEigenrowPolynomialConditions M F w x ρ ∧
      CaseOnePolynomialConditions M x

/-- The corresponding risk formulation for Case 1 and the same
supplied pseudo-mixing support and word. -/
def CaseOneRiskFormula {q m : ℕ}
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (F : Finset (Fin m)) (w : List (Fin q)) : Prop :=
  ∃ x : Fin m → ℝ, ∃ ρ : ℝ,
    PseudoMixerEigenrowPolynomialConditions M F w x ρ ∧
      CaseOneRiskCondition M x

/-- For a fixed pseudo-mixing witness, the finite Case 1 formula is
equivalent to the existence of a positive-risk word. -/
theorem caseOnePolynomialFormula_iff_riskFormula {q m : ℕ}
    (hq : 0 < q)
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (hM : ∀ a i j, 0 ≤ M a i j)
    (hsf : SuperfairRows M)
    (F : Finset (Fin m)) (w : List (Fin q)) :
    CaseOnePolynomialFormula M F w ↔ CaseOneRiskFormula M F w := by
  constructor
  · rintro ⟨x, ρ, hEigen, hcase⟩
    have hx : NonnegRow x :=
      t36_nonnegative_of_hasPosSupport F x hEigen.1
    exact ⟨x, ρ, hEigen,
      (caseOnePolynomialConditions_iff_positiveRisk
        hq M hM hsf x hx).mpr hcase⟩
  · rintro ⟨x, ρ, hEigen, hrisk⟩
    have hx : NonnegRow x :=
      t36_nonnegative_of_hasPosSupport F x hEigen.1
    exact ⟨x, ρ, hEigen,
      (caseOnePolynomialConditions_iff_positiveRisk
        hq M hM hsf x hx).mp hrisk⟩

/-- The finite polynomial formula for Case 2, for a fixed supplied
pseudo-mixing support and word. -/
def CaseTwoPolynomialFormula {q m : ℕ}
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (F : Finset (Fin m)) (w : List (Fin q)) : Prop :=
  ∃ x : Fin m → ℝ, ∃ ρ : ℝ,
    PseudoMixerEigenrowPolynomialConditions M F w x ρ ∧
      CaseTwoPolynomialConditions M x

/-- The corresponding normalized-risk formulation for Case 2 and the
same supplied pseudo-mixing support and word. -/
def CaseTwoRiskFormula {q m : ℕ}
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (F : Finset (Fin m)) (w : List (Fin q)) : Prop :=
  ∃ x : Fin m → ℝ, ∃ ρ : ℝ,
    PseudoMixerEigenrowPolynomialConditions M F w x ρ ∧
      CaseTwoRiskCondition M x

/-- For a fixed pseudo-mixing witness, the finite Case 2 formula is
equivalent to zero normalized risk on every positive-mass word. -/
theorem caseTwoPolynomialFormula_iff_riskFormula {q m : ℕ}
    (hq : 0 < q)
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (hM : ∀ a i j, 0 ≤ M a i j)
    (hsf : SuperfairRows M)
    (F : Finset (Fin m)) (w : List (Fin q)) :
    CaseTwoPolynomialFormula M F w ↔ CaseTwoRiskFormula M F w := by
  constructor
  · rintro ⟨x, ρ, hEigen, hcase⟩
    have hx : NonnegRow x :=
      t36_nonnegative_of_hasPosSupport F x hEigen.1
    exact ⟨x, ρ, hEigen,
      (caseTwoPolynomialConditions_iff_riskZero
        hq M hM hsf x hx).mpr hcase⟩
  · rintro ⟨x, ρ, hEigen, hrisk⟩
    have hx : NonnegRow x :=
      t36_nonnegative_of_hasPosSupport F x hEigen.1
    exact ⟨x, ρ, hEigen,
      (caseTwoPolynomialConditions_iff_riskZero
        hq M hM hsf x hx).mp hrisk⟩

end Agafonov

#print axioms Agafonov.positiveEigenrowPolynomialSystem_iff_eigenrow
#print axioms Agafonov.positiveEigenrowPolynomialFormula_iff
#print axioms Agafonov.positiveEigenrowPolynomialFormula_exists_unique
#print axioms Agafonov.positiveEigenrowPolynomialFormula_exists_unique_of_algebraic
#print axioms Agafonov.positiveEigenrowSystem_eigenspace_rank_one
#print axioms Agafonov.positiveEigenrowSystem_spectral_bound
#print axioms Agafonov.pseudoMixerEigenrowPolynomialConditions_exists
#print axioms Agafonov.lemma25_bottom_component_witness
#print axioms Agafonov.nonnullBottom_has_nonempty_pseudoMixer
#print axioms Agafonov.nonnullBottom_has_polynomial_eigenrow
#print axioms Agafonov.t36DefectPolynomialValue_eq_massDifference
#print axioms Agafonov.caseZeroPolynomialConditions_iff_caseZero
#print axioms Agafonov.caseTwoPolynomialConditions_iff_riskZero
#print axioms Agafonov.caseOnePolynomialConditions_iff_positiveRisk
#print axioms Agafonov.caseOnePolynomialFormula_iff_riskFormula
#print axioms Agafonov.caseTwoPolynomialFormula_iff_riskFormula

