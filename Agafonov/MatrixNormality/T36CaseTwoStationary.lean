import Agafonov.MatrixNormality.T36StationaryRow
import Agafonov.MatrixNormality.T36StationaryExistence
import Agafonov.MatrixNormality.T36DynamicalClassification
import Agafonov.MatrixNormality.RiskDefectIdentity
import Agafonov.WeightedNormalAlmostSure
import Mathlib.Data.Matrix.Mul

/-!
# Stationary characterization of Case 2 in Theorem 36

Bienvenu, Cifuentes, and Gimbert, Theorem 36
(arXiv:2604.12457v1, pp. 33--35): the Case 2 condition
is equivalent, on the certified nonnegative, superfair and
strongly connected domain, to the existence of a mass-one
stationary row for the average matrix which preserves mass
on all finite words.

The mass-preservation equations are linear. For each word
matrix W and letter matrix A, the corresponding defect
column is W (I - A) 1. Vanishing of its pairing with an
arbitrary row is equivalent to invariance of row mass under
every finite word, without any sign assumption on that row.

The passage between stable unit rows and average-stationary
ones uses the stationary-row results of the accompanying
modules. The converse Case 2 implication uses the compiled
positive-limit characterization on an existing normal input.
-/

open Filter Topology

namespace Agafonov

/-- Appending one letter on the right appends its matrix on the
right of the matrix product (Theorem 36, word defects). -/
private theorem t36_stationary_wordMatrixList_snoc {q m : ℕ}
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (w : List (Fin q)) (a : Fin q) :
    wordMatrixList M (w ++ [a]) = wordMatrixList M w * M a := by
  rw [wordMatrixList_append]
  simp [wordMatrixList]

/-- The finite-word mass-preservation property also applies to
list-indexed words, using the canonical finite indexing of a list. -/
private theorem t36_stationary_massStable_list {q m : ℕ}
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (s : Fin m → ℝ) (hs : MassStableRow M s)
    (w : List (Fin q)) :
    RowMass (Matrix.vecMul s (wordMatrixList M w)) = RowMass s := by
  have hw := hs w.length w.get
  rw [wordMatrix_eq_wordMatrixList] at hw
  simpa only [List.ofFn_get] using hw

/-- A word defect equals the mass before its next letter minus
the mass after that letter. The defect column W (I - A) 1
is represented by W applied to riskDefectVector M a. -/
private theorem t36_stationary_defect_mass_difference {q m : ℕ}
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (s : Fin m → ℝ) (w : List (Fin q)) (a : Fin q) :
    s ⬝ᵥ Matrix.mulVec (wordMatrixList M w) (riskDefectVector M a) =
      RowMass (Matrix.vecMul s (wordMatrixList M w)) -
        RowMass (Matrix.vecMul s (wordMatrixList M (w ++ [a]))) := by
  calc
    s ⬝ᵥ Matrix.mulVec (wordMatrixList M w) (riskDefectVector M a) =
        (Matrix.vecMul s (wordMatrixList M w)) ⬝ᵥ
          riskDefectVector M a :=
      Matrix.dotProduct_mulVec s (wordMatrixList M w)
        (riskDefectVector M a)
    _ = RowMass (Matrix.vecMul s (wordMatrixList M w)) -
          RowMass (Matrix.vecMul
            (Matrix.vecMul s (wordMatrixList M w)) (M a)) :=
      (matrixDeficit_eq_mulVec_one_sub M
        (Matrix.vecMul s (wordMatrixList M w)) a).symm
    _ = RowMass (Matrix.vecMul s (wordMatrixList M w)) -
          RowMass (Matrix.vecMul s
            (wordMatrixList M (w ++ [a]))) := by
      rw [t36_stationary_wordMatrixList_snoc M w a, Matrix.vecMul_vecMul]

/-- All finite words preserve the mass of a row if and only if that
row annihilates every word-extended one-letter mass-defect
column. This is the linear defect criterion used in the Case 2
alternative of Bienvenu--Cifuentes--Gimbert, Theorem 36. -/
theorem massStableRow_iff_defects {q m : ℕ}
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (s : Fin m → ℝ) :
    MassStableRow M s ↔
      ∀ w : List (Fin q), ∀ a : Fin q,
        s ⬝ᵥ Matrix.mulVec (wordMatrixList M w)
          (riskDefectVector M a) = 0 := by
  constructor
  · intro hs w a
    calc
      s ⬝ᵥ Matrix.mulVec (wordMatrixList M w)
          (riskDefectVector M a) =
          RowMass (Matrix.vecMul s (wordMatrixList M w)) -
            RowMass (Matrix.vecMul s
              (wordMatrixList M (w ++ [a]))) :=
        t36_stationary_defect_mass_difference M s w a
      _ = 0 := by
        rw [t36_stationary_massStable_list M s hs w,
          t36_stationary_massStable_list M s hs (w ++ [a]),
          sub_self]
  · intro hdef
    have hmass (w : List (Fin q)) :
        RowMass (Matrix.vecMul s (wordMatrixList M w)) =
          RowMass s := by
      induction w using List.reverseRecOn with
      | nil =>
          simp [wordMatrixList]
      | append_singleton w a ih =>
          have hdiff :
              RowMass (Matrix.vecMul s (wordMatrixList M w)) -
                RowMass (Matrix.vecMul s
                  (wordMatrixList M (w ++ [a]))) = 0 :=
            (t36_stationary_defect_mass_difference M s w a).symm.trans
              (hdef w a)
          exact (sub_eq_zero.mp hdiff).symm.trans ih
    intro N z
    rw [wordMatrix_eq_wordMatrixList]
    exact hmass (List.ofFn z)

/-- On an algebraic nonnegative superfair input satisfying the
star condition, Case 2 of Theorem 36 holds precisely when the
average matrix admits a stationary row of unit mass that also
annihilates all word-extended letter mass defects.

The forward direction uses the Case 2 risk-zero immortal row and
Cesaro stationary-row existence. The reverse direction turns a
stationary mass-stable row into a nonnegative stable unit row;
its mass along a normal input has the positive constant limit one,
and the compiled normal-trajectory converse yields Case 2. -/
theorem t36_caseTwoSentence_iff_stationary {q m : ℕ}
    (I : T36InputCode q m) :
    T36CaseTwoSentence I ↔
      ∃ pi : Fin m → ℝ,
        Matrix.vecMul pi
            (t36AverageMatrix
              (decodeAlgebraicMatrixFamily I.entries.entries)) = pi ∧
          RowMass pi = 1 ∧
          MassStableRow
            (decodeAlgebraicMatrixFamily I.entries.entries) pi := by
  let M : Fin q → Matrix (Fin m) (Fin m) ℝ :=
    decodeAlgebraicMatrixFamily I.entries.entries
  have hspec : NonnegativeEntryCondition M ∧ SuperfairRows M :=
    t36_input_nonneg_superfair I
  constructor
  · intro hTwo
    obtain ⟨F, _w, _hF, _hw, _hpseudo, hAt⟩ := hTwo
    obtain ⟨x, _rho, hEigen, hx, hPoly⟩ := hAt
    have hRisk : CaseTwoRiskCondition M x :=
      (caseTwoPolynomialConditions_iff_riskZero
        I.alphabet_pos M hspec.1 hspec.2 x hx).mpr hPoly
    have hStable : StableRow M x :=
      (caseTwo_riskZero_immortal I.alphabet_pos M
        hspec.1 hspec.2 F x hEigen.1 hEigen.2.1 hRisk).1
    obtain ⟨pi, hPiStable, hPiMass, hPiAverage⟩ :=
      t36_exists_stationary_of_stable I.alphabet_pos M hspec.1
        x hStable hEigen.2.1
    exact ⟨pi, hPiAverage, hPiMass, hPiStable.2⟩
  · rintro ⟨pi, hPiAverage, hPiMass, hPiMassStable⟩
    have hPiStable : StableRow M pi :=
      (t36_stationary_mass_stable_positive I.alphabet_pos
        M hspec.1 hspec.2 I.star
        pi hPiAverage hPiMass hPiMassStable).1
    obtain ⟨X, hX⟩ := exists_isNormal I.alphabet_pos
    apply (t36_caseTwoSentence_iff_positive_limit I X hX).mpr
    refine ⟨pi, hPiStable.1, 1, by norm_num, ?_⟩
    change Tendsto
      (fun n : ℕ =>
        RowMass (Matrix.vecMul pi
          (wordMatrixList M (prefixList X n))))
      atTop (𝓝 (1 : ℝ))
    have htrajectory :
        (fun n : ℕ =>
          RowMass (Matrix.vecMul pi
            (wordMatrixList M (prefixList X n)))) =
          (fun _ : ℕ => (1 : ℝ)) := by
      funext n
      exact
        (t36_stationary_massStable_list M pi hPiMassStable
          (prefixList X n)).trans hPiMass
    rw [htrajectory]
    exact tendsto_const_nhds

end Agafonov

#print axioms Agafonov.massStableRow_iff_defects
#print axioms Agafonov.t36_caseTwoSentence_iff_stationary
