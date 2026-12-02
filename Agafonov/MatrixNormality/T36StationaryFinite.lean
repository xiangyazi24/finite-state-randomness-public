import Agafonov.MatrixNormality.T36CaseTwoStationary
import Agafonov.MatrixNormality.T36SupportTable
import Mathlib.Tactic.Ring

/-!
# Finite stationary equations for Theorem 36

In Bienvenu, Cifuentes, and Gimbert, Theorem 36
(arXiv:2604.12457v1, pp. 33--35), the Case 2 condition on the
certified input domain is equivalent to a stationary unit row
annihilating all word-extended one-letter mass defects.

The span-stabilization theorem reduces the defect equations to words
of length at most m - 1. The coefficient rows below give the resulting
finite inhomogeneous linear system. Their construction is polymorphic
over a field, so its arithmetic and word enumeration are computable
relative to the operations of that field. At the real specialization
these expressions agree with the existing mathematical definitions.
-/

namespace Agafonov

open scoped BigOperators

/-- Pairing with a fixed row is linear in the varying column. -/
private def t36FiniteRowPairing {m : ℕ} (pi : Fin m → ℝ) :
    (Fin m → ℝ) →ₗ[ℝ] ℝ where
  toFun := fun u => pi ⬝ᵥ u
  map_add' := by
    intro u v
    simp only [dotProduct, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' := by
    intro c u
    simp only [dotProduct, Pi.smul_apply, smul_eq_mul]
    change (∑ i : Fin m, pi i * (c * u i)) =
      c * (∑ i : Fin m, pi i * u i)
    calc
      _ = ∑ i : Fin m, c * (pi i * u i) := by
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = c * (∑ i : Fin m, pi i * u i) := by
        rw [Finset.mul_sum]

/-- The polynomial defect is the pairing of the initial row with
the word-extended defect column (Theorem 36, p. 34). -/
private theorem t36_finiteDefect_eq_column {q m : ℕ}
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (pi : Fin m → ℝ) (w : List (Fin q)) (a : Fin q) :
    T36DefectPolynomialValue M pi w a =
      pi ⬝ᵥ Matrix.mulVec (wordMatrixList M w)
        (riskDefectVector M a) := by
  calc
    T36DefectPolynomialValue M pi w a =
        RowMass (Matrix.vecMul pi (wordMatrixList M w)) -
          RowMass
            (Matrix.vecMul (Matrix.vecMul pi (wordMatrixList M w))
              (M a)) :=
      t36DefectPolynomialValue_eq_massDifference M pi w a
    _ = (Matrix.vecMul pi (wordMatrixList M w)) ⬝ᵥ
          riskDefectVector M a :=
      matrixDeficit_eq_mulVec_one_sub M
        (Matrix.vecMul pi (wordMatrixList M w)) a
    _ = pi ⬝ᵥ Matrix.mulVec (wordMatrixList M w)
          (riskDefectVector M a) :=
      (Matrix.dotProduct_mulVec pi (wordMatrixList M w)
        (riskDefectVector M a)).symm

/-- For an arbitrary (possibly signed) row, preservation of mass by
every finite word is equivalent to the short-word polynomial equations
of Theorem 36. No positivity hypothesis is needed for this linear step. -/
theorem t36_massStableRow_iff_shortDefects {q m : ℕ}
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (pi : Fin m → ℝ) :
    MassStableRow M pi ↔ CaseTwoPolynomialConditions M pi := by
  constructor
  · intro hstable w a
    have hzero :=
      (massStableRow_iff_defects M pi).mp hstable w.1 a
    exact (t36_finiteDefect_eq_column M pi w.1 a).trans hzero
  · intro hshort
    apply (massStableRow_iff_defects M pi).mpr
    intro w a
    let f : (Fin m → ℝ) →ₗ[ℝ] ℝ := t36FiniteRowPairing pi
    have hf :
        ∀ v : List (Fin q), v.length ≤ m - 1 →
          f (Matrix.mulVec (wordMatrixList M v)
            (riskDefectVector M a)) = 0 := by
      intro v hv
      have hval : T36DefectPolynomialValue M pi v a = 0 :=
        hshort ⟨v, hv⟩ a
      rw [t36_finiteDefect_eq_column M pi v a] at hval
      change pi ⬝ᵥ Matrix.mulVec (wordMatrixList M v)
        (riskDefectVector M a) = 0
      exact hval
    have hall :=
      forall_word_of_forall_short_word M
        (riskDefectVector M a) f hf w
    change pi ⬝ᵥ Matrix.mulVec (wordMatrixList M w)
      (riskDefectVector M a) = 0 at hall
    exact hall

/-- Theorem 36, Case 2, expressed using only defect tests at words
of length at most m - 1 and a stationary unit-mass row. -/
theorem t36_caseTwoSentence_iff_stationary_short {q m : ℕ}
    (I : T36InputCode q m) :
    T36CaseTwoSentence I ↔
      ∃ pi : Fin m → ℝ,
        Matrix.vecMul pi
            (t36AverageMatrix
              (decodeAlgebraicMatrixFamily I.entries.entries)) = pi ∧
          RowMass pi = 1 ∧
          ∀ w : BoundedSupportWord q (m - 1), ∀ a : Fin q,
            T36DefectPolynomialValue
              (decodeAlgebraicMatrixFamily I.entries.entries)
              pi w.1 a = 0 := by
  rw [t36_caseTwoSentence_iff_stationary]
  constructor
  · rintro ⟨pi, hfixed, hmass, hstable⟩
    exact ⟨pi, hfixed, hmass,
      (t36_massStableRow_iff_shortDefects
        (decodeAlgebraicMatrixFamily I.entries.entries) pi).mp hstable⟩
  · rintro ⟨pi, hfixed, hmass, hshort⟩
    exact ⟨pi, hfixed, hmass,
      (t36_massStableRow_iff_shortDefects
        (decodeAlgebraicMatrixFamily I.entries.entries) pi).mpr hshort⟩

/-- The normalized letter average over an arbitrary field. -/
def t36StationaryAverage {q m : ℕ} {K : Type*} [Field K]
    (M : Fin q → Matrix (Fin m) (Fin m) K) :
    Matrix (Fin m) (Fin m) K :=
  ((q : K)⁻¹) • ∑ a : Fin q, M a

/-- Word products over an arbitrary field, in letter order. -/
def t36StationaryWordMatrix {q m : ℕ} {K : Type*} [Field K]
    (M : Fin q → Matrix (Fin m) (Fin m) K)
    (w : List (Fin q)) : Matrix (Fin m) (Fin m) K :=
  (w.map M).prod

/-- The defect column W (I - M_a) 1 associated with a word and letter. -/
def t36StationaryDefectColumn {q m : ℕ} {K : Type*} [Field K]
    (M : Fin q → Matrix (Fin m) (Fin m) K)
    (w : List (Fin q)) (a : Fin q) : Fin m → K :=
  Matrix.mulVec (t36StationaryWordMatrix M w)
    (fun i => 1 - ∑ j : Fin m, M a i j)

/-- The finite affine equation list. The first m pairs are columns
of P - I with right-hand side zero, followed by the all-ones
unit-mass equation with right-hand side one, then every bounded
word-defect column with right-hand side zero. This is the finite
linear system associated with Theorem 36, Case 2. -/
def t36StationaryEquations {q m : ℕ} {K : Type*} [Field K]
    (M : Fin q → Matrix (Fin m) (Fin m) K) :
    List ((Fin m → K) × K) :=
  (List.finRange m).map (fun j =>
      ((fun i => t36StationaryAverage M i j -
        (if i = j then (1 : K) else 0)), (0 : K))) ++
    [((fun _ : Fin m => (1 : K)), (1 : K))] ++
  (t36WordsUpTo (q := q) (m - 1)).flatMap (fun w =>
    (List.finRange q).map (fun a =>
      (t36StationaryDefectColumn M w a, (0 : K))))

/-- Coefficient rows, in the same order as the affine equation list. -/
def t36StationaryRows {q m : ℕ} {K : Type*} [Field K]
    (M : Fin q → Matrix (Fin m) (Fin m) K) : List (Fin m → K) :=
  (t36StationaryEquations M).map Prod.fst

/-- Right-hand sides aligned with the coefficient rows. -/
def t36StationaryTargets {q m : ℕ} {K : Type*} [Field K]
    (M : Fin q → Matrix (Fin m) (Fin m) K) : List K :=
  (t36StationaryEquations M).map Prod.snd

/-- A row solves every equation of the finite affine system. -/
def T36StationaryFiniteSystem {q m : ℕ} {K : Type*} [Field K]
    (M : Fin q → Matrix (Fin m) (Fin m) K)
    (pi : Fin m → K) : Prop :=
  ∀ equation, equation ∈ t36StationaryEquations M →
    pi ⬝ᵥ equation.1 = equation.2

private theorem t36_stationaryColumn_mem {q m : ℕ}
    {K : Type*} [Field K]
    (M : Fin q → Matrix (Fin m) (Fin m) K) (j : Fin m) :
    ((fun i : Fin m => t36StationaryAverage M i j -
      (if i = j then (1 : K) else 0)), (0 : K)) ∈
      t36StationaryEquations M := by
  unfold t36StationaryEquations
  apply List.mem_append.mpr
  left
  apply List.mem_append.mpr
  left
  exact List.mem_map.mpr ⟨j, by simp, rfl⟩

private theorem t36_stationaryMass_mem {q m : ℕ}
    {K : Type*} [Field K]
    (M : Fin q → Matrix (Fin m) (Fin m) K) :
    ((fun _ : Fin m => (1 : K)), (1 : K)) ∈
      t36StationaryEquations M := by
  unfold t36StationaryEquations
  apply List.mem_append.mpr
  left
  apply List.mem_append.mpr
  right
  simp

private theorem t36_stationaryDefect_mem {q m : ℕ}
    {K : Type*} [Field K]
    (M : Fin q → Matrix (Fin m) (Fin m) K)
    (w : List (Fin q)) (hw : w.length ≤ m - 1) (a : Fin q) :
    (t36StationaryDefectColumn M w a, (0 : K)) ∈
      t36StationaryEquations M := by
  unfold t36StationaryEquations
  apply List.mem_append.mpr
  right
  apply List.mem_flatMap.mpr
  refine ⟨w, t36WordsUpTo_complete (q := q) (m - 1) w hw, ?_⟩
  exact List.mem_map.mpr ⟨a, by simp, rfl⟩

/-- The coefficient column P - I gives the corresponding coordinate
of the row-stationarity equation. -/
private theorem t36_stationaryColumn_iff {q m : ℕ}
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (pi : Fin m → ℝ) (j : Fin m) :
    pi ⬝ᵥ (fun i : Fin m => t36StationaryAverage M i j -
      (if i = j then (1 : ℝ) else 0)) = 0 ↔
      Matrix.vecMul pi (t36AverageMatrix M) j = pi j := by
  change
    (∑ i : Fin m, pi i *
      (t36AverageMatrix M i j -
        (if i = j then (1 : ℝ) else 0))) = 0 ↔
    (∑ i : Fin m, pi i * t36AverageMatrix M i j) = pi j
  simp only [mul_sub, Finset.sum_sub_distrib]
  have hdiag :
      (∑ i : Fin m, pi i *
        (if i = j then (1 : ℝ) else 0)) = pi j := by
    simp
  rw [hdiag]
  exact sub_eq_zero

/-- Pairing with the all-ones row is exactly total row mass. -/
private theorem t36_stationaryMass_iff {m : ℕ}
    (pi : Fin m → ℝ) :
    pi ⬝ᵥ (fun _ : Fin m => (1 : ℝ)) = 1 ↔
      RowMass pi = 1 := by
  simp only [dotProduct, mul_one, RowMass]

/-- The real specialization of the computably constructed affine
system is equivalent to stationarity, unit mass, and the finite
defect conditions of Theorem 36. -/
theorem t36_stationaryFiniteSystem_iff_conditions {q m : ℕ}
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (pi : Fin m → ℝ) :
    T36StationaryFiniteSystem M pi ↔
      Matrix.vecMul pi (t36AverageMatrix M) = pi ∧
        RowMass pi = 1 ∧ CaseTwoPolynomialConditions M pi := by
  constructor
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · funext j
      exact (t36_stationaryColumn_iff M pi j).mp
        (h _ (t36_stationaryColumn_mem M j))
    · exact (t36_stationaryMass_iff pi).mp
        (h _ (t36_stationaryMass_mem M))
    · intro w a
      have hcol :
          pi ⬝ᵥ t36StationaryDefectColumn M w.1 a = 0 :=
        h _ (t36_stationaryDefect_mem M w.1 w.2 a)
      exact (t36_finiteDefect_eq_column M pi w.1 a).trans hcol
  · rintro ⟨hfixed, hmass, hshort⟩
    intro equation he
    unfold t36StationaryEquations at he
    rcases List.mem_append.mp he with hleft | hright
    · rcases List.mem_append.mp hleft with hcol | hunit
      · obtain ⟨j, _hj, heq⟩ := List.mem_map.mp hcol
        rw [← heq]
        exact (t36_stationaryColumn_iff M pi j).mpr
          (congrFun hfixed j)
      · have heq :
            equation = ((fun _ : Fin m => (1 : ℝ)), (1 : ℝ)) := by
          simpa using hunit
        rw [heq]
        exact (t36_stationaryMass_iff pi).mpr hmass
    · obtain ⟨w, hw, hword⟩ := List.mem_flatMap.mp hright
      obtain ⟨a, _ha, heq⟩ := List.mem_map.mp hword
      rw [← heq]
      have hval : T36DefectPolynomialValue M pi w a = 0 :=
        hshort ⟨w, t36WordsUpTo_length_le (q := q) (m - 1) hw⟩ a
      rw [t36_finiteDefect_eq_column M pi w a] at hval
      exact hval

/-- The finite affine system is solvable exactly when the stationary
short-word conditions have a real solution. -/
theorem t36_stationaryFiniteSystem_exists_iff {q m : ℕ}
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ) :
    (∃ pi : Fin m → ℝ, T36StationaryFiniteSystem M pi) ↔
      ∃ pi : Fin m → ℝ,
        Matrix.vecMul pi (t36AverageMatrix M) = pi ∧
          RowMass pi = 1 ∧ CaseTwoPolynomialConditions M pi := by
  constructor
  · rintro ⟨pi, hpi⟩
    exact ⟨pi, (t36_stationaryFiniteSystem_iff_conditions M pi).mp hpi⟩
  · rintro ⟨pi, hpi⟩
    exact ⟨pi, (t36_stationaryFiniteSystem_iff_conditions M pi).mpr hpi⟩

/-- On a certified input, Theorem 36, Case 2, is equivalent to
solvability of the finite affine stationary system. -/
theorem t36_caseTwoSentence_iff_stationaryFiniteSystem {q m : ℕ}
    (I : T36InputCode q m) :
    T36CaseTwoSentence I ↔
      ∃ pi : Fin m → ℝ,
        T36StationaryFiniteSystem
          (decodeAlgebraicMatrixFamily I.entries.entries) pi := by
  calc
    T36CaseTwoSentence I ↔
        (∃ pi : Fin m → ℝ,
          Matrix.vecMul pi
              (t36AverageMatrix
                (decodeAlgebraicMatrixFamily I.entries.entries)) = pi ∧
            RowMass pi = 1 ∧
            CaseTwoPolynomialConditions
              (decodeAlgebraicMatrixFamily I.entries.entries) pi) :=
      t36_caseTwoSentence_iff_stationary_short I
    _ ↔ ∃ pi : Fin m → ℝ,
          T36StationaryFiniteSystem
            (decodeAlgebraicMatrixFamily I.entries.entries) pi :=
      (t36_stationaryFiniteSystem_exists_iff
        (decodeAlgebraicMatrixFamily I.entries.entries)).symm

end Agafonov

#print axioms Agafonov.t36_massStableRow_iff_shortDefects
#print axioms Agafonov.t36_caseTwoSentence_iff_stationary_short
#print axioms Agafonov.t36_stationaryFiniteSystem_iff_conditions
#print axioms Agafonov.t36_stationaryFiniteSystem_exists_iff
#print axioms Agafonov.t36_caseTwoSentence_iff_stationaryFiniteSystem
