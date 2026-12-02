import Agafonov.MatrixNormality.RiskDefectIdentity
import Agafonov.MatrixNormality.WordSpanStabilization
import Mathlib.Tactic.Ring

/-!
# Finite short-word tests for vanishing risk

For a nonnegative initial row and entrywise nonnegative letter matrices,
every row reached by a word is nonnegative. If its mass is zero, the row
itself is zero, so all its linear mass defects vanish automatically; the
normalized-risk condition is therefore imposed only on positive-mass
words. On positive-mass rows, the compiled risk-defect identity and
positive scaling invariance identify zero normalized risk with vanishing
of every defect functional.

The row action is converted to the column action of the finite-span
theorem by transposing the matrices and reversing the word. The resulting
linear-functional reduction gives the exact cutoff m - 1.

This is the finite Case 2 risk test in Theorem 36 of Bienvenu,
Cifuentes, and Gimbert, arXiv:2604.12457v1, pp. 33--35.
-/

namespace Agafonov

open scoped BigOperators

/-- The linear functional obtained by pairing a variable column with a
fixed defect vector. This is the functional used in the finite-span
reduction of Theorem 36, pp. 34:01--34:33. -/
private def rowPairingFunctional {m : ℕ} (u : Fin m → ℝ) :
    (Fin m → ℝ) →ₗ[ℝ] ℝ where
  toFun := fun z => z ⬝ᵥ u
  map_add' := by
    intro z z'
    simp only [dotProduct, Pi.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' := by
    intro c z
    simp only [dotProduct, Pi.smul_apply, smul_eq_mul]
    change
      (∑ i : Fin m, (c * z i) * u i) =
        c * (∑ i : Fin m, z i * u i)
    calc
      _ = ∑ i : Fin m, c * (z i * u i) := by
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = c * (∑ i : Fin m, z i * u i) := by
        rw [Finset.mul_sum]

/-- Transposing every letter matrix and reversing the word transposes
the full word product. This is the matrix identity behind the
row-to-column conversion in Theorem 36, p. 34. -/
private theorem wordMatrixList_transpose_reverse {q m : ℕ}
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (w : List (Fin q)) :
    wordMatrixList (fun a => Matrix.transpose (M a)) w.reverse =
      Matrix.transpose (wordMatrixList M w) := by
  induction w with
  | nil =>
      simp [wordMatrixList]
  | cons a w ih =>
      rw [List.reverse_cons, wordMatrixList_append, ih]
      rw [wordMatrixList_cons M a w, Matrix.transpose_mul]
      simp [wordMatrixList]

/-- A row action is the transpose of the column action for the
transposed, reversed word. This is the row-oriented form of the
finite-dimensional orbit conversion in Theorem 36, p. 34. -/
private theorem row_mulVec_transpose {q m : ℕ}
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (x : Fin m → ℝ) (w : List (Fin q)) :
    Matrix.mulVec
        (wordMatrixList (fun a => Matrix.transpose (M a)) w.reverse) x =
      Matrix.vecMul x (wordMatrixList M w) := by
  rw [wordMatrixList_transpose_reverse]
  exact Matrix.mulVec_transpose _ _

/-- If a row has nonnegative coordinates and zero mass, it is the zero
row. This handles the zero-mass boundary case in the Case 2 risk test
of Theorem 36, pp. 33--35. -/
private theorem row_eq_zero_of_mass_eq_zero {m : ℕ}
    (y : Fin m → ℝ) (hy : NonnegRow y)
    (hmass : RowMass y = 0) :
    y = 0 := by
  funext i
  have hi : y i ≤ RowMass y := by
    change y i ≤ ∑ j : Fin m, y j
    exact Finset.single_le_sum
      (fun j _ => hy j) (Finset.mem_univ i)
  rw [hmass] at hi
  exact le_antisymm hi (hy i)

/-- The mass of a nonnegative row is nonnegative, as used for the
zero-mass branch of Theorem 36, pp. 33--35. -/
private theorem rowMass_nonneg_of_nonneg {m : ℕ}
    (y : Fin m → ℝ) (hy : NonnegRow y) :
    0 ≤ RowMass y := by
  change 0 ≤ ∑ i : Fin m, y i
  exact Finset.sum_nonneg (fun i _ => hy i)

/-- Every row reached from a nonnegative row by a word of nonnegative
matrices is nonnegative. This supplies the orbit invariant used in
Theorem 36, Case 2, pp. 33--35. -/
private theorem rowWord_nonneg {q m : ℕ}
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (hM : ∀ a i j, 0 ≤ M a i j)
    (x : Fin m → ℝ) (hx : NonnegRow x)
    (w : List (Fin q)) :
    NonnegRow (Matrix.vecMul x (wordMatrixList M w)) := by
  intro j
  change 0 ≤ ∑ i : Fin m, x i * wordMatrixList M w i j
  exact Finset.sum_nonneg (fun i _ =>
    mul_nonneg (hx i) (wordMatrixList_nonneg M hM w i j))

/-- On a positive-mass nonnegative row, zero risk of the normalized
row is equivalent to vanishing of the unnormalized defect functionals.
The proof uses positive scaling invariance of word risk and the
risk-defect identity from Theorem 36, pp. 33--35. -/
theorem wordRisk_normalized_eq_zero_iff_wordDefects_zero {q m : ℕ}
    (hq : 0 < q)
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (hM : ∀ a i j, 0 ≤ M a i j)
    (hsf : SuperfairRows M)
    (y : Fin m → ℝ) (hy : NonnegRow y)
    (hypos : 0 < RowMass y) :
    wordRisk M ((RowMass y)⁻¹ • y) = 0 ↔
      ∀ a : Fin q, y ⬝ᵥ riskDefectVector M a = 0 := by
  rw [wordRisk_smul hq M y (RowMass y)⁻¹ (inv_pos.mpr hypos)]
  exact wordRisk_eq_zero_iff_all_wordDefects_zero
    hq M hM hsf y hy hypos

/-- Finite-span stabilization applies to row-word defect functionals.
The transpose-and-reverse conversion makes the row orbit
x * wordMatrixList M w a column orbit for the transposed family, so
vanishing for words of length at most m - 1 implies vanishing for all
words. This is the linear-functional consequence of Theorem 36,
p. 34:01--34:33. -/
private theorem rowDefect_all_words_of_short {q m : ℕ}
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (x u : Fin m → ℝ)
    (hshort : ∀ w : List (Fin q), w.length ≤ m - 1 →
      Matrix.vecMul x (wordMatrixList M w) ⬝ᵥ u = 0) :
    ∀ w : List (Fin q),
      Matrix.vecMul x (wordMatrixList M w) ⬝ᵥ u = 0 := by
  let MT : Fin q → Matrix (Fin m) (Fin m) ℝ :=
    fun a => Matrix.transpose (M a)
  let f : (Fin m → ℝ) →ₗ[ℝ] ℝ := rowPairingFunctional u
  have hshort' :
      ∀ v : List (Fin q), v.length ≤ m - 1 →
        f (Matrix.mulVec (wordMatrixList MT v) x) = 0 := by
    intro v hv
    have hlen : (v.reverse).length ≤ m - 1 := by
      simpa using hv
    have h := hshort v.reverse hlen
    have hconv := row_mulVec_transpose M x (v.reverse)
    rw [List.reverse_reverse] at hconv
    rw [← hconv] at h
    change
      (Matrix.mulVec
        (wordMatrixList (fun a => Matrix.transpose (M a)) v) x)
        ⬝ᵥ u = 0
    exact h
  have hall := forall_word_of_forall_short_word MT x f hshort'
  intro w
  have h := hall w.reverse
  change
    (Matrix.mulVec
      (wordMatrixList (fun a => Matrix.transpose (M a)) w.reverse) x)
      ⬝ᵥ u = 0 at h
  have hconv := row_mulVec_transpose M x w
  rw [hconv] at h
  exact h

/-- The Case 2 risk condition along the entire reachable row orbit is
equivalent to the finite family of linear defect tests on words of
length at most m - 1.

The risk condition quantifies only over words whose reached row has
positive mass, since only those rows can be normalized. If a reached
row has zero mass, nonnegativity forces it to be the zero row; its
defect tests are then automatically zero. Thus the finite test still
quantifies over all short words, including zero-mass words.

This is the short-word risk characterization in Theorem 36 of
Bienvenu, Cifuentes, and Gimbert, arXiv:2604.12457v1, pp. 33--35. -/
theorem caseTwo_riskZero_iff_shortWordDefects {q m : ℕ}
    (hq : 0 < q)
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (hM : ∀ a i j, 0 ≤ M a i j)
    (hsf : SuperfairRows M)
    (x : Fin m → ℝ) (hx : NonnegRow x) :
    (∀ w : List (Fin q),
      0 < RowMass (Matrix.vecMul x (wordMatrixList M w)) →
        wordRisk M
          ((RowMass (Matrix.vecMul x (wordMatrixList M w)))⁻¹ •
            Matrix.vecMul x (wordMatrixList M w)) = 0) ↔
    (∀ w : List (Fin q), w.length ≤ m - 1 →
      ∀ a : Fin q,
        Matrix.vecMul x (wordMatrixList M w) ⬝ᵥ
          riskDefectVector M a = 0) := by
  constructor
  · intro hrisk w _hw a
    let y : Fin m → ℝ := Matrix.vecMul x (wordMatrixList M w)
    have hy : NonnegRow y := rowWord_nonneg M hM x hx w
    change y ⬝ᵥ riskDefectVector M a = 0
    by_cases hpos : 0 < RowMass y
    · have hr : wordRisk M ((RowMass y)⁻¹ • y) = 0 := by
        exact hrisk w (by simpa [y] using hpos)
      exact (wordRisk_normalized_eq_zero_iff_wordDefects_zero
        hq M hM hsf y hy hpos).mp hr a
    · have hmass : RowMass y = 0 :=
        le_antisymm (le_of_not_gt hpos) (rowMass_nonneg_of_nonneg y hy)
      have hyzero := row_eq_zero_of_mass_eq_zero y hy hmass
      simp [hyzero]
  · intro hshort w hpos
    let y : Fin m → ℝ := Matrix.vecMul x (wordMatrixList M w)
    have hy : NonnegRow y := rowWord_nonneg M hM x hx w
    have hdef : ∀ a : Fin q, y ⬝ᵥ riskDefectVector M a = 0 := by
      intro a
      exact rowDefect_all_words_of_short M x (riskDefectVector M a)
        (fun v hv => hshort v hv a) w
    change wordRisk M ((RowMass y)⁻¹ • y) = 0
    exact (wordRisk_normalized_eq_zero_iff_wordDefects_zero
      hq M hM hsf y hy hpos).mpr hdef

end Agafonov

#print axioms Agafonov.wordRisk_normalized_eq_zero_iff_wordDefects_zero
#print axioms Agafonov.caseTwo_riskZero_iff_shortWordDefects
