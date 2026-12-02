import Agafonov.MatrixNormality.T36Poly
import Agafonov.MatrixNormality.T36ETRFold
import Agafonov.MatrixNormality.T36ETRSyntax
import Agafonov.MatrixNormality.WordRiskCompensation
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Computable polynomial word matrices for Theorem 36

For each letter, entries of its expression-tree matrix are the
variables encoding the corresponding algebraic matrix entries.
The word matrix is constructed recursively in left-to-right
multiplication order. Its evaluation gives the decoded word matrix,
as required in Theorem 36 of Bienvenu, Cifuentes, and Gimbert,
arXiv:2604.12457v1, pp. 33--35.
-/

namespace Agafonov

/-- The row-major entry-index encoding is bounded by the total number
of letter-matrix entries, as used in the polynomial encoding of
Theorem 36 of Bienvenu, Cifuentes, and Gimbert,
arXiv:2604.12457v1. -/
private theorem t36EntryInnerBound {m : ℕ} (i j : Fin m) :
    i.val * m + j.val < m * m := by
  calc
    i.val * m + j.val < i.val * m + m :=
      Nat.add_lt_add_left j.isLt _
    _ = (i.val + 1) * m := by
      rw [Nat.add_mul]
      simp
    _ ≤ m * m :=
      Nat.mul_le_mul_right m (Nat.succ_le_of_lt i.isLt)

/-- The arithmetic row-major entry-index encoding is injective:
successive quotient/remainder blocks recover the letter, row, and
column. This is the variable-separation property used in the
polynomial encoding of Theorem 36 of Bienvenu, Cifuentes, and Gimbert,
arXiv:2604.12457v1. -/
theorem t36EntryIndex_injective {q m : ℕ} :
    Function.Injective
      (fun p : Fin q × (Fin m × Fin m) =>
        t36EntryIndex p.1 p.2.1 p.2.2) := by
  intro x y h
  rcases x with ⟨a, i, j⟩
  rcases y with ⟨a', i', j'⟩
  have hidx := congrArg Fin.val h
  change
    a.val * (m * m) + i.val * m + j.val =
      a'.val * (m * m) + i'.val * m + j'.val at hidx
  have hleftInner : i.val * m + j.val < m * m :=
    t36EntryInnerBound i j
  have hrightInner : i'.val * m + j'.val < m * m :=
    t36EntryInnerBound i' j'
  have hnotlt : ¬ a.val < a'.val := by
    intro hlt
    have hsmall :
        a.val * (m * m) + i.val * m + j.val <
          (a.val + 1) * (m * m) := by
      calc
        a.val * (m * m) + i.val * m + j.val =
            a.val * (m * m) + (i.val * m + j.val) :=
          Nat.add_assoc _ _ _
        _ < a.val * (m * m) + (m * m) :=
          Nat.add_lt_add_left hleftInner _
        _ = (a.val + 1) * (m * m) := by
          rw [Nat.add_mul]
          simp
    have hmiddle :
        (a.val + 1) * (m * m) ≤ a'.val * (m * m) :=
      Nat.mul_le_mul_right (m * m) (Nat.succ_le_of_lt hlt)
    have hlarge :
        a'.val * (m * m) ≤
          a'.val * (m * m) + i'.val * m + j' := by
      omega
    have hstrict :
        a.val * (m * m) + i.val * m + j.val <
          a'.val * (m * m) + i'.val * m + j' :=
      lt_of_lt_of_le hsmall (le_trans hmiddle hlarge)
    exact (ne_of_lt hstrict) hidx
  have hnotgt : ¬ a'.val < a.val := by
    intro hlt
    have hsmall :
        a'.val * (m * m) + i'.val * m + j'.val <
          (a'.val + 1) * (m * m) := by
      calc
        a'.val * (m * m) + i'.val * m + j'.val =
            a'.val * (m * m) + (i'.val * m + j'.val) :=
          Nat.add_assoc _ _ _
        _ < a'.val * (m * m) + (m * m) :=
          Nat.add_lt_add_left hrightInner _
        _ = (a'.val + 1) * (m * m) := by
          rw [Nat.add_mul]
          simp
    have hmiddle :
        (a'.val + 1) * (m * m) ≤ a.val * (m * m) :=
      Nat.mul_le_mul_right (m * m) (Nat.succ_le_of_lt hlt)
    have hlarge :
        a.val * (m * m) ≤
          a.val * (m * m) + i.val * m + j := by
      omega
    have hstrict :
        a'.val * (m * m) + i'.val * m + j'.val <
          a.val * (m * m) + i.val * m + j :=
      lt_of_lt_of_le hsmall (le_trans hmiddle hlarge)
    exact (ne_of_lt hstrict) hidx.symm
  have hae : a.val = a'.val := by omega
  have hidxAssoc :
      a.val * (m * m) + (i.val * m + j.val) =
        a'.val * (m * m) + (i'.val * m + j'.val) := by
    simpa only [Nat.add_assoc] using hidx
  have hidxAssoc' := hidxAssoc
  rw [hae] at hidxAssoc'
  have hrest : i.val * m + j.val = i'.val * m + j'.val :=
    Nat.add_left_cancel hidxAssoc'
  have hnotltRow : ¬ i.val < i'.val := by
    intro hlt
    have hsmall :
        i.val * m + j.val < (i.val + 1) * m := by
      calc
        i.val * m + j.val < i.val * m + m :=
          Nat.add_lt_add_left j.isLt _
        _ = (i.val + 1) * m := by
          rw [Nat.add_mul]
          simp
    have hmiddle :
        (i.val + 1) * m ≤ i'.val * m :=
      Nat.mul_le_mul_right m (Nat.succ_le_of_lt hlt)
    have hlarge : i'.val * m ≤ i'.val * m + j'.val := by
      omega
    have hstrict : i.val * m + j.val < i'.val * m + j'.val :=
      lt_of_lt_of_le hsmall (le_trans hmiddle hlarge)
    exact (ne_of_lt hstrict) hrest
  have hnotgtRow : ¬ i'.val < i.val := by
    intro hlt
    have hsmall :
        i'.val * m + j'.val < (i'.val + 1) * m := by
      calc
        i'.val * m + j'.val < i'.val * m + m :=
          Nat.add_lt_add_left j'.isLt _
        _ = (i'.val + 1) * m := by
          rw [Nat.add_mul]
          simp
    have hmiddle :
        (i'.val + 1) * m ≤ i.val * m :=
      Nat.mul_le_mul_right m (Nat.succ_le_of_lt hlt)
    have hlarge : i.val * m ≤ i.val * m + j.val := by
      omega
    have hstrict : i'.val * m + j'.val < i.val * m + j.val :=
      lt_of_lt_of_le hsmall (le_trans hmiddle hlarge)
    exact (ne_of_lt hstrict) hrest.symm
  have hie : i.val = i'.val := by omega
  have hrest' := hrest
  rw [hie] at hrest'
  have hje : j.val = j'.val := Nat.add_left_cancel hrest'
  have ha : a = a' := Fin.ext hae
  have hi : i = i' := Fin.ext hie
  have hj : j = j' := Fin.ext hje
  subst a'
  subst i'
  subst j'
  rfl

/-- The polynomial expression matrix for a letter, with a variable
at every encoded matrix-entry position (Theorem 36). -/
private def t36LetterMatrixPoly {q m : ℕ} (a : Fin q) :
    Matrix (Fin m) (Fin m)
      (T36Poly (T36MatrixEntryVars q m)) :=
  fun i j => .var (t36EntryVar (t36EntryIndex a i j))

/-- The computable ordered word matrix expression. The empty word
is the identity; a nonempty word is the leftmost letter matrix
multiplied by the expression for the remaining word (Theorem 36). -/
def t36WordMatrixPoly (q m : ℕ) :
    List (Fin q) →
      Matrix (Fin m) (Fin m)
        (T36Poly (T36MatrixEntryVars q m))
  | [] => T36Poly.matrixOne
  | a :: w =>
      T36Poly.matrixMul
        (t36LetterMatrixPoly (q := q) (m := m) a)
        (t36WordMatrixPoly q m w)

/-- A letter expression matrix evaluates to the corresponding
decoded real letter matrix (Theorem 36). -/
private theorem t36LetterMatrixPoly_eval {q m : ℕ}
    (C : AlgebraicMatrixFamilyCode q m)
    (v : Fin (T36MatrixEntryVars q m) → ℝ)
    (hv : ∀ a i j,
      v (t36EntryVar (t36EntryIndex a i j)) = (C a i j).decode)
    (a : Fin q) :
    (t36LetterMatrixPoly a).map (fun p => p.eval v) =
      decodeAlgebraicMatrixFamily C a := by
  ext i j
  change v (t36EntryVar (t36EntryIndex a i j)) = (C a i j).decode
  exact hv a i j

/-- Evaluating the recursive expression matrix recovers the
real matrix product of the word (Theorem 36). -/
theorem t36WordMatrixPoly_eval {q m : ℕ}
    (C : AlgebraicMatrixFamilyCode q m) (w : List (Fin q))
    (v : Fin (T36MatrixEntryVars q m) → ℝ)
    (hv : ∀ a i j,
      v (t36EntryVar (t36EntryIndex a i j)) = (C a i j).decode) :
    (t36WordMatrixPoly q m w).map (fun p => p.eval v) =
      wordMatrixList (decodeAlgebraicMatrixFamily C) w := by
  induction w with
  | nil =>
      change
        (T36Poly.matrixOne
          (n := T36MatrixEntryVars q m) (m := m)).map
            (fun p => p.eval v) =
          (1 : Matrix (Fin m) (Fin m) ℝ)
      exact T36Poly.eval_matrixOne v
  | cons a w ih =>
      change
        (T36Poly.matrixMul
          (t36LetterMatrixPoly (q := q) (m := m) a)
          (t36WordMatrixPoly q m w)).map (fun p => p.eval v) =
          decodeAlgebraicMatrixFamily C a *
            wordMatrixList (decodeAlgebraicMatrixFamily C) w
      rw [T36Poly.eval_matrixMul,
        t36LetterMatrixPoly_eval C v hv a, ih]

/-- Pointwise form of expression-tree word-matrix evaluation
(Theorem 36). -/
theorem t36WordMatrixPoly_eval_apply {q m : ℕ}
    (C : AlgebraicMatrixFamilyCode q m) (w : List (Fin q))
    (v : Fin (T36MatrixEntryVars q m) → ℝ)
    (hv : ∀ a i j,
      v (t36EntryVar (t36EntryIndex a i j)) = (C a i j).decode)
    (i j : Fin m) :
    ((t36WordMatrixPoly q m w).map (fun p => p.eval v)) i j =
      wordMatrixList (decodeAlgebraicMatrixFamily C) w i j :=
  congrArg (fun A : Matrix (Fin m) (Fin m) ℝ => A i j)
    (t36WordMatrixPoly_eval C w v hv)

end Agafonov

#print axioms Agafonov.t36EntryIndex
#print axioms Agafonov.t36EntryIndex_injective
#print axioms Agafonov.t36WordMatrixPoly
#print axioms Agafonov.t36WordMatrixPoly_eval
#print axioms Agafonov.t36WordMatrixPoly_eval_apply
