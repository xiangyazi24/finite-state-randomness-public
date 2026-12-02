import Agafonov.MatrixNormality.T36ETRSyntax
import Agafonov.MatrixNormality.T36ETRFold
import Agafonov.MatrixNormality.T36ETRPolynomials
import Agafonov.MatrixNormality.T36SupportTable
import Agafonov.MatrixNormality.T36PolynomialConditions
import Agafonov.MatrixNormality.WordRiskCompensation

/-!
# Computable defect polynomials for Theorem 36

The short-word defect in Bienvenu--Cifuentes--Gimbert,
Theorem 36 (arXiv:2604.12457v1, pp. 33--35), pairs the
word-transformed eigenrow with the one-letter mass-defect
vector. The nested sums below are expression trees, rather
than normalized multivariate polynomials. Enumeration of
short words uses the constructive finite word list.
-/

namespace Agafonov

open scoped BigOperators

/-- A valuation assigns decoded algebraic entries to all matrix
variables, in the letter-major and row-major indexing. -/
def T36EntryVariableAssignment {q m : ℕ}
    (C : AlgebraicMatrixFamilyCode q m)
    (v : Fin (T36MatrixEntryVars q m) → ℝ) : Prop :=
  ∀ a : Fin q, ∀ i : Fin m, ∀ j : Fin m,
    v (t36EntryVar (t36EntryIndex a i j)) = (C a i j).decode

/-- The expression tree of the one-step defect
sum_i (sum_k x_k W_ki) * (1 - sum_j M_aij).
The order of the indices is the order of the original
polynomial expression in Theorem 36. -/
def t36DefectPoly {q m : ℕ}
    (W : Matrix (Fin m) (Fin m)
      (T36Poly (T36MatrixEntryVars q m)))
    (a : Fin q) :
    T36Poly (T36MatrixEntryVars q m) :=
  T36Poly.sumFin m (fun i =>
    T36Poly.mul
      (T36Poly.sumFin m (fun k =>
        T36Poly.mul (.var (t36EigenrowVar k)) (W k i)))
      (T36Poly.sub (.const 1)
        (T36Poly.sumFin m (fun j =>
          .var (t36EntryVar (t36EntryIndex a i j))))))

/-- Evaluating the tree gives the corresponding one-step mass
defect for the decoded word matrix (Theorem 36). -/
theorem t36DefectPolynomial_eval {q m : ℕ}
    (C : AlgebraicMatrixFamilyCode q m)
    (w : List (Fin q))
    (v : Fin (T36MatrixEntryVars q m) → ℝ)
    (W : Matrix (Fin m) (Fin m)
      (T36Poly (T36MatrixEntryVars q m)))
    (hW : W.map (fun p => p.eval v) =
      wordMatrixList (decodeAlgebraicMatrixFamily C) w)
    (x : Fin m → ℝ)
    (hx : ∀ i, v (t36EigenrowVar i) = x i)
    (hEntries : T36EntryVariableAssignment C v)
    (a : Fin q) :
    (t36DefectPoly W a).eval v =
      T36DefectPolynomialValue (decodeAlgebraicMatrixFamily C) x w a := by
  have hW' (i j : Fin m) :
      (W i j).eval v =
        wordMatrixList (decodeAlgebraicMatrixFamily C) w i j := by
    have h := congrArg
      (fun A : Matrix (Fin m) (Fin m) ℝ => A i j) hW
    simpa only [Matrix.map_apply] using h
  have hEntry (b : Fin q) (i j : Fin m) :
      v (t36EntryVar (t36EntryIndex b i j)) = (C b i j).decode :=
    hEntries b i j
  calc
    (t36DefectPoly W a).eval v =
        ∑ i : Fin m,
          ((∑ k : Fin m, v (t36EigenrowVar k) * (W k i).eval v) *
            (1 - ∑ j : Fin m,
              v (t36EntryVar (t36EntryIndex a i j)))) := by
      simp [t36DefectPoly, T36Poly.eval_sumFin]
    _ = ∑ i : Fin m,
          ((∑ k : Fin m,
            x k * wordMatrixList (decodeAlgebraicMatrixFamily C) w k i) *
              (1 - ∑ j : Fin m, (C a i j).decode)) := by
      simp only [hx, hW', hEntry]
    _ = T36DefectPolynomialValue
          (decodeAlgebraicMatrixFamily C) x w a := by
      simp [T36DefectPolynomialValue, riskDefectVector,
        Matrix.vecMul, dotProduct, decodeAlgebraicMatrixFamily]

/-- All words in the short-word span, with their length certificates,
enumerated without classical finite-type selection. -/
def t36BoundedSupportWordList {q m : ℕ} :
    List (BoundedSupportWord q (m - 1)) :=
  (t36WordsUpTo (q := q) (m - 1)).attach.map
    (fun u => ⟨u.1, t36WordsUpTo_length_le (m - 1) u.2⟩)

/-- Every word of length at most m - 1 appears in the finite list. -/
theorem t36BoundedSupportWordList_contains {q m : ℕ}
    (w : BoundedSupportWord q (m - 1)) :
    w ∈ t36BoundedSupportWordList (q := q) (m := m) := by
  have hw :
      w.1 ∈ t36WordsUpTo (q := q) (m - 1) :=
    t36WordsUpTo_complete (m - 1) w.1 w.2
  unfold t36BoundedSupportWordList
  apply List.mem_map.mpr
  refine ⟨⟨w.1, hw⟩, ?_, ?_⟩
  · simp
  · apply Subtype.ext
    rfl

/-- All short-word/letter pairs tested by Cases 1 and 2. -/
def t36DefectPairList {q m : ℕ} :
    List (BoundedSupportWord q (m - 1) × Fin q) :=
  (t36BoundedSupportWordList (q := q) (m := m)).flatMap fun w =>
    (List.ofFn (fun a : Fin q => a)).map fun a => (w, a)

/-- Each bounded word and letter occur as a test pair. -/
theorem t36DefectPairList_contains {q m : ℕ}
    (w : BoundedSupportWord q (m - 1)) (a : Fin q) :
    (w, a) ∈ t36DefectPairList (q := q) (m := m) := by
  apply List.mem_flatMap.mpr
  refine ⟨w, t36BoundedSupportWordList_contains w, ?_⟩
  apply List.mem_map.mpr
  exact ⟨a, List.mem_ofFn.mpr ⟨a, rfl⟩, rfl⟩

/-- Negation of a polynomial tree evaluates to the negated value. -/
theorem t36PolyEval_neg {n : ℕ}
    (v : Fin n → ℝ) (p : T36Poly n) :
    (T36Poly.neg p).eval v = -p.eval v :=
  T36Poly.eval_neg p v

end Agafonov

#print axioms Agafonov.t36DefectPolynomial_eval
#print axioms Agafonov.t36BoundedSupportWordList_contains
#print axioms Agafonov.t36DefectPairList_contains
#print axioms Agafonov.t36PolyEval_neg
