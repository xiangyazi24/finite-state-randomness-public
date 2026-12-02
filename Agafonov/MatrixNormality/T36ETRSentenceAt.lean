import Agafonov.MatrixNormality.T36ETRSyntax
import Agafonov.MatrixNormality.T36ETRFold
import Agafonov.MatrixNormality.T36ETRPolynomials
import Agafonov.MatrixNormality.T36ETREigenrow
import Agafonov.MatrixNormality.T36ETRWordPoly
import Agafonov.MatrixNormality.T36ETRDefectPoly
import Agafonov.MatrixNormality.T36ETRDefectFormulas
import Agafonov.MatrixNormality.T36FiniteDecisionSpec

/-!
# Closed existential-real sentences at a fixed support

The finite Case 1 and Case 2 predicates at a supplied support and
word are represented by closed existential-real sentences. The entries
are pinned by their algebraic isolating codes, while the remaining
variables encode a supported normalized eigenrow and its eigenvalue.
The generators assemble computable polynomial expression trees directly;
no MvPolynomial representation or classical enumeration is used in
formula generation. Only the semantic witness valuation uses
noncomputable choice, within the correctness proofs.
This is the fixed-witness translation in Theorem 36 of Bienvenu,
Cifuentes, and Gimbert, arXiv:2604.12457v1, pp. 33--35.
-/

namespace Agafonov

/-- Conjoin the committed algebraic entry encodings of an input code.
This is the entry layer of Theorem 36 of Bienvenu, Cifuentes, and
Gimbert, arXiv:2604.12457v1. -/
def t36EntryEncodingFormula {q m : ℕ}
    (I : T36InputCode q m) :
    T36ETRFormula (T36MatrixEntryVars q m) :=
  t36AndList (t36EntryEncodingList I)

/-- The entry formula specifies exactly the decoded matrix entries,
by the committed finite-fold theorem. This is the algebraic input
condition of Theorem 36 of Bienvenu, Cifuentes, and Gimbert,
arXiv:2604.12457v1. -/
theorem t36EntryEncodingFormula_eval_iff {q m : ℕ}
    (I : T36InputCode q m)
    (v : Fin (T36MatrixEntryVars q m) → ℝ) :
    T36ETREval (t36EntryEncodingFormula I) v ↔
      T36EntryVariableAssignment I.entries.entries v := by
  exact t36EntryEncodingList_eval I v

/-- Existentially close every free variable of a finite polynomial
formula, following the variable order of Theorem 36 of Bienvenu,
Cifuentes, and Gimbert, arXiv:2604.12457v1. -/
def t36CloseFormula : (n : ℕ) → T36ETRFormula n → T36ETRFormula 0
  | 0, φ => φ
  | n + 1, φ => t36CloseFormula n (.exists φ)

/-- Closing a formula is satisfiable exactly when some real valuation
satisfies its open form. This is the quantifier semantics used for
Theorem 36 of Bienvenu, Cifuentes, and Gimbert,
arXiv:2604.12457v1. -/
theorem t36CloseFormula_satisfiable_iff {n : ℕ}
    (φ : T36ETRFormula n) :
    T36ETRSatisfiable (t36CloseFormula n φ) ↔
      ∃ v : Fin n → ℝ, T36ETREval φ v := by
  induction n with
  | zero =>
      change T36ETREval φ (Fin.elim0) ↔
        ∃ v : Fin 0 → ℝ, T36ETREval φ v
      constructor
      · intro h
        exact ⟨Fin.elim0, h⟩
      · rintro ⟨v, h⟩
        have hv : v = Fin.elim0 := Subsingleton.elim _ _
        rw [hv] at h
        exact h
  | succ n ih =>
      change T36ETRSatisfiable
        (t36CloseFormula n (.exists φ)) ↔
          ∃ v : Fin (n + 1) → ℝ, T36ETREval φ v
      rw [ih]
      change (∃ v : Fin n → ℝ, ∃ r : ℝ,
        T36ETREval φ (Fin.cons r v)) ↔
          ∃ v : Fin (n + 1) → ℝ, T36ETREval φ v
      constructor
      · rintro ⟨v, r, h⟩
        exact ⟨Fin.cons r v, h⟩
      · rintro ⟨v, h⟩
        refine ⟨(fun i => v i.succ), v 0, ?_⟩
        have hv : Fin.cons (v 0) (fun i => v i.succ) = v := by
          funext i
          refine Fin.cases ?_ ?_ i
          · simp
          · intro j
            simp
        rw [hv]
        exact h

/-- Embed a letter, row, and column into the full ETR variable index.
This uses the committed row-major encoding for Theorem 36 of
Bienvenu, Cifuentes, and Gimbert, arXiv:2604.12457v1. -/
private def t36EntryKey {q m : ℕ}
    (t : T36EntryTriple q m) :
    Fin (T36MatrixEntryVars q m) :=
  t36EntryVar (t36EntryIndex t.1 t.2.1 t.2.2)

/-- Distinct entry triples occupy distinct polynomial variables, by
the row-major injection for Theorem 36 of Bienvenu, Cifuentes, and
Gimbert, arXiv:2604.12457v1. -/
private theorem t36EntryKey_injective {q m : ℕ} :
    Function.Injective (t36EntryKey (q := q) (m := m)) := by
  intro s t h
  have hv := congrArg Fin.val h
  change (t36EntryIndex s.1 s.2.1 s.2.2).val =
    (t36EntryIndex t.1 t.2.1 t.2.2).val at hv
  exact t36EntryIndex_injective (Fin.ext hv)

/-- A valuation encoding the decoded entries, an initial eigenrow,
and its eigenvalue. Existence tests separate the three variable
blocks without requiring a quotient-index inverse. This is the
witness valuation of Theorem 36 of Bienvenu, Cifuentes, and
Gimbert, arXiv:2604.12457v1. -/
noncomputable def t36WitnessValuation {q m : ℕ}
    (C : AlgebraicMatrixFamilyCode q m)
    (x : Fin m → ℝ) (ρ : ℝ) :
    Fin (T36MatrixEntryVars q m) → ℝ :=
  fun k =>
    if h : ∃ t : T36EntryTriple q m, t36EntryKey t = k then
      (C (Classical.choose h).1
        (Classical.choose h).2.1
        (Classical.choose h).2.2).decode
    else if h : ∃ i : Fin m, t36EigenrowVar i = k then
      x (Classical.choose h)
    else ρ

/-- The witness valuation assigns all algebraic entry variables
their decoded values, as required for Theorem 36 of Bienvenu,
Cifuentes, and Gimbert, arXiv:2604.12457v1. -/
theorem t36WitnessValuation_entries {q m : ℕ}
    (C : AlgebraicMatrixFamilyCode q m)
    (x : Fin m → ℝ) (ρ : ℝ) :
    T36EntryVariableAssignment C (t36WitnessValuation C x ρ) := by
  intro a i j
  have hk : ∃ t : T36EntryTriple q m,
      t36EntryKey t = t36EntryVar (t36EntryIndex a i j) :=
    ⟨(a, (i, j)), rfl⟩
  have hchosen : Classical.choose hk = (a, (i, j)) := by
    apply t36EntryKey_injective
    exact Classical.choose_spec hk
  simp only [t36WitnessValuation, dif_pos hk, hchosen]

/-- The row-variable block of the witness valuation is precisely the
chosen eigenrow in Theorem 36 of Bienvenu, Cifuentes, and Gimbert,
arXiv:2604.12457v1. -/
theorem t36WitnessValuation_eigenrow {q m : ℕ}
    (C : AlgebraicMatrixFamilyCode q m)
    (x : Fin m → ℝ) (ρ : ℝ) (i : Fin m) :
    t36WitnessValuation C x ρ (t36EigenrowVar i) = x i := by
  have hnotEntry : ¬ ∃ t : T36EntryTriple q m,
      t36EntryKey t = t36EigenrowVar i := by
    rintro ⟨t, ht⟩
    have hv := congrArg Fin.val ht
    change (t36EntryIndex t.1 t.2.1 t.2.2).val =
      q * m * m + i.val at hv
    have hlt : (t36EntryIndex t.1 t.2.1 t.2.2).val <
        q * m * m :=
      (t36EntryIndex t.1 t.2.1 t.2.2).isLt
    omega
  have hrow : ∃ j : Fin m,
      t36EigenrowVar (q := q) j = t36EigenrowVar (q := q) i :=
    ⟨i, rfl⟩
  have hchosen : Classical.choose hrow = i := by
    have hv := congrArg Fin.val (Classical.choose_spec hrow)
    change q * m * m + (Classical.choose hrow).val =
      q * m * m + i.val at hv
    exact Fin.ext (Nat.add_left_cancel hv)
  simp only [t36WitnessValuation, dif_neg hnotEntry,
    dif_pos hrow, hchosen]

/-- The final variable of the witness valuation is the chosen
eigenvalue in Theorem 36 of Bienvenu, Cifuentes, and Gimbert,
arXiv:2604.12457v1. -/
theorem t36WitnessValuation_eigenvalue {q m : ℕ}
    (C : AlgebraicMatrixFamilyCode q m)
    (x : Fin m → ℝ) (ρ : ℝ) :
    t36WitnessValuation C x ρ t36EigenvalueVar = ρ := by
  have hnotEntry : ¬ ∃ t : T36EntryTriple q m,
      t36EntryKey t = (t36EigenvalueVar : Fin (T36MatrixEntryVars q m)) := by
    rintro ⟨t, ht⟩
    have hv := congrArg Fin.val ht
    change (t36EntryIndex t.1 t.2.1 t.2.2).val =
      q * m * m + m at hv
    have hlt : (t36EntryIndex t.1 t.2.1 t.2.2).val <
        q * m * m :=
      (t36EntryIndex t.1 t.2.1 t.2.2).isLt
    omega
  have hnotRow : ¬ ∃ i : Fin m,
      t36EigenrowVar i =
        (t36EigenvalueVar : Fin (T36MatrixEntryVars q m)) := by
    rintro ⟨i, hi⟩
    have hv := congrArg Fin.val hi
    change q * m * m + i.val = q * m * m + m at hv
    omega
  simp only [t36WitnessValuation, dif_neg hnotEntry,
    dif_neg hnotRow]

/-- The common open sentence for a supplied support, word, and defect
condition. Its five conjuncts encode the fixed-witness system of
Theorem 36 of Bienvenu, Cifuentes, and Gimbert,
arXiv:2604.12457v1. -/
private def t36AtOpenETR {q m : ℕ}
    (I : T36InputCode q m) (F : Finset (Fin m))
    (w : List (Fin q))
    (D : T36ETRFormula (T36MatrixEntryVars q m)) :
    T36ETRFormula (T36MatrixEntryVars q m) :=
  .and (t36EntryEncodingFormula I)
    (.and (t36EigenrowFormula (t36WordMatrixPoly q m w) F)
      (.and (t36MassFormula (q := q) (m := m))
        (.and (t36NonnegRowFormula (q := q) (m := m)) D)))

/-- Under the committed evaluation theorems, the common open formula
is the entry assignment, eigenrow certificate, nonnegative-row
condition, and chosen defect predicate. This is the fixed-witness
equivalence underlying Theorem 36 of Bienvenu, Cifuentes, and
Gimbert, arXiv:2604.12457v1. -/
private theorem t36AtOpenETR_eval {q m : ℕ}
    (I : T36InputCode q m) (F : Finset (Fin m))
    (w : List (Fin q))
    (D : T36ETRFormula (T36MatrixEntryVars q m)) (P : Prop)
    (v : Fin (T36MatrixEntryVars q m) → ℝ)
    (x : Fin m → ℝ) (ρ : ℝ)
    (hx : ∀ i, v (t36EigenrowVar i) = x i)
    (hρ : v t36EigenvalueVar = ρ)
    (hD : T36EntryVariableAssignment I.entries.entries v →
      (T36ETREval D v ↔ P)) :
    T36ETREval (t36AtOpenETR I F w D) v ↔
      T36EntryVariableAssignment I.entries.entries v ∧
        PseudoMixerEigenrowPolynomialConditions
          (decodeAlgebraicMatrixFamily I.entries.entries) F w x ρ ∧
        NonnegRow x ∧ P := by
  have hRow : (fun i => v (t36EigenrowVar i)) = x := by
    funext i
    exact hx i
  change
    (T36ETREval (t36EntryEncodingFormula I) v ∧
      (T36ETREval
        (t36EigenrowFormula (t36WordMatrixPoly q m w) F) v ∧
        (T36ETREval (t36MassFormula (q := q) (m := m)) v ∧
          (T36ETREval
            (t36NonnegRowFormula (q := q) (m := m)) v ∧
            T36ETREval D v)))) ↔ _
  constructor
  · rintro ⟨hEntryF, hEigenF, hMassF, hNonnegF, hDefectF⟩
    have hEntries :=
      (t36EntryEncodingFormula_eval_iff I v).mp hEntryF
    have hWord :=
      t36WordMatrixPoly_eval I.entries.entries w v hEntries
    have hEigen :=
      (t36EigenrowFormula_eval I.entries.entries w
        (t36WordMatrixPoly q m w) F v x ρ hWord hx hρ).mp hEigenF
    have hMass : RowMass x = 1 := by
      have h := (t36MassFormula_eval (q := q) (m := m) v).mp hMassF
      rw [hRow] at h
      exact h
    have hNonneg : NonnegRow x := by
      have h := (t36NonnegRowFormula_eval
        (q := q) (m := m) v).mp hNonnegF
      rw [hRow] at h
      exact h
    rcases hEigen with ⟨hSupport, _hUnit, hPositive, hEigenEqs⟩
    exact ⟨hEntries, ⟨hSupport, hMass, hPositive, hEigenEqs⟩,
      hNonneg, (hD hEntries).mp hDefectF⟩
  · rintro ⟨hEntries, hEigen, hNonneg, hDefect⟩
    have hWord :=
      t36WordMatrixPoly_eval I.entries.entries w v hEntries
    have hEigenF :=
      (t36EigenrowFormula_eval I.entries.entries w
        (t36WordMatrixPoly q m w) F v x ρ hWord hx hρ).mpr hEigen
    have hMassF :
        T36ETREval (t36MassFormula (q := q) (m := m)) v := by
      apply (t36MassFormula_eval (q := q) (m := m) v).mpr
      rw [hRow]
      exact hEigen.2.1
    have hNonnegF :
        T36ETREval (t36NonnegRowFormula (q := q) (m := m)) v := by
      apply (t36NonnegRowFormula_eval (q := q) (m := m) v).mpr
      rw [hRow]
      exact hNonneg
    exact ⟨(t36EntryEncodingFormula_eval_iff I v).mpr hEntries,
      hEigenF, hMassF, hNonnegF, (hD hEntries).mpr hDefect⟩

/-- The open Case 1 sentence combines entry encodings, a supported
eigenrow, unit mass, nonnegativity, and a positive short-word
defect. This is Case 1 of Theorem 36 of Bienvenu, Cifuentes, and
Gimbert, arXiv:2604.12457v1. -/
def t36CaseOneAtOpenETR {q m : ℕ}
    (I : T36InputCode q m) (F : Finset (Fin m))
    (w : List (Fin q)) :
    T36ETRFormula (T36MatrixEntryVars q m) :=
  t36AtOpenETR I F w
    (t36CaseOneDefectFormula (t36WordMatrixPoly q m))

/-- The open Case 2 sentence combines the same entry and eigenrow
conditions with vanishing short-word defects. This is Case 2 of
Theorem 36 of Bienvenu, Cifuentes, and Gimbert,
arXiv:2604.12457v1. -/
def t36CaseTwoAtOpenETR {q m : ℕ}
    (I : T36InputCode q m) (F : Finset (Fin m))
    (w : List (Fin q)) :
    T36ETRFormula (T36MatrixEntryVars q m) :=
  t36AtOpenETR I F w
    (t36CaseTwoDefectFormula (t36WordMatrixPoly q m))

/-- Evaluating the Case 1 open sentence is equivalent to the fixed
eigenrow certificate and finite positive-defect predicate, together
with decoded entry assignments. This is the open-form correctness
assertion for Theorem 36 of Bienvenu, Cifuentes, and Gimbert,
arXiv:2604.12457v1. -/
theorem t36CaseOneAtOpenETR_eval {q m : ℕ}
    (I : T36InputCode q m) (F : Finset (Fin m))
    (w : List (Fin q))
    (v : Fin (T36MatrixEntryVars q m) → ℝ)
    (x : Fin m → ℝ) (ρ : ℝ)
    (hx : ∀ i, v (t36EigenrowVar i) = x i)
    (hρ : v t36EigenvalueVar = ρ) :
    T36ETREval (t36CaseOneAtOpenETR I F w) v ↔
      T36EntryVariableAssignment I.entries.entries v ∧
        PseudoMixerEigenrowPolynomialConditions
          (decodeAlgebraicMatrixFamily I.entries.entries) F w x ρ ∧
        NonnegRow x ∧
        CaseOnePolynomialConditions
          (decodeAlgebraicMatrixFamily I.entries.entries) x := by
  exact t36AtOpenETR_eval I F w
    (t36CaseOneDefectFormula (t36WordMatrixPoly q m))
    (CaseOnePolynomialConditions
      (decodeAlgebraicMatrixFamily I.entries.entries) x)
    v x ρ hx hρ
    (fun hEntries => t36CaseOneDefectFormula_eval I.entries.entries
      (t36WordMatrixPoly q m) v x hx hEntries
      (fun u => t36WordMatrixPoly_eval I.entries.entries u v hEntries))

/-- Evaluating the Case 2 open sentence is equivalent to the fixed
eigenrow certificate and finite zero-defect predicate, together
with decoded entry assignments. This is the open-form correctness
assertion for Theorem 36 of Bienvenu, Cifuentes, and Gimbert,
arXiv:2604.12457v1. -/
theorem t36CaseTwoAtOpenETR_eval {q m : ℕ}
    (I : T36InputCode q m) (F : Finset (Fin m))
    (w : List (Fin q))
    (v : Fin (T36MatrixEntryVars q m) → ℝ)
    (x : Fin m → ℝ) (ρ : ℝ)
    (hx : ∀ i, v (t36EigenrowVar i) = x i)
    (hρ : v t36EigenvalueVar = ρ) :
    T36ETREval (t36CaseTwoAtOpenETR I F w) v ↔
      T36EntryVariableAssignment I.entries.entries v ∧
        PseudoMixerEigenrowPolynomialConditions
          (decodeAlgebraicMatrixFamily I.entries.entries) F w x ρ ∧
        NonnegRow x ∧
        CaseTwoPolynomialConditions
          (decodeAlgebraicMatrixFamily I.entries.entries) x := by
  exact t36AtOpenETR_eval I F w
    (t36CaseTwoDefectFormula (t36WordMatrixPoly q m))
    (CaseTwoPolynomialConditions
      (decodeAlgebraicMatrixFamily I.entries.entries) x)
    v x ρ hx hρ
    (fun hEntries => t36CaseTwoDefectFormula_eval I.entries.entries
      (t36WordMatrixPoly q m) v x hx hEntries
      (fun u => t36WordMatrixPoly_eval I.entries.entries u v hEntries))

/-- The closed Case 1 sentence existentially quantifies all matrix
entries, eigenrow coordinates, and the eigenvalue at the supplied
support and word. This is Case 1 of Theorem 36 of Bienvenu,
Cifuentes, and Gimbert, arXiv:2604.12457v1. -/
def t36CaseOneAtETR {q m : ℕ}
    (I : T36InputCode q m) (F : Finset (Fin m))
    (w : List (Fin q)) : T36ETRFormula 0 :=
  t36CloseFormula (T36MatrixEntryVars q m)
    (t36CaseOneAtOpenETR I F w)

/-- The closed Case 2 sentence existentially quantifies the same
variables while asserting vanishing short-word defects. This is
Case 2 of Theorem 36 of Bienvenu, Cifuentes, and Gimbert,
arXiv:2604.12457v1. -/
def t36CaseTwoAtETR {q m : ℕ}
    (I : T36InputCode q m) (F : Finset (Fin m))
    (w : List (Fin q)) : T36ETRFormula 0 :=
  t36CloseFormula (T36MatrixEntryVars q m)
    (t36CaseTwoAtOpenETR I F w)

/-- The closed Case 1 ETR sentence is satisfiable precisely when the
specified support and word satisfy the polynomial Case 1 predicate.
No abstract word-matrix hypothesis remains, by the concrete word
polynomial evaluation theorem. Bienvenu, Cifuentes, and Gimbert,
Theorem 36, arXiv:2604.12457v1. -/
theorem t36_caseOneAt_etr_correct {q m : ℕ}
    (I : T36InputCode q m) (F : Finset (Fin m))
    (w : List (Fin q)) :
    T36ETRSatisfiable (t36CaseOneAtETR I F w) ↔
      T36CaseOneAt
        (decodeAlgebraicMatrixFamily I.entries.entries) F w := by
  unfold t36CaseOneAtETR
  rw [t36CloseFormula_satisfiable_iff]
  constructor
  · rintro ⟨v, hv⟩
    let x : Fin m → ℝ := fun i => v (t36EigenrowVar i)
    let ρ : ℝ := v t36EigenvalueVar
    have hx : ∀ i, v (t36EigenrowVar i) = x i := fun _ => rfl
    have hρ : v t36EigenvalueVar = ρ := rfl
    obtain ⟨_hEntries, hEigen, hNonneg, hDefect⟩ :=
      (t36CaseOneAtOpenETR_eval I F w v x ρ hx hρ).mp hv
    exact ⟨x, ρ, hEigen, hNonneg, hDefect⟩
  · rintro ⟨x, ρ, hEigen, hNonneg, hDefect⟩
    let v := t36WitnessValuation I.entries.entries x ρ
    have hEntries : T36EntryVariableAssignment I.entries.entries v :=
      t36WitnessValuation_entries I.entries.entries x ρ
    have hx : ∀ i, v (t36EigenrowVar i) = x i :=
      t36WitnessValuation_eigenrow I.entries.entries x ρ
    have hρ : v t36EigenvalueVar = ρ :=
      t36WitnessValuation_eigenvalue I.entries.entries x ρ
    refine ⟨v, ?_⟩
    exact (t36CaseOneAtOpenETR_eval I F w v x ρ hx hρ).mpr
      ⟨hEntries, hEigen, hNonneg, hDefect⟩

/-- The closed Case 2 ETR sentence is satisfiable precisely when the
specified support and word satisfy the polynomial Case 2 predicate.
The concrete word-polynomial evaluation removes any abstract
hypothesis. Bienvenu, Cifuentes, and Gimbert, Theorem 36,
arXiv:2604.12457v1. -/
theorem t36_caseTwoAt_etr_correct {q m : ℕ}
    (I : T36InputCode q m) (F : Finset (Fin m))
    (w : List (Fin q)) :
    T36ETRSatisfiable (t36CaseTwoAtETR I F w) ↔
      T36CaseTwoAt
        (decodeAlgebraicMatrixFamily I.entries.entries) F w := by
  unfold t36CaseTwoAtETR
  rw [t36CloseFormula_satisfiable_iff]
  constructor
  · rintro ⟨v, hv⟩
    let x : Fin m → ℝ := fun i => v (t36EigenrowVar i)
    let ρ : ℝ := v t36EigenvalueVar
    have hx : ∀ i, v (t36EigenrowVar i) = x i := fun _ => rfl
    have hρ : v t36EigenvalueVar = ρ := rfl
    obtain ⟨_hEntries, hEigen, hNonneg, hDefect⟩ :=
      (t36CaseTwoAtOpenETR_eval I F w v x ρ hx hρ).mp hv
    exact ⟨x, ρ, hEigen, hNonneg, hDefect⟩
  · rintro ⟨x, ρ, hEigen, hNonneg, hDefect⟩
    let v := t36WitnessValuation I.entries.entries x ρ
    have hEntries : T36EntryVariableAssignment I.entries.entries v :=
      t36WitnessValuation_entries I.entries.entries x ρ
    have hx : ∀ i, v (t36EigenrowVar i) = x i :=
      t36WitnessValuation_eigenrow I.entries.entries x ρ
    have hρ : v t36EigenvalueVar = ρ :=
      t36WitnessValuation_eigenvalue I.entries.entries x ρ
    refine ⟨v, ?_⟩
    exact (t36CaseTwoAtOpenETR_eval I F w v x ρ hx hρ).mpr
      ⟨hEntries, hEigen, hNonneg, hDefect⟩

end Agafonov

#print axioms Agafonov.t36EntryEncodingFormula_eval_iff
#print axioms Agafonov.t36CloseFormula_satisfiable_iff
#print axioms Agafonov.t36WitnessValuation_entries
#print axioms Agafonov.t36WitnessValuation_eigenrow
#print axioms Agafonov.t36WitnessValuation_eigenvalue
#print axioms Agafonov.t36CaseOneAtOpenETR_eval
#print axioms Agafonov.t36CaseTwoAtOpenETR_eval
#print axioms Agafonov.t36_caseOneAt_etr_correct
#print axioms Agafonov.t36_caseTwoAt_etr_correct
