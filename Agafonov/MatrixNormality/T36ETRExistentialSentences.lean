import Agafonov.MatrixNormality.T36ETRExistential
import Agafonov.MatrixNormality.T36ETRSentence
import Agafonov.MatrixNormality.T36ETREigenrow
import Agafonov.MatrixNormality.T36ETRDefectFormulas

/-!
# Existential-fragment certificates for Theorem 36 sentences

Every formula used in the decision reduction of Bienvenu,
Cifuentes, and Gimbert, Theorem 36
(arXiv:2604.12457v1, pp. 33--34), has no real quantifier
before the final existential closure. Finite support clauses are
computed from certified sign tags, and atomic polynomials are
computable expression trees. This module certifies the existential
fragment without constructing an ETR oracle or proving a complexity bound.
-/

namespace Agafonov

/-- A coordinate support condition is quantifier-free
(Theorem 36, the eigenrow predicate of Lemma 35). -/
theorem t36PosSupportFormula_quantifierFree {q m : ℕ}
    (F : Finset (Fin m)) :
    T36ETRQuantifierFree (t36PosSupportFormula (q := q) F) := by
  classical
  unfold t36PosSupportFormula
  apply t36AndList_quantifierFree
  intro φ hφ
  rcases List.mem_map.mp hφ with ⟨i, _hi, rfl⟩
  split_ifs
  · exact .ltZero _
  · exact .eqZero _

/-- Nonnegativity is a conjunction of quantifier-free
disjunctions (Theorem 36). -/
theorem t36NonnegRowFormula_quantifierFree {q m : ℕ} :
    T36ETRQuantifierFree
      (t36NonnegRowFormula (q := q) (m := m)) := by
  unfold t36NonnegRowFormula
  apply t36AndList_quantifierFree
  intro φ hφ
  rcases List.mem_map.mp hφ with ⟨i, _hi, rfl⟩
  exact .disj (.eqZero _) (.ltZero _)

/-- Unit mass is one polynomial equation (Lemma 35). -/
theorem t36MassFormula_quantifierFree {q m : ℕ} :
    T36ETRQuantifierFree
      (t36MassFormula (q := q) (m := m)) := by
  unfold t36MassFormula
  exact .eqZero _

/-- Eigenvalue positivity is one polynomial inequality
(Lemma 35). -/
theorem t36EigenvaluePosFormula_quantifierFree {q m : ℕ} :
    T36ETRQuantifierFree
      (t36EigenvaluePosFormula (q := q) (m := m)) := by
  unfold t36EigenvaluePosFormula
  exact .ltZero _

/-- The full supported left-eigenrow formula is quantifier-free;
its residual block is a finite conjunction of equations
(Theorem 36 and Lemma 35). -/
theorem t36EigenrowFormula_quantifierFree {q m : ℕ}
    (W : Matrix (Fin m) (Fin m)
      (T36Poly (T36MatrixEntryVars q m)))
    (F : Finset (Fin m)) :
    T36ETRQuantifierFree (t36EigenrowFormula W F) := by
  unfold t36EigenrowFormula
  apply T36ETRQuantifierFree.conj
  · apply t36AndList_quantifierFree
    intro φ hφ
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hφ
    rcases hφ with rfl | rfl | rfl | rfl
    · exact t36PosSupportFormula_quantifierFree F
    · exact t36NonnegRowFormula_quantifierFree
    · exact t36MassFormula_quantifierFree
    · exact t36EigenvaluePosFormula_quantifierFree
  · change T36ETRQuantifierFree
      (t36AndList ((List.finRange m).map fun j =>
        T36ETRFormula.eqZero (t36EigenrowResidualPoly W j)))
    apply t36AndList_quantifierFree
    intro φ hφ
    rcases List.mem_map.mp hφ with ⟨j, _hj, rfl⟩
    exact .eqZero _

/-- One algebraic entry root and its interval are encoded
without quantifiers (Theorem 36). -/
theorem t36EntryEncoding_quantifierFree {q m : ℕ}
    (C : AlgebraicRealCode) (idx : Fin (q * m * m)) :
    T36ETRQuantifierFree (t36EntryEncoding C idx) := by
  unfold t36EntryEncoding
  exact .conj (.conj (.eqZero _) (.ltZero _)) (.ltZero _)

/-- All algebraic input constraints form a quantifier-free
conjunction (Theorem 36). -/
theorem t36EntryEncodingFormula_quantifierFree {q m : ℕ}
    (I : T36InputCode q m) :
    T36ETRQuantifierFree (t36EntryEncodingFormula I) := by
  unfold t36EntryEncodingFormula t36EntryEncodingList
  apply t36AndList_quantifierFree
  intro φ hφ
  rcases List.mem_map.mp hφ with ⟨t, _ht, rfl⟩
  exact t36EntryEncoding_quantifierFree
    (I.entries.entries t.1 t.2.1 t.2.2)
    (t36EntryIndex t.1 t.2.1 t.2.2)

/-- Existentially closing any existential-positive formula
preserves the existential fragment (Theorem 36). -/
theorem t36CloseFormula_existentialPositive (n : ℕ) :
    ∀ φ : T36ETRFormula n,
      T36ETRExistentialPositive φ →
        T36ETRExistentialPositive (t36CloseFormula n φ) := by
  induction n with
  | zero =>
      intro φ hφ
      exact hφ
  | succ n ih =>
      intro φ hφ
      change T36ETRExistentialPositive
        (t36CloseFormula n (.exists φ))
      exact ih (.exists φ) (.ex hφ)

/-- Closing a quantifier-free matrix formula yields an
existential-positive sentence (Theorem 36). -/
theorem t36CloseFormula_quantifierFree (n : ℕ)
    (φ : T36ETRFormula n) (hφ : T36ETRQuantifierFree φ) :
    T36ETRExistentialPositive (t36CloseFormula n φ) :=
  t36CloseFormula_existentialPositive n φ (.qfree hφ)

/-- The positive short-defect disjunction is quantifier-free
(Theorem 36, Case 1). -/
theorem t36CaseOneDefectFormula_quantifierFree {q m : ℕ}
    (W : List (Fin q) → Matrix (Fin m) (Fin m)
      (T36Poly (T36MatrixEntryVars q m))) :
    T36ETRQuantifierFree (t36CaseOneDefectFormula W) := by
  unfold t36CaseOneDefectFormula
  apply t36OrList_quantifierFree
  intro φ hφ
  rcases List.mem_map.mp hφ with ⟨p, _hp, rfl⟩
  exact .ltZero _

/-- The zero short-defect conjunction is quantifier-free
(Theorem 36, Case 2). -/
theorem t36CaseTwoDefectFormula_quantifierFree {q m : ℕ}
    (W : List (Fin q) → Matrix (Fin m) (Fin m)
      (T36Poly (T36MatrixEntryVars q m))) :
    T36ETRQuantifierFree (t36CaseTwoDefectFormula W) := by
  unfold t36CaseTwoDefectFormula
  apply t36AndList_quantifierFree
  intro φ hφ
  rcases List.mem_map.mp hφ with ⟨p, _hp, rfl⟩
  exact .eqZero _

/-- The fixed-support Case 1 matrix constraints have no
inner quantifier or quantified negation (Theorem 36). -/
private theorem t36CaseOneAtOpenETR_quantifierFree {q m : ℕ}
    (I : T36InputCode q m) (F : Finset (Fin m))
    (w : List (Fin q)) :
    T36ETRQuantifierFree (t36CaseOneAtOpenETR I F w) := by
  change T36ETRQuantifierFree
    (.and (t36EntryEncodingFormula I)
      (.and (t36EigenrowFormula (t36WordMatrixPoly q m w) F)
        (.and (t36MassFormula (q := q) (m := m))
          (.and (t36NonnegRowFormula (q := q) (m := m))
            (t36CaseOneDefectFormula (t36WordMatrixPoly q m))))))
  exact .conj (t36EntryEncodingFormula_quantifierFree I)
    (.conj (t36EigenrowFormula_quantifierFree _ F)
      (.conj t36MassFormula_quantifierFree
        (.conj t36NonnegRowFormula_quantifierFree
          (t36CaseOneDefectFormula_quantifierFree _))))

/-- The fixed-support Case 2 matrix constraints have no
inner quantifier or quantified negation (Theorem 36). -/
private theorem t36CaseTwoAtOpenETR_quantifierFree {q m : ℕ}
    (I : T36InputCode q m) (F : Finset (Fin m))
    (w : List (Fin q)) :
    T36ETRQuantifierFree (t36CaseTwoAtOpenETR I F w) := by
  change T36ETRQuantifierFree
    (.and (t36EntryEncodingFormula I)
      (.and (t36EigenrowFormula (t36WordMatrixPoly q m w) F)
        (.and (t36MassFormula (q := q) (m := m))
          (.and (t36NonnegRowFormula (q := q) (m := m))
            (t36CaseTwoDefectFormula (t36WordMatrixPoly q m))))))
  exact .conj (t36EntryEncodingFormula_quantifierFree I)
    (.conj (t36EigenrowFormula_quantifierFree _ F)
      (.conj t36MassFormula_quantifierFree
        (.conj t36NonnegRowFormula_quantifierFree
          (t36CaseTwoDefectFormula_quantifierFree _))))

/-- The closed fixed-support Case 1 formula is
existential-positive (Theorem 36). -/
theorem t36CaseOneAtETR_existentialPositive {q m : ℕ}
    (I : T36InputCode q m) (F : Finset (Fin m))
    (w : List (Fin q)) :
    T36ETRExistentialPositive (t36CaseOneAtETR I F w) := by
  unfold t36CaseOneAtETR
  exact t36CloseFormula_quantifierFree _ _
    (t36CaseOneAtOpenETR_quantifierFree I F w)

/-- The closed fixed-support Case 2 formula is
existential-positive (Theorem 36). -/
theorem t36CaseTwoAtETR_existentialPositive {q m : ℕ}
    (I : T36InputCode q m) (F : Finset (Fin m))
    (w : List (Fin q)) :
    T36ETRExistentialPositive (t36CaseTwoAtETR I F w) := by
  unfold t36CaseTwoAtETR
  exact t36CloseFormula_quantifierFree _ _
    (t36CaseTwoAtOpenETR_quantifierFree I F w)

/-- The constant formula selected by a Boolean table test is
quantifier-free, hence existential-positive (Theorem 36). -/
private theorem t36ConstClause_existentialPositive (b : Bool) :
    T36ETRExistentialPositive
      (if b = true then t36ConstTrue 0 else t36ConstFalse 0) := by
  cases b with
  | false =>
      exact .qfree (t36ConstFalse_quantifierFree 0)
  | true =>
      exact .qfree (t36ConstTrue_quantifierFree 0)

/-- Every generated whole Case 1 formula belongs to the
existential-positive fragment (Theorem 36). -/
theorem t36CaseOneETR_existentialPositive {q m : ℕ}
    (I : T36InputCode q m) :
    T36ETRExistentialPositive (t36CaseOneETR I) := by
  unfold t36CaseOneETR
  apply t36OrList_existentialPositive
  intro φ hφ
  rcases List.mem_map.mp hφ with ⟨p, _hp, rfl⟩
  change T36ETRExistentialPositive
    (.and
      (if t36PairClauseBool (t36PositiveTable I.entries.entries)
          p.1 p.2 = true then t36ConstTrue 0 else t36ConstFalse 0)
      (t36CaseOneAtETR I p.1 p.2))
  exact .conj
    (t36ConstClause_existentialPositive
      (t36PairClauseBool (t36PositiveTable I.entries.entries) p.1 p.2))
    (t36CaseOneAtETR_existentialPositive I p.1 p.2)

/-- Every generated whole Case 2 formula belongs to the
existential-positive fragment (Theorem 36). -/
theorem t36CaseTwoETR_existentialPositive {q m : ℕ}
    (I : T36InputCode q m) :
    T36ETRExistentialPositive (t36CaseTwoETR I) := by
  unfold t36CaseTwoETR
  apply t36OrList_existentialPositive
  intro φ hφ
  rcases List.mem_map.mp hφ with ⟨p, _hp, rfl⟩
  change T36ETRExistentialPositive
    (.and
      (if t36PairClauseBool (t36PositiveTable I.entries.entries)
          p.1 p.2 = true then t36ConstTrue 0 else t36ConstFalse 0)
      (t36CaseTwoAtETR I p.1 p.2))
  exact .conj
    (t36ConstClause_existentialPositive
      (t36PairClauseBool (t36PositiveTable I.entries.entries) p.1 p.2))
    (t36CaseTwoAtETR_existentialPositive I p.1 p.2)

end Agafonov

#print axioms Agafonov.t36PosSupportFormula_quantifierFree
#print axioms Agafonov.t36NonnegRowFormula_quantifierFree
#print axioms Agafonov.t36MassFormula_quantifierFree
#print axioms Agafonov.t36EigenvaluePosFormula_quantifierFree
#print axioms Agafonov.t36EigenrowFormula_quantifierFree
#print axioms Agafonov.t36EntryEncoding_quantifierFree
#print axioms Agafonov.t36EntryEncodingFormula_quantifierFree
#print axioms Agafonov.t36CloseFormula_existentialPositive
#print axioms Agafonov.t36CloseFormula_quantifierFree
#print axioms Agafonov.t36CaseOneDefectFormula_quantifierFree
#print axioms Agafonov.t36CaseTwoDefectFormula_quantifierFree
#print axioms Agafonov.t36CaseOneAtETR_existentialPositive
#print axioms Agafonov.t36CaseTwoAtETR_existentialPositive
#print axioms Agafonov.t36CaseOneETR_existentialPositive
#print axioms Agafonov.t36CaseTwoETR_existentialPositive
