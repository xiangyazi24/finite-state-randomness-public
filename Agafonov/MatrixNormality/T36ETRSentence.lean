import Agafonov.MatrixNormality.T36ETRSentenceAt
import Agafonov.MatrixNormality.T36ETRFold
import Agafonov.MatrixNormality.T36CaseZeroETR
import Agafonov.MatrixNormality.T36CertificateTable

/-!
# Whole existential-real sentences for Theorem 36

Theorem 36 of Bienvenu, Cifuentes, and Gimbert
(arXiv:2604.12457v1, pp. 33--35) uses finite supports and bounded
pseudo-mixing words. The support table, Case 0 flag, bottom-component
certificate, pair enumeration, and pair Boolean clauses are ordinary
computable definitions that read certified algebraic sign tags.

The fixed-pair eigenrow and defect formulas use computable
expression trees. Assembly of the ETR sentences is an ordinary
computable definition: support clauses come from certified sign tags
and real polynomial constraints are constructed as syntax trees.
The existential-real oracle remains abstract. No oracle is constructed
and no PSPACE or EXPSPACE resource bound is proved.
-/

namespace Agafonov

/-- A finite support-word pair contributes the constant true formula
exactly when the computed certificate, positive-length, and
pseudo-mixing clauses hold (Theorem 36, Cases 1 and 2). -/
private def t36SupportWordClause {q m : ℕ}
    (I : T36InputCode q m)
    (p : Finset (Fin m) × List (Fin q)) : T36ETRFormula 0 :=
  if t36PairClauseBool (t36PositiveTable I.entries.entries) p.1 p.2 = true then
    t36ConstTrue 0
  else
    t36ConstFalse 0

/-- Evaluation of the constant formula agrees with the Boolean
support-word clause of Theorem 36. -/
private theorem t36SupportWordClause_eval {q m : ℕ}
    (I : T36InputCode q m)
    (p : Finset (Fin m) × List (Fin q)) :
    T36ETREval (t36SupportWordClause I p) (Fin.elim0) ↔
      t36PairClauseBool (t36PositiveTable I.entries.entries) p.1 p.2 = true := by
  unfold t36SupportWordClause
  by_cases h :
      t36PairClauseBool (t36PositiveTable I.entries.entries) p.1 p.2 = true
  · rw [if_pos h]
    exact ⟨fun _ => h, fun _ => t36ConstTrue_eval _⟩
  · rw [if_neg h]
    exact ⟨fun hev => absurd hev (t36ConstFalse_eval _),
      fun hh => absurd hh h⟩

/-- Conjoin the table clause with the fixed-pair positive-defect
formula of Theorem 36. -/
private def t36CaseOneClause {q m : ℕ}
    (I : T36InputCode q m)
    (p : Finset (Fin m) × List (Fin q)) : T36ETRFormula 0 :=
  .and (t36SupportWordClause I p)
    (t36CaseOneAtETR I p.1 p.2)

/-- Conjoin the same table clause with the fixed-pair
zero-defect formula of Theorem 36. -/
private def t36CaseTwoClause {q m : ℕ}
    (I : T36InputCode q m)
    (p : Finset (Fin m) × List (Fin q)) : T36ETRFormula 0 :=
  .and (t36SupportWordClause I p)
    (t36CaseTwoAtETR I p.1 p.2)

/-- The Case 1 clause is true exactly when its computed
support-word criteria and its fixed-pair conditions both hold. -/
private theorem t36CaseOneClause_eval {q m : ℕ}
    (I : T36InputCode q m)
    (p : Finset (Fin m) × List (Fin q)) :
    T36ETREval (t36CaseOneClause I p) (Fin.elim0) ↔
      (T36BottomComponentCertificate
          (decodeAlgebraicMatrixFamily I.entries.entries) p.1 ∧
        0 < p.2.length ∧
        ListPseudoMixes
          (decodeAlgebraicMatrixFamily I.entries.entries) p.1 p.2) ∧
        T36CaseOneAt
          (decodeAlgebraicMatrixFamily I.entries.entries) p.1 p.2 := by
  change
    (T36ETREval (t36SupportWordClause I p) (Fin.elim0) ∧
      T36ETRSatisfiable (t36CaseOneAtETR I p.1 p.2)) ↔
      ((T36BottomComponentCertificate
          (decodeAlgebraicMatrixFamily I.entries.entries) p.1 ∧
        0 < p.2.length ∧
        ListPseudoMixes
          (decodeAlgebraicMatrixFamily I.entries.entries) p.1 p.2) ∧
        T36CaseOneAt
          (decodeAlgebraicMatrixFamily I.entries.entries) p.1 p.2)
  rw [t36SupportWordClause_eval,
    t36PairClauseBool_correct I.entries.entries p.1 p.2,
    t36_caseOneAt_etr_correct]

/-- The Case 2 clause is true exactly when its computed
support-word criteria and its fixed-pair conditions both hold. -/
private theorem t36CaseTwoClause_eval {q m : ℕ}
    (I : T36InputCode q m)
    (p : Finset (Fin m) × List (Fin q)) :
    T36ETREval (t36CaseTwoClause I p) (Fin.elim0) ↔
      (T36BottomComponentCertificate
          (decodeAlgebraicMatrixFamily I.entries.entries) p.1 ∧
        0 < p.2.length ∧
        ListPseudoMixes
          (decodeAlgebraicMatrixFamily I.entries.entries) p.1 p.2) ∧
        T36CaseTwoAt
          (decodeAlgebraicMatrixFamily I.entries.entries) p.1 p.2 := by
  change
    (T36ETREval (t36SupportWordClause I p) (Fin.elim0) ∧
      T36ETRSatisfiable (t36CaseTwoAtETR I p.1 p.2)) ↔
      ((T36BottomComponentCertificate
          (decodeAlgebraicMatrixFamily I.entries.entries) p.1 ∧
        0 < p.2.length ∧
        ListPseudoMixes
          (decodeAlgebraicMatrixFamily I.entries.entries) p.1 p.2) ∧
        T36CaseTwoAt
          (decodeAlgebraicMatrixFamily I.entries.entries) p.1 p.2)
  rw [t36SupportWordClause_eval,
    t36PairClauseBool_correct I.entries.entries p.1 p.2,
    t36_caseTwoAt_etr_correct]

/-- Every pair in the constructive enumeration has the inclusive
word-length bound of the two finite Theorem 36 sentences. -/
private theorem t36SupportWordPairsTable_length_le {q m : ℕ}
    {p : Finset (Fin m) × List (Fin q)}
    (hp : p ∈ t36SupportWordPairsTable q m) :
    p.2.length ≤ 2 ^ (m * (m + 1)) := by
  unfold t36SupportWordPairsTable at hp
  rcases List.mem_flatMap.mp hp with ⟨F, _hF, hWord⟩
  rcases List.mem_map.mp hWord with ⟨w, hw, hEq⟩
  have hWordEq : w = p.2 := congrArg Prod.snd hEq
  rw [← hWordEq]
  exact t36WordsUpTo_length_le (2 ^ (m * (m + 1))) hw

/-- The whole Case 1 ETR formula is the disjunction over all
constructively enumerated support-word pairs (Theorem 36). -/
def t36CaseOneETR {q m : ℕ}
    (I : T36InputCode q m) : T36ETRFormula 0 :=
  t36OrList ((t36SupportWordPairsTable q m).map (t36CaseOneClause I))

/-- The whole Case 2 ETR formula is the analogous finite
disjunction with the zero-defect fixed-pair formula (Theorem 36). -/
def t36CaseTwoETR {q m : ℕ}
    (I : T36InputCode q m) : T36ETRFormula 0 :=
  t36OrList ((t36SupportWordPairsTable q m).map (t36CaseTwoClause I))

/-- The assembled Case 1 formula is satisfiable precisely when
the finite Case 1 sentence of Theorem 36 holds. -/
theorem t36_caseOne_etr_correct {q m : ℕ}
    (I : T36InputCode q m) :
    T36ETRSatisfiable (t36CaseOneETR I) ↔
      T36CaseOneSentence I := by
  change
    T36ETREval
      (t36OrList ((t36SupportWordPairsTable q m).map (t36CaseOneClause I)))
        (Fin.elim0) ↔ T36CaseOneSentence I
  rw [t36OrList_eval]
  constructor
  · rintro ⟨φ, hφ, hEval⟩
    rcases List.mem_map.mp hφ with ⟨⟨F, w⟩, hPair, rfl⟩
    rcases (t36CaseOneClause_eval I (F, w)).mp hEval with
      ⟨⟨hCert, hLength, hPseudo⟩, hAt⟩
    have hwlen : w.length ≤ 2 ^ (m * (m + 1)) :=
      t36SupportWordPairsTable_length_le hPair
    exact ⟨F, ⟨w, hwlen⟩, hCert, hLength, hPseudo, hAt⟩
  · rintro ⟨F, ⟨w, hwlen⟩, hCert, hLength, hPseudo, hAt⟩
    have hPair : (F, w) ∈ t36SupportWordPairsTable q m :=
      t36SupportWordPairsTable_complete F w hwlen
    refine ⟨t36CaseOneClause I (F, w), ?_, ?_⟩
    · exact List.mem_map.mpr ⟨(F, w), hPair, rfl⟩
    · exact (t36CaseOneClause_eval I (F, w)).mpr
        ⟨⟨hCert, hLength, hPseudo⟩, hAt⟩

/-- The assembled Case 2 formula is satisfiable precisely when
the finite Case 2 sentence of Theorem 36 holds. -/
theorem t36_caseTwo_etr_correct {q m : ℕ}
    (I : T36InputCode q m) :
    T36ETRSatisfiable (t36CaseTwoETR I) ↔
      T36CaseTwoSentence I := by
  change
    T36ETREval
      (t36OrList ((t36SupportWordPairsTable q m).map (t36CaseTwoClause I)))
        (Fin.elim0) ↔ T36CaseTwoSentence I
  rw [t36OrList_eval]
  constructor
  · rintro ⟨φ, hφ, hEval⟩
    rcases List.mem_map.mp hφ with ⟨⟨F, w⟩, hPair, rfl⟩
    rcases (t36CaseTwoClause_eval I (F, w)).mp hEval with
      ⟨⟨hCert, hLength, hPseudo⟩, hAt⟩
    have hwlen : w.length ≤ 2 ^ (m * (m + 1)) :=
      t36SupportWordPairsTable_length_le hPair
    exact ⟨F, ⟨w, hwlen⟩, hCert, hLength, hPseudo, hAt⟩
  · rintro ⟨F, ⟨w, hwlen⟩, hCert, hLength, hPseudo, hAt⟩
    have hPair : (F, w) ∈ t36SupportWordPairsTable q m :=
      t36SupportWordPairsTable_complete F w hwlen
    refine ⟨t36CaseTwoClause I (F, w), ?_, ?_⟩
    · exact List.mem_map.mpr ⟨(F, w), hPair, rfl⟩
    · exact (t36CaseTwoClause_eval I (F, w)).mpr
        ⟨⟨hCert, hLength, hPseudo⟩, hAt⟩

end Agafonov

#print axioms Agafonov.t36_caseOne_etr_correct
#print axioms Agafonov.t36_caseTwo_etr_correct
