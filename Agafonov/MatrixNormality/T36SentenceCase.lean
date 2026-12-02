import Agafonov.MatrixNormality.T36FiniteDecisionSpec

/-!
# Sentence and risk predicates for Theorem 36

This module translates the polynomial condition at a fixed bottom-support
and pseudo-mixing witness into the corresponding paper risk condition.
The statements follow Theorem 36 of Bienvenu, Cifuentes, and Gimbert,
arXiv:2604.12457v1.
-/

namespace Agafonov

/-- A finite Case 1 sentence supplies a nonnegative row with positive
risk. This is the forward implication in the proposed sentence-to-risk
translation of Theorem 36, Bienvenu–Cifuentes–Gimbert,
arXiv:2604.12457v1. -/
theorem t36_caseOneSentence_implies_exists_risk {q m : ℕ}
    (I : T36InputCode q m) :
    T36CaseOneSentence I →
      ∃ x : Fin m → ℝ, NonnegRow x ∧
        CaseOneRiskCondition
          (decodeAlgebraicMatrixFamily I.entries.entries) x := by
  intro h
  rcases h with ⟨F, w, _hCertificate, _hLength, _hPseudo, hAt⟩
  obtain ⟨hM, hsf⟩ := t36_input_nonneg_superfair I
  rcases
      (t36_caseOneAt_iff_positiveRisk I.alphabet_pos
        (decodeAlgebraicMatrixFamily I.entries.entries) hM hsf
        F w.1).mp hAt with
    ⟨x, _ρ, _hEigen, hx, hRisk⟩
  exact ⟨x, hx, hRisk⟩

/-- At the same finite support, word, and eigenrow witnesses, the
finite Case 2 sentence is equivalent to universal zero risk along all
continuation words of that eigenrow. The quantifier in
CaseTwoRiskCondition is over words, as in Theorem 36 of
Bienvenu–Cifuentes–Gimbert, arXiv:2604.12457v1. -/
theorem t36_caseTwoSentence_iff_forall_zeroRisk {q m : ℕ}
    (I : T36InputCode q m) :
    T36CaseTwoSentence I ↔
      ∃ F : Finset (Fin m),
        ∃ w : BoundedSupportWord q (2 ^ (m * (m + 1))),
          T36BottomComponentCertificate
              (decodeAlgebraicMatrixFamily I.entries.entries) F ∧
            0 < w.1.length ∧
            ListPseudoMixes
              (decodeAlgebraicMatrixFamily I.entries.entries) F w.1 ∧
            ∃ x : Fin m → ℝ, ∃ ρ : ℝ,
              PseudoMixerEigenrowPolynomialConditions
                  (decodeAlgebraicMatrixFamily I.entries.entries)
                  F w.1 x ρ ∧
                NonnegRow x ∧
                CaseTwoRiskCondition
                  (decodeAlgebraicMatrixFamily I.entries.entries) x := by
  obtain ⟨hM, hsf⟩ := t36_input_nonneg_superfair I
  constructor
  · rintro ⟨F, w, hCertificate, hLength, hPseudo, hAt⟩
    have hRisk :=
      (t36_caseTwoAt_iff_riskZero I.alphabet_pos
        (decodeAlgebraicMatrixFamily I.entries.entries) hM hsf
        F w.1).mp hAt
    exact ⟨F, w, hCertificate, hLength, hPseudo, hRisk⟩
  · rintro ⟨F, w, hCertificate, hLength, hPseudo, hRisk⟩
    have hAt :=
      (t36_caseTwoAt_iff_riskZero I.alphabet_pos
        (decodeAlgebraicMatrixFamily I.entries.entries) hM hsf
        F w.1).mpr hRisk
    exact ⟨F, w, hCertificate, hLength, hPseudo, hAt⟩

/-- Projecting the fixed-witness Case 2 equivalence gives a
nonnegative row with zero risk after every continuation word.
Bienvenu–Cifuentes–Gimbert, Theorem 36,
arXiv:2604.12457v1. -/
theorem t36_caseTwoSentence_implies_exists_zeroRisk {q m : ℕ}
    (I : T36InputCode q m) :
    T36CaseTwoSentence I →
      ∃ x : Fin m → ℝ, NonnegRow x ∧
        CaseTwoRiskCondition
          (decodeAlgebraicMatrixFamily I.entries.entries) x := by
  intro h
  rcases h with ⟨F, w, _hCertificate, _hLength, _hPseudo, hAt⟩
  obtain ⟨hM, hsf⟩ := t36_input_nonneg_superfair I
  rcases
      (t36_caseTwoAt_iff_riskZero I.alphabet_pos
        (decodeAlgebraicMatrixFamily I.entries.entries) hM hsf
        F w.1).mp hAt with
    ⟨x, _ρ, _hEigen, hx, hRisk⟩
  exact ⟨x, hx, hRisk⟩

end Agafonov

#print axioms Agafonov.t36_caseOneSentence_implies_exists_risk
#print axioms Agafonov.t36_caseTwoSentence_iff_forall_zeroRisk
#print axioms Agafonov.t36_caseTwoSentence_implies_exists_zeroRisk
