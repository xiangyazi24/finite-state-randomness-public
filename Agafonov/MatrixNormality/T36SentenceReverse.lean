import Agafonov.MatrixNormality.T36FiniteDecisionSpec
import Agafonov.MatrixNormality.PseudoMixingLengthBound

/-!
# Positive risk and the finite Case 1 sentence

This module isolates the remaining implication in the Case 1 direction
of Theorem 36 of Bienvenu, Cifuentes, and Gimbert,
arXiv:2604.12457v1. The bottom-component certificate supplies a
positive-length pseudo-mixing word on the same support, and Proposition
27 supplies its supported positive eigenrow. The available results do
not transfer positive risk from an arbitrary initial row to that
eigenrow. The theorem below therefore states that transfer as an
explicit additional hypothesis. That hypothesis is not valid for every
input: for the two strictly positive rational fair matrices with rows
(3/4, 3/4), (1/4, 1/4) and (1/4, 1/4), (3/4, 3/4), the row (3/4, 1/4) has
positive risk while the unique pseudo-mixing eigenrow (1/2, 1/2) has none,
so the finite Case 1 sentence fails there.
-/

namespace Agafonov

/-- A positive-risk initial row yields the finite Case 1 sentence if
positive risk transfers to the eigenrow of each positive pseudo-mixer
on the certified bottom component. The support, word, and eigenrow
are selected using Lemma 25, Proposition 27, and the bounded
pseudo-mixing construction in Theorem 36. -/
theorem t36_exists_risk_implies_caseOneSentence_of_eigenrow_transfer
    {q m : ℕ} (I : T36InputCode q m)
    (hcomp : ∃ (i : Fin m) (E : Finset (Fin m)),
      (supportSelector
        (decodeAlgebraicMatrixFamily I.entries.entries)).Reaches {i} E ∧
      (supportSelector
        (decodeAlgebraicMatrixFamily I.entries.entries)).ClosedState E ∧
      E ≠ ∅)
    (x : Fin m → ℝ) (hx : NonnegRow x)
    (hrisk : CaseOneRiskCondition
      (decodeAlgebraicMatrixFamily I.entries.entries) x)
    (htransfer :
      ∀ F : Finset (Fin m),
        T36BottomComponentCertificate
          (decodeAlgebraicMatrixFamily I.entries.entries) F →
        ∀ (w : List (Fin q)), 0 < w.length →
          ListPseudoMixes
            (decodeAlgebraicMatrixFamily I.entries.entries) F w →
          ∀ (y : Fin m → ℝ) (ρ : ℝ),
            PseudoMixerEigenrowPolynomialConditions
              (decodeAlgebraicMatrixFamily I.entries.entries) F w y ρ →
            NonnegRow x →
            CaseOneRiskCondition
              (decodeAlgebraicMatrixFamily I.entries.entries) x →
            CaseOnePolynomialConditions
              (decodeAlgebraicMatrixFamily I.entries.entries) y) :
    T36CaseOneSentence I := by
  let M := decodeAlgebraicMatrixFamily I.entries.entries
  have hspec := t36_input_nonneg_superfair I
  obtain ⟨F, hcert⟩ := t36_input_bottom_component_exists I hcomp
  have hFne : F.Nonempty := hcert.1
  have hFclosed : (supportSelector M).ClosedState F := hcert.2.1
  have hpseudoAll :
      ∀ E : Finset (Fin m),
        (supportSelector M).Reaches F E →
        ∃ w : List (Fin q), ListPseudoMixes M E w :=
    hcert.2.2.2.2.2
  have hFF : (supportSelector M).Reaches F F := ⟨[], rfl⟩
  obtain ⟨w₀, hpseudo₀⟩ := hpseudoAll F hFF
  obtain ⟨w₁, hw₁, hpseudo₁⟩ :=
    listPseudoMixes_positive_word
      (t36_input_alphabet_pos I) M F hFne hFclosed w₀ hpseudo₀
  obtain ⟨w, hw, hpseudo, hwBound⟩ :=
    pseudoMixing_short_positive_word M F ⟨w₁, hw₁, hpseudo₁⟩
  obtain ⟨y, ρ, hEigen⟩ :=
    pseudoMixerEigenrowPolynomialConditions_exists
      M hspec.1 F hFne w hpseudo
  have hy : NonnegRow y := by
    intro i
    by_cases hi : i ∈ F
    · exact (hEigen.1.1 i hi).le
    · exact le_of_eq (hEigen.1.2 i hi).symm
  have hPolynomial :=
    htransfer F hcert w hw hpseudo y ρ hEigen hx hrisk
  have hyRisk :=
    (caseOnePolynomialConditions_iff_positiveRisk
      (t36_input_alphabet_pos I) M hspec.1 hspec.2 y hy).mpr
      hPolynomial
  have hAt : T36CaseOneAt M F w :=
    (t36_caseOneAt_iff_positiveRisk
      (t36_input_alphabet_pos I) M hspec.1 hspec.2 F w).2
      ⟨y, ρ, hEigen, hy, hyRisk⟩
  exact ⟨F, ⟨w, hwBound⟩, hcert, hw, hpseudo, hAt⟩

end Agafonov

#print axioms Agafonov.t36_exists_risk_implies_caseOneSentence_of_eigenrow_transfer
