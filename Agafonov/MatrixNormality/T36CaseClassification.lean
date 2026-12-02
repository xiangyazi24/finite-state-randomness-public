import Agafonov.MatrixNormality.T36WitnessIndependence
import Agafonov.MatrixNormality.StronglyConnectedCapital
import Agafonov.MatrixNormality.PseudoMixingLengthBound

/-!
# Theorem 36: finite case classification

A non-null Theorem 36 input has a certified bottom support. Its own
pseudo-mixer can be made positive and shortened without changing that
support, after which a polynomial eigenrow is recomputed. Independence
of the selected eigenrow then identifies the finite Case 1 and Case 2
tests for every certified pseudo-mixing witness. Together with the
support characterization of Case 0, these facts give exhaustiveness
and pairwise disjointness of the three finite predicates.

This is the finite classification in Theorem 36 of
Bienvenu, Cifuentes, and Gimbert (2026), pp. 33--35.
-/

namespace Agafonov

/-- A row with positive support is coordinatewise nonnegative. -/
private theorem t36CaseClassification_nonnegative_of_support
    {m : ℕ} (F : Finset (Fin m)) (x : Fin m → ℝ)
    (hx : HasPosSupport F x) : NonnegRow x := by
  intro i
  by_cases hi : i ∈ F
  · exact (hx.1 i hi).le
  · exact le_of_eq (hx.2 i hi).symm

/-- A certified nonempty closed support contradicts Case 0, since every
singleton reaches that support (Theorem 36, pp. 19--20 and 33). -/
private theorem t36CaseClassification_not_caseZero_of_certificate
    {q m : ℕ}
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (F : Finset (Fin m))
    (hF : T36BottomComponentCertificate M F) :
    ¬ CaseZero M := by
  rcases hF with ⟨hFne, hFclosed, _, hFsingle, _, _⟩
  intro hzero
  obtain ⟨i, _hi⟩ := id hFne
  obtain ⟨w, hw⟩ := hFsingle i
  have hreach : (supportSelector M).Reaches {i} F := ⟨w.1, hw⟩
  have hEmpty : F = ∅ := hzero i F hreach hFclosed
  exact hFne.ne_empty hEmpty

/-- If the finite Case 0 sentence fails, construct a positive-length,
bounded pseudo-mixer and its polynomial eigenrow on the very same
certified support supplied by Lemma 25 (Theorem 36, pp. 19--20, 33--35). -/
theorem t36_selectedWitness_exists {q m : ℕ}
    (I : T36InputCode q m)
    (hNotZero : ¬ T36CaseZeroSentence I) :
    ∃ F : Finset (Fin m),
      ∃ w : BoundedSupportWord q (2 ^ (m * (m + 1))),
        T36BottomComponentCertificate
            (decodeAlgebraicMatrixFamily I.entries.entries) F ∧
          0 < w.1.length ∧
          ListPseudoMixes
            (decodeAlgebraicMatrixFamily I.entries.entries) F w.1 ∧
          ∃ x : Fin m → ℝ, ∃ ρ : ℝ,
            PseudoMixerEigenrowPolynomialConditions
              (decodeAlgebraicMatrixFamily I.entries.entries) F w.1 x ρ := by
  classical
  let M := decodeAlgebraicMatrixFamily I.entries.entries
  have hspec := t36_input_nonneg_superfair I
  have hnotCaseZero : ¬ CaseZero M := by
    intro hzero
    exact hNotZero ((t36_caseZero_sentence_iff I).2 hzero)
  have hnon : ∃ (i : Fin m) (E : Finset (Fin m)),
      (supportSelector M).Reaches {i} E ∧
        (supportSelector M).ClosedState E ∧ E ≠ ∅ := by
    by_contra hnone
    apply hnotCaseZero
    intro i E hreach hclosed
    by_contra hE
    exact hnone ⟨i, E, hreach, hclosed, hE⟩
  obtain ⟨F, hF⟩ := t36_input_bottom_component_exists I hnon
  have hFne : F.Nonempty := hF.1
  have hFclosed : (supportSelector M).ClosedState F := hF.2.1
  obtain ⟨w, hw⟩ :=
    hF.2.2.2.2.2 F (Selector.Reaches.refl (supportSelector M) F)
  obtain ⟨w₁, hw₁, hpseudo₁⟩ :=
    listPseudoMixes_positive_word I.alphabet_pos M F hFne hFclosed w hw
  obtain ⟨w₂, hw₂, hpseudo₂, hwlen₂⟩ :=
    pseudoMixing_short_positive_word M F ⟨w₁, hw₁, hpseudo₁⟩
  obtain ⟨x, ρ, hEigen⟩ :=
    pseudoMixerEigenrowPolynomialConditions_exists
      M hspec.1 F hFne w₂ hpseudo₂
  exact ⟨F, ⟨w₂, hwlen₂⟩, hF, hw₂, hpseudo₂, x, ρ, hEigen⟩

/-- The finite Case 0, Case 1, and Case 2 predicates of Theorem 36
are exhaustive (pp. 33--35). -/
theorem t36_cases_exhaustive {q m : ℕ} (I : T36InputCode q m) :
    T36CaseZeroSentence I ∨
      T36CaseOneSentence I ∨ T36CaseTwoSentence I := by
  classical
  let M := decodeAlgebraicMatrixFamily I.entries.entries
  have hspec := t36_input_nonneg_superfair I
  by_cases hzero : T36CaseZeroSentence I
  · exact Or.inl hzero
  · obtain ⟨F, w, hF, hw, hpseudo, x, ρ, hEigen⟩ :=
      t36_selectedWitness_exists I hzero
    have hxNonneg : NonnegRow x :=
      t36CaseClassification_nonnegative_of_support F x hEigen.1
    have hComplement :=
      t36_caseOnePolynomial_iff_not_caseTwoPolynomial
        I.alphabet_pos M hspec.1 hspec.2 x hxNonneg
    by_cases hTwo : CaseTwoPolynomialConditions M x
    · exact Or.inr (Or.inr
        ⟨F, w, hF, hw, hpseudo, ⟨x, ρ, hEigen, hxNonneg, hTwo⟩⟩)
    · exact Or.inr (Or.inl
        ⟨F, w, hF, hw, hpseudo,
          ⟨x, ρ, hEigen, hxNonneg, hComplement.mpr hTwo⟩⟩)

/-- Case 1 and Case 2 cannot both hold for a Theorem 36 input.
The independent-choice theorem transfers Case 1 to the Case 2
witness, where the fixed-row complement excludes it (pp. 33--35). -/
theorem t36_caseOne_caseTwo_disjoint {q m : ℕ}
    (I : T36InputCode q m) :
    ¬ (T36CaseOneSentence I ∧ T36CaseTwoSentence I) := by
  let M := decodeAlgebraicMatrixFamily I.entries.entries
  rintro ⟨hOneSentence, hTwoSentence⟩
  rcases hOneSentence with
    ⟨F, u, hF, _huPos, huPseudo, hOneAt⟩
  rcases hTwoSentence with
    ⟨G, v, hG, _hvPos, hvPseudo, hTwoAt⟩
  rcases hOneAt with ⟨x, ρ, hxEigen, _hxNonneg, hOne⟩
  rcases hTwoAt with ⟨y, σ, hyEigen, hyNonneg, hTwo⟩
  have hspec := t36_input_nonneg_superfair I
  have hIndependent :=
    t36_selected_eigenrow_cases_independent
      I.alphabet_pos M hspec.1 hspec.2
      F G hF hG u v huPseudo hvPseudo x y ρ σ hxEigen hyEigen
  have hOneY : CaseOnePolynomialConditions M y :=
    hIndependent.2.mp hOne
  have hComplement :=
    t36_caseOnePolynomial_iff_not_caseTwoPolynomial
      I.alphabet_pos M hspec.1 hspec.2 y hyNonneg
  exact hComplement.mp hOneY hTwo

/-- Case 0 and Case 1 are disjoint: the Case 1 sentence supplies a
nonempty certified closed support reachable from a singleton. -/
theorem t36_caseZero_caseOne_disjoint {q m : ℕ}
    (I : T36InputCode q m) :
    ¬ (T36CaseZeroSentence I ∧ T36CaseOneSentence I) := by
  let M := decodeAlgebraicMatrixFamily I.entries.entries
  rintro ⟨hZero, hOne⟩
  rcases hOne with ⟨F, _w, hF, _hw, _hpseudo, _hAt⟩
  have hnot : ¬ CaseZero M :=
    t36CaseClassification_not_caseZero_of_certificate M F hF
  exact hnot ((t36_caseZero_sentence_iff I).mp hZero)

/-- Case 0 and Case 2 are disjoint: the Case 2 sentence supplies a
nonempty certified closed support reachable from a singleton. -/
theorem t36_caseZero_caseTwo_disjoint {q m : ℕ}
    (I : T36InputCode q m) :
    ¬ (T36CaseZeroSentence I ∧ T36CaseTwoSentence I) := by
  let M := decodeAlgebraicMatrixFamily I.entries.entries
  rintro ⟨hZero, hTwo⟩
  rcases hTwo with ⟨F, _w, hF, _hw, _hpseudo, _hAt⟩
  have hnot : ¬ CaseZero M :=
    t36CaseClassification_not_caseZero_of_certificate M F hF
  exact hnot ((t36_caseZero_sentence_iff I).mp hZero)

/-- The finite Case 1 sentence is equivalent to the Case 1 polynomial
test at any supplied positive-length pseudo-mixing eigenrow on a
certified support (Theorem 36, pp. 33--35). -/
theorem t36_caseOneSentence_iff_selected {q m : ℕ}
    (I : T36InputCode q m)
    (F : Finset (Fin m))
    (hF : T36BottomComponentCertificate
      (decodeAlgebraicMatrixFamily I.entries.entries) F)
    (w : List (Fin q)) (hw : 0 < w.length)
    (hpseudo : ListPseudoMixes
      (decodeAlgebraicMatrixFamily I.entries.entries) F w)
    (x : Fin m → ℝ) (ρ : ℝ)
    (hEigen : PseudoMixerEigenrowPolynomialConditions
      (decodeAlgebraicMatrixFamily I.entries.entries) F w x ρ) :
    T36CaseOneSentence I ↔
      CaseOnePolynomialConditions
        (decodeAlgebraicMatrixFamily I.entries.entries) x := by
  let M := decodeAlgebraicMatrixFamily I.entries.entries
  have hspec := t36_input_nonneg_superfair I
  constructor
  · rintro ⟨F', w', hF', _hw', hpseudo', hAt⟩
    rcases hAt with ⟨x', ρ', hEigen', _hxNonneg', hOne'⟩
    have hIndependent :=
      t36_selected_eigenrow_cases_independent
        I.alphabet_pos M hspec.1 hspec.2
        F' F hF' hF w' w hpseudo' hpseudo x' x ρ' ρ hEigen' hEigen
    exact hIndependent.2.mp hOne'
  · intro hOne
    obtain ⟨w', hwpos', hpseudo', hwlen'⟩ :=
      pseudoMixing_short_positive_word M F ⟨w, hw, hpseudo⟩
    obtain ⟨y, σ, hEigen'⟩ :=
      pseudoMixerEigenrowPolynomialConditions_exists
        M hspec.1 F hF.1 w' hpseudo'
    have hIndependent :=
      t36_selected_eigenrow_cases_independent
        I.alphabet_pos M hspec.1 hspec.2
        F F hF hF w w' hpseudo hpseudo' x y ρ σ hEigen hEigen'
    have hOne' : CaseOnePolynomialConditions M y :=
      hIndependent.2.mp hOne
    have hyNonneg : NonnegRow y :=
      t36CaseClassification_nonnegative_of_support F y hEigen'.1
    have hAt' : T36CaseOneAt M F w' :=
      ⟨y, σ, hEigen', hyNonneg, hOne'⟩
    exact ⟨F, ⟨w', hwlen'⟩, hF, hwpos', hpseudo', hAt'⟩

/-- The finite Case 2 sentence is equivalent to the Case 2 polynomial
test at any supplied positive-length pseudo-mixing eigenrow on a
certified support (Theorem 36, pp. 33--35). -/
theorem t36_caseTwoSentence_iff_selected {q m : ℕ}
    (I : T36InputCode q m)
    (F : Finset (Fin m))
    (hF : T36BottomComponentCertificate
      (decodeAlgebraicMatrixFamily I.entries.entries) F)
    (w : List (Fin q)) (hw : 0 < w.length)
    (hpseudo : ListPseudoMixes
      (decodeAlgebraicMatrixFamily I.entries.entries) F w)
    (x : Fin m → ℝ) (ρ : ℝ)
    (hEigen : PseudoMixerEigenrowPolynomialConditions
      (decodeAlgebraicMatrixFamily I.entries.entries) F w x ρ) :
    T36CaseTwoSentence I ↔
      CaseTwoPolynomialConditions
        (decodeAlgebraicMatrixFamily I.entries.entries) x := by
  let M := decodeAlgebraicMatrixFamily I.entries.entries
  have hspec := t36_input_nonneg_superfair I
  constructor
  · rintro ⟨F', w', hF', _hw', hpseudo', hAt⟩
    rcases hAt with ⟨x', ρ', hEigen', _hxNonneg', hTwo'⟩
    have hIndependent :=
      t36_selected_eigenrow_cases_independent
        I.alphabet_pos M hspec.1 hspec.2
        F' F hF' hF w' w hpseudo' hpseudo x' x ρ' ρ hEigen' hEigen
    exact hIndependent.1.mp hTwo'
  · intro hTwo
    obtain ⟨w', hwpos', hpseudo', hwlen'⟩ :=
      pseudoMixing_short_positive_word M F ⟨w, hw, hpseudo⟩
    obtain ⟨y, σ, hEigen'⟩ :=
      pseudoMixerEigenrowPolynomialConditions_exists
        M hspec.1 F hF.1 w' hpseudo'
    have hIndependent :=
      t36_selected_eigenrow_cases_independent
        I.alphabet_pos M hspec.1 hspec.2
        F F hF hF w w' hpseudo hpseudo' x y ρ σ hEigen hEigen'
    have hTwo' : CaseTwoPolynomialConditions M y :=
      hIndependent.1.mp hTwo
    have hyNonneg : NonnegRow y :=
      t36CaseClassification_nonnegative_of_support F y hEigen'.1
    have hAt' : T36CaseTwoAt M F w' :=
      ⟨y, σ, hEigen', hyNonneg, hTwo'⟩
    exact ⟨F, ⟨w', hwlen'⟩, hF, hwpos', hpseudo', hAt'⟩

end Agafonov

#print axioms Agafonov.t36_selectedWitness_exists
#print axioms Agafonov.t36_cases_exhaustive
#print axioms Agafonov.t36_caseOne_caseTwo_disjoint
#print axioms Agafonov.t36_caseZero_caseOne_disjoint
#print axioms Agafonov.t36_caseZero_caseTwo_disjoint
#print axioms Agafonov.t36_caseOneSentence_iff_selected
#print axioms Agafonov.t36_caseTwoSentence_iff_selected
