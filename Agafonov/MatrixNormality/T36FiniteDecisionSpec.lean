import Agafonov.MatrixNormality.AlgebraicRealEncoding
import Agafonov.MatrixNormality.SupportBottomComponent
import Agafonov.MatrixNormality.SupportReachabilityBound
import Agafonov.MatrixNormality.T36PolynomialConditions
import Agafonov.MatrixNormality.StableCapitalGeometry

/-!
# Finite decision specifications for Theorem 36

This module packages the finite support and polynomial predicates for
Cases 0, 1, and 2 of Bienvenu, Cifuentes, and Gimbert, Theorem 36,
arXiv:2604.12457v1, pp. 33--35. The pseudo-mixing length bound
2^(m*(m+1)) bounds a search range, not decision complexity.

The component certificate records the actual clauses of
`lemma25_bottom_component`: a nonempty closed state; bounded access
from it to a support containing each coordinate; bounded access from
each singleton to it; return to it from each nonempty closed support
reached from a singleton; and a pseudo-mixer for each support reachable
from the component. The source theorem gives no unrestricted
"never re-enters" alternative for arbitrary singleton trajectories.

The star condition alone need not give a nonempty closed state, since
Case 0 is allowed. Thus component existence takes Lemma 25's non-null
closed-support witness as an explicit additional hypothesis.

The bounded-path Decidable value is noncomputable: it uses classical
decidable equality on finite supports and `Fintype.ofFinite`. No
declaration here is an effective decision procedure over exact
algebraic input.
-/

namespace Agafonov
noncomputable section

/-- An exact algebraic superfair matrix family satisfying the connectivity
hypothesis used in Theorem 36, pp. 32--33. -/
structure T36InputCode (q m : ℕ) where
  entries : AlgebraicSuperfairMatrixFamilyCode q m
  alphabet_pos : 0 < q
  star : StarCondition (decodeAlgebraicMatrixFamily entries.entries)

/-- Decoding a Theorem 36 input gives a nonnegative, superfair family. -/
theorem t36_input_nonneg_superfair {q m : ℕ} (I : T36InputCode q m) :
    NonnegativeEntryCondition (decodeAlgebraicMatrixFamily I.entries.entries) ∧
      SuperfairRows (decodeAlgebraicMatrixFamily I.entries.entries) := by
  exact algebraicSuperfairMatrixFamilyCode_decoded_spec I.entries

/-- The alphabet of a Theorem 36 input code is nonempty. -/
theorem t36_input_alphabet_pos {q m : ℕ} (I : T36InputCode q m) : 0 < q :=
  I.alphabet_pos

/-- The finite bounded-path predicate for Case 0, Theorem 36, pp. 33:24--30. -/
def T36CaseZeroSentence {q m : ℕ} (I : T36InputCode q m) : Prop :=
  CaseZeroBoundedPaths (decodeAlgebraicMatrixFamily I.entries.entries)

/-- The finite Case 0 sentence is equivalent to the support-automaton definition. -/
theorem t36_caseZero_sentence_iff {q m : ℕ} (I : T36InputCode q m) :
    T36CaseZeroSentence I ↔ CaseZero (decodeAlgebraicMatrixFamily I.entries.entries) := by
  exact (caseZero_finite_decision_equiv
    (decodeAlgebraicMatrixFamily I.entries.entries)).symm

/-- A support path witnessed by a word of length at most K, as in Theorem 36. -/
def T36BoundedSupportPath {q m : ℕ} (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (E F : Finset (Fin m)) (K : ℕ) : Prop :=
  ∃ w : BoundedSupportWord q K, (supportSelector M).run E w.1 = F

/-- A noncomputable classical Decidable value for bounded paths. It uses
`Fintype.ofFinite` and classical equality on finite supports; it is not
an effective algebraic-input decision procedure (Theorem 36, pp. 33--35). -/
noncomputable def t36BoundedSupportPathDecidable {q m : ℕ}
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ) (E F : Finset (Fin m)) (K : ℕ) :
    Decidable (T36BoundedSupportPath M E F K) := by
  classical
  letI : Finite (BoundedSupportWord q K) := boundedSupportWord_finite q K
  letI : Fintype (BoundedSupportWord q K) := Fintype.ofFinite (BoundedSupportWord q K)
  letI : DecidableEq (Finset (Fin m)) := Classical.decEq (Finset (Fin m))
  unfold T36BoundedSupportPath
  infer_instance

/-- The Lemma 25 bottom-component certificate (pp. 19:22--20:25):
bounded access to every coordinate and from every singleton, the
closed-support return clause, and pseudo-mixers for all reachable supports. -/
def T36BottomComponentCertificate {q m : ℕ}
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ) (F : Finset (Fin m)) : Prop :=
  F.Nonempty ∧ (supportSelector M).ClosedState F ∧
    (∀ i : Fin m, ∃ E : Finset (Fin m),
      T36BoundedSupportPath M F E (2 ^ m - 1) ∧ i ∈ E) ∧
    (∀ i : Fin m, T36BoundedSupportPath M {i} F (2 ^ m - 1)) ∧
    (∀ (i : Fin m) (E : Finset (Fin m)),
      (supportSelector M).Reaches {i} E → (supportSelector M).ClosedState E →
      E ≠ ∅ → (supportSelector M).Reaches E F) ∧
    (∀ E : Finset (Fin m), (supportSelector M).Reaches F E →
      ∃ w : List (Fin q), ListPseudoMixes M E w)

/-- Shorten a singleton-to-support path using the finite support-state bound
2^m - 1 of Theorem 36, pp. 33:24--30. -/
private theorem t36_bounded_path_of_reaches {q m : ℕ}
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ) (i : Fin m) (E : Finset (Fin m))
    (h : (supportSelector M).Reaches {i} E) :
    T36BoundedSupportPath M {i} E (2 ^ m - 1) := by
  obtain ⟨w, hw, hrun⟩ := (supportReachability_finite_bound M i E).mp h
  exact ⟨⟨w, hw⟩, hrun⟩

/-- Shorten access from F to a support containing a given coordinate.
Union preservation reduces the path to one from a singleton
(Lemma 25 and Theorem 36, pp. 19:22--20:25 and 33:24--30). -/
private theorem t36_bounded_component_cover {q m : ℕ}
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ) (hM : NonnegativeEntryCondition M)
    (F : Finset (Fin m))
    (hcover : ∀ i : Fin m, ∃ E, (supportSelector M).Reaches F E ∧ i ∈ E)
    (i : Fin m) :
    ∃ E : Finset (Fin m),
      T36BoundedSupportPath M F E (2 ^ m - 1) ∧ i ∈ E := by
  obtain ⟨E, ⟨w, hw⟩, hi⟩ := hcover i
  rw [← hw] at hi
  have hsplit : ∃ j ∈ F, i ∈ (supportSelector M).run {j} w := by
    rw [supportSelector_run M hM F w] at hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    rcases hi with ⟨j, hj, hpos⟩
    refine ⟨j, hj, ?_⟩
    rw [supportSelector_run M hM {j} w]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨j, by simp, hpos⟩
  obtain ⟨j, hj, hji⟩ := hsplit
  let E' := (supportSelector M).run {j} w
  obtain ⟨v, hv, hshort⟩ :=
    (supportReachability_finite_bound M j E').mp ⟨w, rfl⟩
  have hsub : ({j} : Finset (Fin m)) ⊆ F := Finset.singleton_subset_iff.mpr hj
  have hsubset : (supportSelector M).run {j} v ⊆ (supportSelector M).run F v := by
    rw [supportSelector_run M hM {j} v, supportSelector_run M hM F v]
    intro k hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
    rcases hk with ⟨u, hu, hp⟩
    exact ⟨u, hsub hu, hp⟩
  have hiShort : i ∈ (supportSelector M).run {j} v := by
    rw [hshort]
    exact hji
  refine ⟨(supportSelector M).run F v, ?_, hsubset hiShort⟩
  exact ⟨⟨v, hv⟩, rfl⟩

/-- Lemma 25 supplies the component certificate from star and a non-null
closed-support witness. The extra witness is necessary because star alone
also permits Case 0. -/
theorem t36_input_bottom_component_exists {q m : ℕ} (I : T36InputCode q m)
    (hnon : ∃ (i : Fin m) (E : Finset (Fin m)),
      (supportSelector (decodeAlgebraicMatrixFamily I.entries.entries)).Reaches {i} E ∧
      (supportSelector (decodeAlgebraicMatrixFamily I.entries.entries)).ClosedState E ∧
      E ≠ ∅) :
    ∃ F : Finset (Fin m),
      T36BottomComponentCertificate (decodeAlgebraicMatrixFamily I.entries.entries) F := by
  let M := decodeAlgebraicMatrixFamily I.entries.entries
  have hspec := t36_input_nonneg_superfair I
  rcases lemma25_bottom_component M hspec.1 I.star hnon with
    ⟨F, hFne, hFc, hcover, hsingle, hreturn, hpseudo⟩
  refine ⟨F, hFne, hFc, ?_, ?_, hreturn, hpseudo⟩
  · intro i
    exact t36_bounded_component_cover M hspec.1 F hcover i
  · intro i
    exact t36_bounded_path_of_reaches M i F (hsingle i)

/-- Case 1 at a support and pseudo-mixing word, using the polynomial
defect condition of Theorem 36, pp. 33--34. -/
def T36CaseOneAt {q m : ℕ} (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (F : Finset (Fin m)) (w : List (Fin q)) : Prop :=
  ∃ x : Fin m → ℝ, ∃ ρ : ℝ,
    PseudoMixerEigenrowPolynomialConditions M F w x ρ ∧
      NonnegRow x ∧ CaseOnePolynomialConditions M x

/-- Case 2 at a support and pseudo-mixing word, using the polynomial
defect condition of Theorem 36, pp. 33--34. -/
def T36CaseTwoAt {q m : ℕ} (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (F : Finset (Fin m)) (w : List (Fin q)) : Prop :=
  ∃ x : Fin m → ℝ, ∃ ρ : ℝ,
    PseudoMixerEigenrowPolynomialConditions M F w x ρ ∧
      NonnegRow x ∧ CaseTwoPolynomialConditions M x

/-- The Case 1 polynomial test is equivalent to positive risk at a fixed
pseudo-mixing witness (Theorem 36, pp. 33--34). -/
theorem t36_caseOneAt_iff_positiveRisk {q m : ℕ} (hq : 0 < q)
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ) (hM : ∀ a i j, 0 ≤ M a i j)
    (hsf : SuperfairRows M) (F : Finset (Fin m)) (w : List (Fin q)) :
    T36CaseOneAt M F w ↔
      (∃ x : Fin m → ℝ, ∃ ρ : ℝ,
        PseudoMixerEigenrowPolynomialConditions M F w x ρ ∧
          NonnegRow x ∧ CaseOneRiskCondition M x) := by
  constructor
  · rintro ⟨x, ρ, hEigen, hx, hPolynomial⟩
    exact ⟨x, ρ, hEigen, hx,
      (caseOnePolynomialConditions_iff_positiveRisk hq M hM hsf x hx).mpr hPolynomial⟩
  · rintro ⟨x, ρ, hEigen, hx, hRisk⟩
    exact ⟨x, ρ, hEigen, hx,
      (caseOnePolynomialConditions_iff_positiveRisk hq M hM hsf x hx).mp hRisk⟩

/-- The Case 2 polynomial test is equivalent to zero risk at a fixed
pseudo-mixing witness (Theorem 36, pp. 33--34). -/
theorem t36_caseTwoAt_iff_riskZero {q m : ℕ} (hq : 0 < q)
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ) (hM : ∀ a i j, 0 ≤ M a i j)
    (hsf : SuperfairRows M) (F : Finset (Fin m)) (w : List (Fin q)) :
    T36CaseTwoAt M F w ↔
      (∃ x : Fin m → ℝ, ∃ ρ : ℝ,
        PseudoMixerEigenrowPolynomialConditions M F w x ρ ∧
          NonnegRow x ∧ CaseTwoRiskCondition M x) := by
  constructor
  · rintro ⟨x, ρ, hEigen, hx, hPolynomial⟩
    exact ⟨x, ρ, hEigen, hx,
      (caseTwoPolynomialConditions_iff_riskZero hq M hM hsf x hx).mpr hPolynomial⟩
  · rintro ⟨x, ρ, hEigen, hx, hRisk⟩
    exact ⟨x, ρ, hEigen, hx,
      (caseTwoPolynomialConditions_iff_riskZero hq M hM hsf x hx).mp hRisk⟩

/-- The finite Case 1 sentence uses a bounded pseudo-mixing word and a
positive short-word defect (Theorem 36, pp. 33--34). -/
def T36CaseOneSentence {q m : ℕ} (I : T36InputCode q m) : Prop :=
  ∃ F : Finset (Fin m),
    ∃ w : BoundedSupportWord q (2 ^ (m * (m + 1))),
      T36BottomComponentCertificate (decodeAlgebraicMatrixFamily I.entries.entries) F ∧
        0 < w.1.length ∧
        ListPseudoMixes (decodeAlgebraicMatrixFamily I.entries.entries) F w.1 ∧
        T36CaseOneAt (decodeAlgebraicMatrixFamily I.entries.entries) F w.1

/-- The finite Case 2 sentence uses a bounded pseudo-mixing word and
vanishing short-word defects (Theorem 36, pp. 33--34). -/
def T36CaseTwoSentence {q m : ℕ} (I : T36InputCode q m) : Prop :=
  ∃ F : Finset (Fin m),
    ∃ w : BoundedSupportWord q (2 ^ (m * (m + 1))),
      T36BottomComponentCertificate (decodeAlgebraicMatrixFamily I.entries.entries) F ∧
        0 < w.1.length ∧
        ListPseudoMixes (decodeAlgebraicMatrixFamily I.entries.entries) F w.1 ∧
        T36CaseTwoAt (decodeAlgebraicMatrixFamily I.entries.entries) F w.1

end
end Agafonov

#print axioms Agafonov.t36_input_nonneg_superfair
#print axioms Agafonov.t36_input_alphabet_pos
#print axioms Agafonov.t36_caseZero_sentence_iff
#print axioms Agafonov.t36BoundedSupportPathDecidable
#print axioms Agafonov.t36_input_bottom_component_exists
#print axioms Agafonov.t36_caseOneAt_iff_positiveRisk
#print axioms Agafonov.t36_caseTwoAt_iff_riskZero
