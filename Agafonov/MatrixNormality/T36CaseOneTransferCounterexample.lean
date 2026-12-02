import Agafonov.MatrixNormality.T36FiniteDecisionSpec
import Agafonov.MatrixNormality.T36PolynomialConditions
import Agafonov.MatrixNormality.T36SentenceReverse
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# A counterexample to arbitrary-row risk transfer

The optional reverse implication accompanying Theorem 36 of
Bienvenu, Cifuentes, and Gimbert, arXiv:2604.12457v1,
assumes that positive risk on an arbitrary nonnegative row transfers
to a supported pseudo-mixing eigenrow. The explicit two-letter,
two-state family below is strictly positive and fair, yet its
normalized positive eigenrow has zero defect while another positive
normalized row has positive risk. Thus the additional transfer
hypothesis, not the conditional implication itself, is false.
The statements are about the real matrices `t36TransferFamily`; an
input code with rational entries decoding to this family exists but is
not constructed here.
-/

namespace Agafonov

open scoped BigOperators

/-- Two strictly positive rational letter matrices, with constant
columns and opposite row biases. -/
noncomputable def t36TransferFamily : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ :=
  fun a i _j =>
    if a = 0 then
      if i = 0 then 3 / 4 else 1 / 4
    else if i = 0 then 1 / 4 else 3 / 4

/-- The row witnessing transient positive risk. -/
noncomputable def t36TransferRiskRow : Fin 2 → ℝ :=
  fun i => if i = 0 then 3 / 4 else 1 / 4

/-- The normalized stationary row of both letter matrices. -/
noncomputable def t36TransferEigenrow : Fin 2 → ℝ :=
  fun _ => 1 / 2

/-- Both letter matrices have strictly positive entries. -/
theorem t36TransferFamily_positive :
    ∀ a i j, 0 < t36TransferFamily a i j := by
  intro a i j
  fin_cases a <;> fin_cases i <;> fin_cases j <;>
    norm_num [t36TransferFamily]

/-- In particular, the family is entrywise nonnegative. -/
theorem t36TransferFamily_nonnegative :
    ∀ a i j, 0 ≤ t36TransferFamily a i j := by
  intro a i j
  exact (t36TransferFamily_positive a i j).le

/-- The two complementary letter-row sums give exact fairness. -/
theorem t36TransferFamily_fair :
    FairRows t36TransferFamily := by
  intro v _hv
  simp only [Fin.sum_univ_two]
  simp [RowMass, Matrix.vecMul, dotProduct, Fin.sum_univ_two,
    t36TransferFamily]
  ring

/-- Fairness implies the superfairness required by the risk criterion. -/
theorem t36TransferFamily_superfair :
    SuperfairRows t36TransferFamily :=
  t36TransferFamily_fair.superfairRows

/-- Every coordinate reaches every other coordinate in one letter. -/
theorem t36TransferFamily_star :
    StarCondition t36TransferFamily := by
  intro i j
  refine ⟨[0], ?_⟩
  simpa [wordMatrixList] using
    t36TransferFamily_positive (0 : Fin 2) i j

/-- The risk row has nonnegative entries. -/
theorem t36TransferRiskRow_nonnegative :
    NonnegRow t36TransferRiskRow := by
  intro i
  fin_cases i <;> norm_num [t36TransferRiskRow]

private theorem t36TransferRiskRow_mass :
    RowMass t36TransferRiskRow = 1 := by
  norm_num [RowMass, t36TransferRiskRow, Fin.sum_univ_two]

private theorem t36TransferRiskRow_second_mass :
    RowMass (Matrix.vecMul t36TransferRiskRow
      (t36TransferFamily 1)) = 3 / 4 := by
  norm_num [RowMass, Matrix.vecMul, dotProduct, Fin.sum_univ_two,
    t36TransferRiskRow, t36TransferFamily]

/-- The empty prefix and second letter have defect exactly one quarter,
so the risk row satisfies the finite Case 1 polynomial condition. -/
theorem t36TransferRiskRow_caseOnePolynomial :
    CaseOnePolynomialConditions t36TransferFamily t36TransferRiskRow := by
  refine ⟨⟨[], by norm_num⟩, 1, ?_⟩
  rw [t36DefectPolynomialValue_eq_massDifference]
  simp [wordMatrixList, t36TransferRiskRow_mass,
    t36TransferRiskRow_second_mass]
  norm_num

/-- The compiled finite-defect characterization gives positive risk. -/
theorem t36TransferRiskRow_positiveRisk :
    CaseOneRiskCondition t36TransferFamily t36TransferRiskRow := by
  exact
    (caseOnePolynomialConditions_iff_positiveRisk
      (by norm_num) t36TransferFamily
      t36TransferFamily_nonnegative t36TransferFamily_superfair
      t36TransferRiskRow t36TransferRiskRow_nonnegative).mpr
        t36TransferRiskRow_caseOnePolynomial

private theorem t36TransferEigenrow_letter (a : Fin 2) :
    Matrix.vecMul t36TransferEigenrow (t36TransferFamily a) =
      t36TransferEigenrow := by
  funext j
  fin_cases a <;> fin_cases j <;>
    norm_num [Matrix.vecMul, dotProduct, Fin.sum_univ_two,
      t36TransferEigenrow, t36TransferFamily]

private theorem t36TransferEigenrow_word (w : List (Fin 2)) :
    Matrix.vecMul t36TransferEigenrow
      (wordMatrixList t36TransferFamily w) =
      t36TransferEigenrow := by
  induction w with
  | nil =>
      simp [wordMatrixList]
  | cons a w ih =>
      simp only [wordMatrixList, List.map_cons, List.prod_cons]
      rw [← Matrix.vecMul_vecMul, t36TransferEigenrow_letter]
      simpa only [wordMatrixList] using ih

/-- The stationary row satisfies the supported positive eigenrow
polynomial equations for the one-letter pseudo-mixer. -/
theorem t36TransferEigenrow_polynomial :
    PseudoMixerEigenrowPolynomialConditions t36TransferFamily
      (Finset.univ : Finset (Fin 2)) [0] t36TransferEigenrow 1 := by
  have hword :
      wordMatrixList t36TransferFamily [0] =
        t36TransferFamily 0 := by
    simp [wordMatrixList]
  refine ⟨?_, ?_, by norm_num, ?_⟩
  · constructor
    · intro i _hi
      norm_num [t36TransferEigenrow]
    · intro i hi
      exact False.elim (hi (Finset.mem_univ i))
  · norm_num [RowMass, t36TransferEigenrow, Fin.sum_univ_two]
  · intro j
    rw [hword, congrFun (t36TransferEigenrow_letter 0) j]
    simp

/-- Every finite short-word defect is zero on the stationary row. -/
theorem t36TransferEigenrow_zeroDefects :
    CaseTwoPolynomialConditions t36TransferFamily
      t36TransferEigenrow := by
  intro w a
  rw [t36DefectPolynomialValue_eq_massDifference]
  rw [t36TransferEigenrow_word w.1, t36TransferEigenrow_letter a]
  simp

/-- In particular the stationary row does not satisfy Case 1. -/
theorem t36TransferEigenrow_not_caseOne :
    ¬ CaseOnePolynomialConditions t36TransferFamily
      t36TransferEigenrow := by
  rintro ⟨w, a, hpos⟩
  have hz := t36TransferEigenrow_zeroDefects w a
  rw [hz] at hpos
  exact (lt_irrefl (0 : ℝ)) hpos

/-- Every nonempty support is mapped to the full support by one letter. -/
private theorem t36Transfer_step_nonempty
    (E : Finset (Fin 2)) (hE : E.Nonempty) (a : Fin 2) :
    (supportSelector t36TransferFamily).step E a = Finset.univ := by
  classical
  ext j
  change
    (j ∈ Finset.univ.filter
      (fun k => ∃ i ∈ E, 0 < t36TransferFamily a i k)) ↔
    j ∈ (Finset.univ : Finset (Fin 2))
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
  obtain ⟨i, hi⟩ := hE
  exact ⟨i, hi, t36TransferFamily_positive a i j⟩

/-- The full support is fixed by every word. -/
private theorem t36Transfer_run_univ (w : List (Fin 2)) :
    (supportSelector t36TransferFamily).run
      (Finset.univ : Finset (Fin 2)) w = Finset.univ := by
  induction w with
  | nil => rfl
  | cons a w ih =>
      change (supportSelector t36TransferFamily).run
        ((supportSelector t36TransferFamily).step Finset.univ a) w =
        Finset.univ
      rw [t36Transfer_step_nonempty Finset.univ
        ⟨0, Finset.mem_univ 0⟩ a]
      exact ih

/-- A word with one letter followed by any suffix sends every
nonempty support to the full support. -/
private theorem t36Transfer_run_nonempty_cons
    (E : Finset (Fin 2)) (hE : E.Nonempty)
    (a : Fin 2) (w : List (Fin 2)) :
    (supportSelector t36TransferFamily).run E (a :: w) =
      Finset.univ := by
  change (supportSelector t36TransferFamily).run
    ((supportSelector t36TransferFamily).step E a) w = Finset.univ
  rw [t36Transfer_step_nonempty E hE a]
  exact t36Transfer_run_univ w

/-- Either individual letter pseudo-mixes the full support; here
the first letter is selected. -/
theorem t36TransferFamily_pseudoMixer :
    ListPseudoMixes t36TransferFamily
      (Finset.univ : Finset (Fin 2)) [0] := by
  constructor
  · exact t36Transfer_run_univ [0]
  · intro i _hi
    left
    exact t36Transfer_run_nonempty_cons {i} ⟨i, by simp⟩ 0 []

/-- The full support is the only nonempty closed support. -/
theorem t36TransferFamily_closedSupport_unique
    (E : Finset (Fin 2)) (hE : E.Nonempty)
    (hClosed : (supportSelector t36TransferFamily).ClosedState E) :
    E = Finset.univ := by
  have hreach :
      (supportSelector t36TransferFamily).Reaches E Finset.univ :=
    ⟨[0], t36Transfer_run_nonempty_cons E hE 0 []⟩
  obtain ⟨w, hw⟩ := hClosed Finset.univ hreach
  rw [t36Transfer_run_univ w] at hw
  exact hw.symm

/-- The full support satisfies every clause of the bottom-component
certificate from Lemma 25 and Theorem 36. -/
theorem t36TransferFamily_bottomCertificate :
    T36BottomComponentCertificate t36TransferFamily
      (Finset.univ : Finset (Fin 2)) := by
  refine ⟨⟨0, Finset.mem_univ 0⟩, ?_, ?_, ?_, ?_, ?_⟩
  · intro E hReach
    obtain ⟨w, hw⟩ := hReach
    have hE : E = (Finset.univ : Finset (Fin 2)) := by
      rw [← hw]
      exact t36Transfer_run_univ w
    rw [hE]
    exact ⟨[], rfl⟩
  · intro i
    refine ⟨Finset.univ, ?_, Finset.mem_univ i⟩
    exact ⟨⟨[], by norm_num⟩, rfl⟩
  · intro i
    exact ⟨⟨[0], by norm_num⟩,
      t36Transfer_run_nonempty_cons {i} ⟨i, by simp⟩ 0 []⟩
  · intro _i E _hReach _hClosed hE
    have hE' : E.Nonempty := Finset.nonempty_iff_ne_empty.mpr hE
    exact ⟨[0], t36Transfer_run_nonempty_cons E hE' 0 []⟩
  · intro E hReach
    obtain ⟨w, hw⟩ := hReach
    have hE : E = (Finset.univ : Finset (Fin 2)) := by
      rw [← hw]
      exact t36Transfer_run_univ w
    rw [hE]
    exact ⟨[0], t36TransferFamily_pseudoMixer⟩

/-- The exact fixed-witness transfer from the transient risk row to
the supported eigenrow is false. -/
theorem t36Transfer_selectedWitness_false :
    ¬ (∀ (y : Fin 2 → ℝ) (ρ : ℝ),
      PseudoMixerEigenrowPolynomialConditions t36TransferFamily
        (Finset.univ : Finset (Fin 2)) [0] y ρ →
      NonnegRow t36TransferRiskRow →
      CaseOneRiskCondition t36TransferFamily t36TransferRiskRow →
      CaseOnePolynomialConditions t36TransferFamily y) := by
  intro h
  exact t36TransferEigenrow_not_caseOne
    (h t36TransferEigenrow 1 t36TransferEigenrow_polynomial
      t36TransferRiskRow_nonnegative t36TransferRiskRow_positiveRisk)

/-- Even with the bottom-component certificate and pseudo-mixer
premises, the universal transfer hypothesis of the optional Case 1
reverse implication is false. -/
theorem t36Transfer_universalHypothesis_false :
    ¬ (∀ F : Finset (Fin 2),
      T36BottomComponentCertificate t36TransferFamily F →
      ∀ (w : List (Fin 2)), 0 < w.length →
        ListPseudoMixes t36TransferFamily F w →
      ∀ (y : Fin 2 → ℝ) (ρ : ℝ),
        PseudoMixerEigenrowPolynomialConditions
          t36TransferFamily F w y ρ →
        NonnegRow t36TransferRiskRow →
        CaseOneRiskCondition t36TransferFamily t36TransferRiskRow →
        CaseOnePolynomialConditions t36TransferFamily y) := by
  intro h
  have hpoly :
      CaseOnePolynomialConditions t36TransferFamily
        t36TransferEigenrow :=
    h Finset.univ t36TransferFamily_bottomCertificate [0]
      (by simp) t36TransferFamily_pseudoMixer
      t36TransferEigenrow 1 t36TransferEigenrow_polynomial
      t36TransferRiskRow_nonnegative t36TransferRiskRow_positiveRisk
  exact t36TransferEigenrow_not_caseOne hpoly

end Agafonov

#print axioms Agafonov.t36TransferFamily_positive
#print axioms Agafonov.t36TransferFamily_nonnegative
#print axioms Agafonov.t36TransferFamily_fair
#print axioms Agafonov.t36TransferFamily_superfair
#print axioms Agafonov.t36TransferFamily_star
#print axioms Agafonov.t36TransferRiskRow_nonnegative
#print axioms Agafonov.t36TransferRiskRow_caseOnePolynomial
#print axioms Agafonov.t36TransferRiskRow_positiveRisk
#print axioms Agafonov.t36TransferEigenrow_polynomial
#print axioms Agafonov.t36TransferEigenrow_zeroDefects
#print axioms Agafonov.t36TransferEigenrow_not_caseOne
#print axioms Agafonov.t36TransferFamily_pseudoMixer
#print axioms Agafonov.t36TransferFamily_closedSupport_unique
#print axioms Agafonov.t36TransferFamily_bottomCertificate
#print axioms Agafonov.t36Transfer_selectedWitness_false
#print axioms Agafonov.t36Transfer_universalHypothesis_false
