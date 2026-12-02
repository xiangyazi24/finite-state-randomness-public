import Agafonov.MatrixNormality.T36SymbolicRows
import Agafonov.MatrixNormality.T36SemanticElimination
import Agafonov.MatrixNormality.T36CommonRootProducer
import Agafonov.MatrixNormality.T36StationaryETRCorrect
import Agafonov.MatrixNormality.T36ETRDecisionInterface
import Agafonov.MatrixNormality.T36CaseClassification

/-!
# The exact, oracle-free classification of Theorem 36

Bienvenu, Cifuentes, and Gimbert (2026), Theorem 36
(arXiv:2604.12457v1, pp. 33--35). A certified input has a common-root
packet (found by the certified search); the stationary linear system of
Case 2 is written with polynomial coefficients over that packet, and
division-free elimination decides, with exact rational arithmetic and
selected-root zero tests, whether it has a real solution. Case 0 is the
committed finite table test. The three flags are the exact truth values
of the three case sentences.
-/

namespace Agafonov

open T36Exact
open T36RationalPolynomialArray

/-- A real vector solves every polynomial row at the packet root iff it
solves every real equation of the evaluated list. -/
private theorem rows_gap_iff {n : ℕ} (x : ℝ) (rows : List (RPRow n))
    (y : Fin n → ℝ) :
    (∀ e ∈ rows, RPRow.gap x e y = 0) ↔
      ∀ eq ∈ rows.map (RPRow.eval x), y ⬝ᵥ eq.1 = eq.2 := by
  constructor
  · intro h eq heq
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp heq
    have h0 := h e he
    unfold RPRow.gap at h0
    unfold RPRow.eval
    simp only [dotProduct]
    have := sub_eq_zero.mp h0
    rw [← this]
    exact Finset.sum_congr rfl (fun i _ => mul_comm _ _)
  · intro h e he
    have h1 := h (RPRow.eval x e) (List.mem_map.mpr ⟨e, he, rfl⟩)
    unfold RPRow.gap
    unfold RPRow.eval at h1
    simp only [dotProduct] at h1
    rw [sub_eq_zero, ← h1]
    exact Finset.sum_congr rfl (fun i _ => mul_comm _ _)

/-- The stationary rows over a valid packet are solvable iff the Case 2
sentence holds. -/
def t36StationaryExactWith {q m : ℕ} (I : T36InputCode q m)
    (V : ValidPacket I) : Bool :=
  solveRowsBool V.val (t36StationaryRowsRP V.val)

theorem t36StationaryExactWith_correct {q m : ℕ}
    (I : T36InputCode q m) (V : ValidPacket I) :
    t36StationaryExactWith I V = true ↔ T36CaseTwoSentence I := by
  unfold t36StationaryExactWith
  rw [solveRowsBool_correct V, t36_caseTwoSentence_iff_stationaryFiniteSystem]
  apply exists_congr
  intro y
  rw [rows_gap_iff, t36StationaryRowsRP_eval V]
  rfl

/-- The oracle-free Case 2 test of a certified input. -/
def t36StationaryExact {q m : ℕ} (I : T36InputCode q m) : Bool :=
  t36StationaryExactWith I (produceCommonRoot I)

theorem t36StationaryExact_correct {q m : ℕ} (I : T36InputCode q m) :
    t36StationaryExact I = true ↔ T36CaseTwoSentence I :=
  t36StationaryExactWith_correct I (produceCommonRoot I)

theorem t36StationaryExact_iff_ETR {q m : ℕ} (I : T36InputCode q m) :
    t36StationaryExact I = true ↔
      T36ETRSatisfiable (t36StationaryETR I) :=
  (t36StationaryExact_correct I).trans
    (t36StationaryETR_iff_caseTwoSentence I).symm

/-- The three flags of the exact classifier: Case 0 by the finite table,
then Case 2 by the exact stationary test, Case 1 as its complement. -/
def t36ExactFlags {q m : ℕ} (I : T36InputCode q m) : T36CaseFlags :=
  if t36CaseZeroBool I = true then
    ⟨true, false, false⟩
  else
    ⟨false, !t36StationaryExact I, t36StationaryExact I⟩

theorem t36ExactFlags_correct {q m : ℕ} (I : T36InputCode q m) :
    ((t36ExactFlags I).caseZero = true ↔ T36CaseZeroSentence I) ∧
    ((t36ExactFlags I).caseOne = true ↔ T36CaseOneSentence I) ∧
    ((t36ExactFlags I).caseTwo = true ↔ T36CaseTwoSentence I) := by
  have hz := t36CaseZeroBool_correct I
  have h2 := t36StationaryExact_correct I
  by_cases hb : t36CaseZeroBool I = true
  · have hZ : T36CaseZeroSentence I := hz.mp hb
    have hno1 : ¬ T36CaseOneSentence I := fun h =>
      t36_caseZero_caseOne_disjoint I ⟨hZ, h⟩
    have hno2 : ¬ T36CaseTwoSentence I := fun h =>
      t36_caseZero_caseTwo_disjoint I ⟨hZ, h⟩
    have hf : t36ExactFlags I = ⟨true, false, false⟩ := by
      unfold t36ExactFlags
      rw [if_pos hb]
    rw [hf]
    refine ⟨?_, ?_, ?_⟩
    · exact ⟨fun _ => hZ, fun _ => rfl⟩
    · exact ⟨fun h => Bool.noConfusion h, fun h => (hno1 h).elim⟩
    · exact ⟨fun h => Bool.noConfusion h, fun h => (hno2 h).elim⟩
  · have hnZ : ¬ T36CaseZeroSentence I := fun h => hb (hz.mpr h)
    have hf : t36ExactFlags I =
        ⟨false, !t36StationaryExact I, t36StationaryExact I⟩ := by
      unfold t36ExactFlags
      rw [if_neg hb]
    rw [hf]
    refine ⟨⟨fun h => Bool.noConfusion h, fun h => (hnZ h).elim⟩, ?_, h2⟩
    constructor
    · intro h
      rcases t36_cases_exhaustive I with h0 | h1 | h2'
      · exact (hnZ h0).elim
      · exact h1
      · have : t36StationaryExact I = true := h2.mpr h2'
        have h' : (!t36StationaryExact I) = true := h
        rw [this] at h'
        exact Bool.noConfusion h'
    · intro h1
      have hn2 : ¬ T36CaseTwoSentence I := fun h =>
        t36_caseOne_caseTwo_disjoint I ⟨h1, h⟩
      have : t36StationaryExact I = false := by
        cases hh : t36StationaryExact I
        · rfl
        · exact (hn2 (h2.mp hh)).elim
      show (!t36StationaryExact I) = true
      rw [this]
      rfl

end Agafonov

#print axioms Agafonov.t36StationaryExactWith_correct
#print axioms Agafonov.t36StationaryExact_correct
#print axioms Agafonov.t36StationaryExact_iff_ETR
#print axioms Agafonov.t36ExactFlags_correct
