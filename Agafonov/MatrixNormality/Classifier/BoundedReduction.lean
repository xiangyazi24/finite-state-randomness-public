module
public import Agafonov.MatrixNormality.Classifier.StationaryQuerySize
public import Agafonov.MatrixNormality.Classifier.SupportLayers
public import Agafonov.MatrixNormality.T36StationaryExact
@[expose] public section

/-!
# Bounded reduction for the exact case classifier

Theorem 36 of Bienvenu, Cifuentes, and Gimbert (arXiv:2604.12457v1).
The compiled flags agree with a finite support test and one existential
real query of bounded byte length. The support bound counts the two
membership tables. A machine-space theorem also needs a work-tape bound
for deciding the query.
-/

namespace Agafonov.MatrixNormality.Classifier

/-- The two encoded support layers and the stationary query recover all flags
of Theorem 36, with explicit size bounds in terms of the finite input budget. -/
theorem t36BoundedReduction {q m : ℕ} (I : T36InputCode q m) :
    let N := inputByteBudget I
    let P := t36PositiveTable I.entries.entries
    (∀ k, (packedSupportLayer P ∅ k ++ packedSupportLayer P ∅ (k + 1)).length ≤ 2 * 2 ^ N) ∧
    (stationaryQueryBytes I).length ≤ stationaryQueryBound N N N ∧
    T36ETRExistentialPositive (t36StationaryETR I) ∧
    caseZeroViaSupports I = (t36ExactFlags I).caseZero ∧
    ((t36ExactFlags I).caseOne = true ↔
      caseZeroViaSupports I = false ∧ ¬ T36ETRSatisfiable (t36StationaryETR I)) ∧
    ((t36ExactFlags I).caseTwo = true ↔ T36ETRSatisfiable (t36StationaryETR I)) := by
  dsimp only
  have hq : q ≤ inputByteBudget I := by unfold inputByteBudget; omega
  have hm : m ≤ inputByteBudget I := by unfold inputByteBudget; omega
  obtain ⟨hz, ho, ht⟩ := t36ExactFlags_correct I
  have hs := t36StationaryETR_iff_caseTwoSentence I
  have hz' := caseZeroViaSupports_correct I
  refine ⟨?_, (stationaryQueryBytes_length_le I).trans (stationaryQueryBound_mono hq hm),
    t36StationaryETR_existentialPositive I, ?_, ?_, ht.trans hs.symm⟩
  · intro k
    rw [supportLayerBuffers_length]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) hm)
  · exact Bool.eq_iff_iff.mpr (hz'.trans hz.symm)
  · rw [ho, hs]
    constructor
    · intro hOne
      have hnot : ¬ T36CaseZeroSentence I := fun h =>
        t36_caseZero_caseOne_disjoint I ⟨h, hOne⟩
      have hZ : caseZeroViaSupports I = false := by
        cases h : caseZeroViaSupports I with
        | false => rfl
        | true => exact (hnot (hz'.mp h)).elim
      exact ⟨hZ, fun h => t36_caseOne_caseTwo_disjoint I ⟨hOne, h⟩⟩
    · rintro ⟨hZ, hnotTwo⟩
      rcases t36_cases_exhaustive I with hZero | hOne | hTwo
      · have h := hz'.mpr hZero
        rw [hZ] at h
        contradiction
      · exact hOne
      · exact (hnotTwo hTwo).elim

end Agafonov.MatrixNormality.Classifier
