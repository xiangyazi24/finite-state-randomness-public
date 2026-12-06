module
public import Agafonov.MatrixNormality.ClassifierQueries.InputEncoding
public import Agafonov.MatrixNormality.ClassifierQueries.SupportMasks
public import Agafonov.MatrixNormality.ClassifierQueries.EncodingSize
@[expose] public section

/-!
# Query bounds in the actual input bit length

For Bienvenu, Cifuentes and Gimbert, Theorem 36 (arXiv:2604.12457v1),
the canonical binary stationary query has polynomial length in the
certified input word. The two indexed support layers have exponential
total length in that word.
-/

namespace Agafonov.MatrixNormality.ClassifierQueries

/-- The two query payload bounds use the length of the serialized input. -/
theorem classifierQuerySize {q m : ℕ} (I : T36InputCode q m)
    (old : Vector Bool (2 ^ m)) :
    let n := (inputBits I).length + 16
    (stationaryQueryBits I).length ≤ 16 * Classifier.stationaryQueryBound n n n ^ 2 ∧
    (old.toList ++
      (maskLayerStep (t36PositiveTable I.entries.entries) old).toList).length ≤ 2 * 2 ^ n := by
  dsimp only
  have h := inputByteBudget_le_inputBits I
  have hm : m ≤ Classifier.inputByteBudget I := by unfold Classifier.inputByteBudget; omega
  have hbound := Classifier.stationaryQueryBound_mono h h
    (b := (inputBits I).length + 16)
  have hthird := stationaryQueryBound_mono_bytes
    (q := Classifier.inputByteBudget I) (m := Classifier.inputByteBudget I) h
  refine ⟨(stationaryQueryBits_length_le I).trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (hthird.trans hbound) 2)), ?_⟩
  rw [maskLayerStep_bits]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (hm.trans h))

end Agafonov.MatrixNormality.ClassifierQueries
