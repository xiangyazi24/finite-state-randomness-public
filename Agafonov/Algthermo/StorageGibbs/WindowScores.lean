module
public import Agafonov.Algthermo.StorageGibbs.CylinderMarginals
public import Agafonov.Algthermo.StorageGibbs.EmissionMarginals
public import Agafonov.Algthermo.StorageGibbs.PrefixObservation
public import Agafonov.Algthermo.StorageGibbs.SubstochasticCesaro
@[expose] public section

/-!
# Averaged contained-window scores

The score distinguishing a nonmatching class in *Gibbs-generic
likelihood ratios*, §3, is the average of a fixed finite observable
over all windows contained in a sufficiently long block.
-/

namespace Agafonov.Algthermo.StorageGibbs

open Algthermo Filter MeasureTheory Topology
open scoped BigOperators Matrix

noncomputable section

/-- Average of a local score over starts up to m in a word of length m+r. -/
def containedWindowScore {b : ℕ} (r m : ℕ) (G : List (Fin b) → ℝ) (w : List (Fin b)) : ℝ :=
  (∑ i ∈ Finset.range (m+1), G ((w.drop i).take r)) / ((m:ℝ)+1)

/-- Averaging preserves the unit interval. -/
theorem containedWindowScore_mem_Icc {b : ℕ} (r m : ℕ) (G : List (Fin b) → ℝ)
    (hG : ∀ w, G w ∈ Set.Icc (0:ℝ) 1) (w : List (Fin b)) :
    containedWindowScore r m G w ∈ Set.Icc (0:ℝ) 1 := by
  have hm : (0:ℝ) < (m:ℝ)+1 := by positivity
  refine ⟨div_nonneg (Finset.sum_nonneg fun i _ => (hG _).1) hm.le,
    (div_le_iff₀ hm).mpr ?_⟩
  simpa only [one_mul,Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one,mul_one] using
    Finset.sum_le_sum (s := Finset.range (m+1)) (fun i _ => (hG ((w.drop i).take r)).2)

private theorem cut_middle_word {b : ℕ} (u v w : List (Fin b)) :
    (((u++v)++w).drop u.length).take v.length = v := by
  rw [List.append_assoc]
  simp

private theorem cut_middle_ofFn {b i r j : ℕ}
    (u : Fin i → Fin b) (v : Fin r → Fin b) (w : Fin j → Fin b) :
    (((List.ofFn u ++ List.ofFn v) ++ List.ofFn w).drop i).take r = List.ofFn v := by
  simpa only [List.length_ofFn] using cut_middle_word (List.ofFn u) (List.ofFn v) (List.ofFn w)

private theorem cylinder_window_mean {b : ℕ} (μ : Measure (ℕ → Fin b)) [IsProbabilityMeasure μ]
    (hμ : MeasurePreserving (tapeShift 1) μ μ) (G : List (Fin b) → ℝ) (i r j : ℕ) :
    (∑ w : Fin ((i+r)+j) → Fin b,
      cylinderProbability μ (List.ofFn w) * G (((List.ofFn w).drop i).take r)) =
      ∑ v : Fin r → Fin b, cylinderProbability μ (List.ofFn v) * G (List.ofFn v) := by
  rw [wordSum_split (fun w => cylinderProbability μ w * G ((w.drop i).take r)) (i+r) j]
  let W (u : List (Fin b)) : ℝ := ∑ w : Fin j → Fin b,
    cylinderProbability μ (u++List.ofFn w) * G (((u++List.ofFn w).drop i).take r)
  change (∑ u : Fin (i+r) → Fin b, W (List.ofFn u)) = _
  rw [wordSum_split W i r]
  dsimp only [W]
  simp only [cut_middle_ofFn, ← Finset.sum_mul]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro v _
  apply congrArg (fun p : ℝ => p * G (List.ofFn v))
  calc
    _ = ∑ u : Fin i → Fin b, cylinderProbability μ (List.ofFn u ++ List.ofFn v) := by
      apply Finset.sum_congr rfl
      intro u _
      simpa only [List.ofFn_fin_append] using
        cylinderProbability_sum_suffix μ (m := j) (Fin.append u v)
    _ = _ := cylinderProbability_sum_prefix μ hμ v

/-- Every contained start has the same distribution under the stationary reference. -/
theorem containedWindowScore_reference_mean {b : ℕ} (μ : Measure (ℕ → Fin b)) [IsProbabilityMeasure μ]
    (hμ : MeasurePreserving (tapeShift 1) μ μ) (G : List (Fin b) → ℝ) (r m : ℕ) :
    (∑ w : Fin (m+r) → Fin b, cylinderProbability μ (List.ofFn w) *
      containedWindowScore r m G (List.ofFn w)) =
      ∑ w : Fin r → Fin b, cylinderProbability μ (List.ofFn w) * G (List.ofFn w) := by
  unfold containedWindowScore
  simp_rw [← mul_div_assoc, Finset.mul_sum]
  rw [← Finset.sum_div, Finset.sum_comm]
  have hMean (i : ℕ) (hi : i ∈ Finset.range (m+1)) :
      (∑ w : Fin (m+r) → Fin b, cylinderProbability μ (List.ofFn w) *
        G (((List.ofFn w).drop i).take r)) =
        ∑ v : Fin r → Fin b, cylinderProbability μ (List.ofFn v) * G (List.ofFn v) := by
    have him := Finset.mem_range.mp hi
    rw [show m+r = (i+r)+(m-i) by omega]
    exact cylinder_window_mean μ hμ G i r (m-i)
  rw [Finset.sum_congr rfl hMean]
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add,Nat.cast_one]
  rw [mul_comm, mul_div_cancel_right₀ _ (by positivity)]

/-- The matrix sum for a single finite local score. -/
def windowScoreMatrix {b d : ℕ} (M : Fin b → Matrix (Fin d) (Fin d) ℝ) (G : List (Fin b) → ℝ)
    (r : ℕ) : Matrix (Fin d) (Fin d) ℝ :=
  ∑ v : Fin r → Fin b, G (List.ofFn v) • emissionProduct M (List.ofFn v)

/-- Summing over the two sides of a specified window gives the two
unlabelled hidden powers on either side of the local score matrix. -/
theorem hidden_window_score_matrix {b d : ℕ} (M : Fin b → Matrix (Fin d) (Fin d) ℝ)
    (G : List (Fin b) → ℝ) (i r j : ℕ) :
    (∑ w : Fin ((i+r)+j) → Fin b,
      G (((List.ofFn w).drop i).take r) • emissionProduct M (List.ofFn w)) =
      (hiddenTransition M)^i * windowScoreMatrix M G r * (hiddenTransition M)^j := by
  rw [wordSum_split (fun w => G ((w.drop i).take r) • emissionProduct M w) (i+r) j]
  let W (u : List (Fin b)) : Matrix (Fin d) (Fin d) ℝ := ∑ w : Fin j → Fin b,
    G (((u++List.ofFn w).drop i).take r) • emissionProduct M (u++List.ofFn w)
  change (∑ u : Fin (i+r) → Fin b, W (List.ofFn u)) = _
  rw [wordSum_split W i r]
  dsimp only [W]
  have hWeight (u v w : List (Fin b)) :
      G v • emissionProduct M ((u++v)++w) =
        emissionProduct M u * (G v • emissionProduct M v) * emissionProduct M w := by
    rw [emissionProduct_append, emissionProduct_append, Matrix.mul_smul, Matrix.smul_mul]
  simp only [cut_middle_ofFn, hWeight, ← Finset.mul_sum, ← Finset.sum_mul,
    emissionProduct_sum_eq_pow, windowScoreMatrix]

/-- The vector of local score expectations at the individual hidden states. -/
def windowScoreVector {b d : ℕ} (M : Fin b → Matrix (Fin d) (Fin d) ℝ) (G : List (Fin b) → ℝ)
    (r : ℕ) : Fin d → ℝ :=
  fun i => ∑ v : Fin r → Fin b, stateEmissionMass M i (List.ofFn v) * G (List.ofFn v)

/-- Disregarding lost mass after an observed window bounds its
contribution by the score at its entrance state. -/
theorem hidden_window_score_upper {b d : ℕ} (M : Fin b → Matrix (Fin d) (Fin d) ℝ)
    (hM : ∀ a i j, 0 ≤ M a i j) (hRow : ∀ i, (∑ a,∑ j, M a i j) ≤ 1)
    (G : List (Fin b) → ℝ) (hG : ∀ w, 0 ≤ G w) (i r j : ℕ) (q : Fin d) :
    (∑ w : Fin ((i+r)+j) → Fin b, stateEmissionMass M q (List.ofFn w) *
      G (((List.ofFn w).drop i).take r)) ≤
      dotProduct (fun s => (hiddenTransition M ^ i) q s) (windowScoreVector M G r) := by
  let A := hiddenTransition M
  let B := windowScoreMatrix M G r
  have hA (i j : Fin d) : 0 ≤ A i j := by
    simp only [A,hiddenTransition,Matrix.sum_apply]
    exact Finset.sum_nonneg fun a _ => hM a _ _
  have hAS (i : Fin d) : (∑ j, A i j) ≤ 1 := by
    simp only [A,hiddenTransition,Matrix.sum_apply]
    rw [Finset.sum_comm]
    exact hRow _
  have hB (i j : Fin d) : 0 ≤ B i j := by
    simp only [B,windowScoreMatrix,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
    exact Finset.sum_nonneg fun _ _ => mul_nonneg (hG _) (emissionProduct_nonnegative M hM _ _ _)
  have hAB (s : Fin d) : 0 ≤ (A^i * B) q s := by
    rw [Matrix.mul_apply]
    exact Finset.sum_nonneg fun l _ => mul_nonneg (Matrix.pow_apply_nonneg hA i q l) (hB l s)
  have he : (fun i => ∑ j, B i j) = windowScoreVector M G r := by
    funext s
    simp only [B,windowScoreMatrix,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,windowScoreVector,
      stateEmissionMass,Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun w _ => Finset.sum_congr rfl fun j _ => mul_comm _ _)
  have hsum : (∑ w : Fin ((i+r)+j) → Fin b, stateEmissionMass M q (List.ofFn w) *
      G (((List.ofFn w).drop i).take r)) = ∑ s, (A^i * B * A^j) q s := by
    have hMatrix : A^i * B * A^j = ∑ w : Fin ((i+r)+j) → Fin b,
        G (((List.ofFn w).drop i).take r) • emissionProduct M (List.ofFn w) :=
      (hidden_window_score_matrix M G i r j).symm
    rw [hMatrix]
    simp only [stateEmissionMass, Finset.sum_mul, Matrix.sum_apply, Matrix.smul_apply,smul_eq_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun s _ => Finset.sum_congr rfl fun w _ => mul_comm _ _)
  rw [hsum,← he]
  simp only [Matrix.mul_apply,dotProduct]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum]
  calc
    _ ≤ ∑ s, (A^i * B) q s * 1 :=
      Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (substochastic_pow_rowSum A hA hAS j s)
        (hAB s)
    _ = _ := by
      simp only [mul_one,Matrix.mul_apply,Finset.mul_sum]
      exact Finset.sum_comm

end

end Agafonov.Algthermo.StorageGibbs
