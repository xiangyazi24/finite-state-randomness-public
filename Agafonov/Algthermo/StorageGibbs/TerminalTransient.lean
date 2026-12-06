module
public import Agafonov.Algthermo.StorageGibbs.EntranceProjection
public import Agafonov.Algthermo.StorageGibbs.TransientSuppression
@[expose] public section

/-!
# The terminal transient contribution

For the finite hidden chain in *Gibbs-generic likelihood ratios*,
§3, a path ending outside the closed classes never entered them.
Its likelihood is bounded by the suppressed transient prefix mass.
-/

namespace Agafonov.Algthermo.StorageGibbs

open Algthermo Filter MeasureTheory Topology
open scoped BigOperators Matrix

noncomputable section

private theorem mul_outsideProjection_apply {d : ℕ} (S : Finset (Fin d))
    (A : Matrix (Fin d) (Fin d) ℝ) (i j : Fin d) :
    (A * (1-stateProjection S)) i j = if j ∈ S then 0 else A i j := by
  rw [mul_sub,mul_one,Matrix.sub_apply,mul_stateProjection_apply]
  split <;> simp

private theorem wordClosed_to_outside_zero {b d : ℕ} (M : Fin b → Matrix (Fin d) (Fin d) ℝ)
    (hM : ∀ a i j, 0 ≤ M a i j) (w : List (Fin b)) :
    let S := (closedClasses (fun i j => 0 < hiddenTransition M i j)).biUnion id
    stateProjection S * emissionProduct M w * (1-stateProjection S) = 0 := by
  classical
  let S := (closedClasses (fun i j => 0 < hiddenTransition M i j)).biUnion id
  ext i j
  simp only [mul_outsideProjection_apply,stateProjection_mul_apply,Matrix.zero_apply]
  by_cases hj : j ∈ S
  · rw [ite_eq_left hj]
  · rw [ite_eq_right hj]
    by_cases hi : i ∈ S
    · obtain ⟨J,hJ,hiJ⟩ := Finset.mem_biUnion.mp hi
      have hjJ : j ∉ J := fun h => hj (Finset.mem_biUnion.mpr ⟨J,hJ,h⟩)
      rw [ite_eq_left hi,classEmissionProduct_zero M J hM ((mem_closedClasses _).mp hJ) w i j hiJ hjJ]
    · rw [ite_eq_right hi]

/-- A word ending outside all classes is evaluated by retaining
only transient pretransition states, including when the word is empty. -/
theorem terminalTransient_product {b d : ℕ} (M : Fin b → Matrix (Fin d) (Fin d) ℝ)
    (hM : ∀ a i j, 0 ≤ M a i j) (w : List (Fin b)) :
    let S := (closedClasses (fun i j => 0 < hiddenTransition M i j)).biUnion id
    emissionProduct M w * (1-stateProjection S) =
      emissionProduct (fun a => outsideRows S (M a)) w * (1-stateProjection S) := by
  let S := (closedClasses (fun i j => 0 < hiddenTransition M i j)).biUnion id
  let T := fun a => outsideRows S (M a)
  change emissionProduct M w * (1-stateProjection S) = emissionProduct T w * (1-stateProjection S)
  rw [emissionProduct_firstEntrance M (stateProjection S) w,add_mul,Finset.sum_mul]
  have he (t : ℕ) : firstEntranceProduct M (stateProjection S) w t * (1-stateProjection S) = 0 := by
    unfold firstEntranceProduct
    rw [mul_assoc _ (emissionProduct M (w.drop t)), mul_assoc _ (stateProjection S),
      ← mul_assoc (stateProjection S), wordClosed_to_outside_zero M hM, mul_zero]
  rw [Finset.sum_eq_zero (fun t _ => he t),add_zero,mul_assoc]
  have h : (1-stateProjection S : Matrix (Fin d) (Fin d) ℝ) * (1-stateProjection S) =
      1-stateProjection S := by
    rw [mul_sub,mul_one,outside_class_projection (S := S) (J := S) (fun _ h => h),sub_zero]
  rw [h]
  rfl

/-- The terminal transient likelihood ratio tends to zero. -/
theorem terminalTransientLikelihood_tendsto {b d : ℕ} (hb : 2 ≤ b)
    (μ : Measure (ℕ → Fin b)) (hG : HolderGibbsLaw μ)
    (M : Fin b → Matrix (Fin d) (Fin d) ℝ) (hM : ∀ a i j, 0 ≤ M a i j)
    (hS : ∀ i, (∑ a,∑ j, M a i j) = 1)
    (α : Fin d → ℝ) (hα : ∀ i, 0 ≤ α i) (hα₁ : ∀ i, α i ≤ 1)
    (x : ℕ → Fin b) (hx : CylinderGeneric μ x)
    (hP : ∀ w, 0 < cylinderProbability μ w) :
    let S := (closedClasses (fun i j => 0 < hiddenTransition M i j)).biUnion id
    Tendsto (fun n : ℕ =>
      matrixMass α (emissionProduct M (prefixList x n) * (1-stateProjection S)) /
        cylinderProbability μ (prefixList x n)) atTop (𝓝 0) := by
  let S := (closedClasses (fun i j => 0 < hiddenTransition M i j)).biUnion id
  let T := fun a => outsideRows S (M a)
  have hT (a : Fin b) (i j : Fin d) : 0 ≤ T a i j := by
    simp only [T, outsideRows_apply]
    split <;> simp [hM]
  have hBound (w : List (Fin b)) :
      0 ≤ matrixMass α (emissionProduct M w * (1-stateProjection S)) ∧
      matrixMass α (emissionProduct M w * (1-stateProjection S)) ≤ totalEmission T w := by
    rw [terminalTransient_product M hM]
    change 0 ≤ (∑ i,∑ j, α i*((emissionProduct T w*(1-stateProjection S)) i j)) ∧
      (∑ i,∑ j, α i*((emissionProduct T w*(1-stateProjection S)) i j)) ≤ ∑ i,∑ j, 1*emissionProduct T w i j
    simp only [mul_outsideProjection_apply,one_mul]
    refine ⟨Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_,
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_⟩
    · exact mul_nonneg (hα i) (by split <;> first | exact le_rfl | exact emissionProduct_nonnegative T hT _ _ _)
    · split
      · rw [mul_zero]
        exact emissionProduct_nonnegative T hT _ _ _
      · simpa only [one_mul] using
          mul_le_mul_of_nonneg_right (hα₁ i) (emissionProduct_nonnegative T hT _ _ _)
  obtain ⟨c,hc,hdecay⟩ := outside_totalEmission_genericDecay hb μ hG M hM hS x hx
  have ht : Tendsto (fun n : ℕ => Real.exp (-c*n)) atTop (𝓝 0) := by
    have hn : Tendsto (fun n : ℕ => c*(n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.const_mul_atTop hc
    simpa only [Function.comp_def,neg_mul] using Real.tendsto_exp_neg_atTop_nhds_zero.comp hn
  apply squeeze_zero' (Eventually.of_forall fun n => div_nonneg (hBound _).1 (hP _).le) _ ht
  filter_upwards [hdecay] with n hn
  exact (div_le_iff₀ (hP _)).mpr ((hBound _).2.trans hn)

end

end Agafonov.Algthermo.StorageGibbs
