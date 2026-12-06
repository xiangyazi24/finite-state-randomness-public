module
public import Agafonov.Algthermo.StorageGibbs.FutureColumns
public import Agafonov.Algthermo.StorageGibbs.PrefixObservation
@[expose] public section

/-!
# Word-summed stability on centered future observations

The finite squared-increment argument for the matching presentation
in *Gibbs-generic likelihood ratios*, §4, implies that the total of
the centered column operator norms over all words tends to zero.
-/

namespace Agafonov.Algthermo.StorageGibbs

open Algthermo Filter Topology
open scoped BigOperators Matrix

noncomputable section

variable {b d : ℕ} (M : Fin b → Matrix (Fin d) (Fin d) ℝ)

/-- A mixture word mass is the dot product of its initial row and observation column. -/
theorem emissionMass_dot (π : Fin d → ℝ) (w : List (Fin b)) :
    emissionMass M π w = dotProduct π (futureColumn M w) := by
  simp only [emissionMass, dotProduct, futureColumn, Matrix.mulVec, Pi.one_apply, mul_one,
    Finset.mul_sum]

/-- Observing a future column after a prefix reads the likelihood of the combined word. -/
theorem emissionRow_mul_future (π : Fin d → ℝ) (u v : List (Fin b)) :
    rowObservation (π ᵥ* emissionProduct M u) (futureColumn M v) =
      emissionMass M π (u++v) := by
  change dotProduct (π ᵥ* emissionProduct M u) (futureColumn M v) = _
  rw [← Matrix.dotProduct_mulVec, futureColumn_mulVec, emissionMass_dot]

/-- A single-state mass is the corresponding coordinate of the observation column. -/
theorem stateEmissionMass_eq_coordinate (i : Fin d) (u : List (Fin b)) :
    stateEmissionMass M i u = futureColumn M u i := by
  simp only [stateEmissionMass, futureColumn, Matrix.mulVec, dotProduct, Pi.one_apply, mul_one]

/-- Every fixed centered future observable has vanishing total
absolute word weight after taking the image of each prefix product. -/
theorem centeredColumn_tendsto_zero
    (hM : ∀ a i j, 0 ≤ M a i j) (hP : hiddenTransition M ∈ Matrix.rowStochastic ℝ (Fin d))
    (π : Fin d → ℝ) (hπ : ∀ i, 0 < π i) (hπ₁ : ∑ i, π i = 1)
    (hfull : ∀ u, 0 < emissionMass M π u) (f : futureCentered M π) (i : Fin d) :
    Tendsto (fun n : ℕ => ∑ w : Fin n → Fin b,
      |((centeredWordOperator M π (List.ofFn w)) f).val i|) atTop (𝓝 0) := by
  let P := emissionMass M π
  let N := stateEmissionMass M i
  have hp₁ (n : ℕ) : (∑ w : Fin n → Fin b, P (List.ofFn w)) = 1 := by
    have he := emissionMass_sum_suffix M hP π [] n
    simp only [List.nil_append] at he
    exact he.trans (by simp [emissionMass, emissionProduct, Matrix.one_apply, hπ₁])
  have hn (u : List (Fin b)) : 0 ≤ N u := Finset.sum_nonneg fun j _ =>
    emissionProduct_nonnegative M hM u i j
  have hdom (u : List (Fin b)) : N u ≤ (1/π i) * P u := by
    rw [one_div, ← div_eq_inv_mul, le_div_iff₀ (hπ i)]
    change stateEmissionMass M i u * π i ≤ emissionMass M π u
    rw [mul_comm, emissionMass_dot, stateEmissionMass_eq_coordinate]
    exact Finset.single_le_sum
      (fun j _ => mul_nonneg (hπ j).le (by
        rw [← stateEmissionMass_eq_coordinate]
        exact Finset.sum_nonneg fun q _ => emissionProduct_nonnegative M hM u j q)) (Finset.mem_univ i)
  obtain ⟨k,hk⟩ := futureSpace_eq_level M hP
  obtain ⟨hf,hcent⟩ := (mem_futureCentered M).mp f.property
  rw [hk] at hf
  obtain ⟨g,hg⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hf
  have hcenter (u : List (Fin b)) : (∑ v, P (u ++ List.ofFn v) * g v) = 0 := by
    calc
      _ = rowObservation (π ᵥ* emissionProduct M u)
          (∑ v, g v • futureColumn M (List.ofFn v)) := by
        simp only [map_sum, map_smul, emissionRow_mul_future, smul_eq_mul]
        exact Finset.sum_congr rfl fun v _ => mul_comm _ _
      _ = _ := by
        rw [hg]
        exact hcent u
  let C := ∑ v, |g v|
  have hC : 0 ≤ C := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hgC (v : Fin k → Fin b) : |g v| ≤ C :=
    Finset.single_le_sum (fun j _ => abs_nonneg (g j)) (Finset.mem_univ v)
  have h := prefixObservation_tendsto_zero P N (1/π i) hfull hp₁ hn hdom
    (fun k u => emissionMass_sum_suffix M hP π u k) (fun k u => stateEmissionMass_sum_suffix M hP i u k)
    k g C hC hgC hcenter
  refine h.congr fun n => ?_
  apply Finset.sum_congr rfl
  intro w _
  change |∑ v, N (List.ofFn w ++ List.ofFn v) * g v| =
    |(emissionProduct M (List.ofFn w) *ᵥ f.val) i|
  congr 1
  rw [← hg, ← Matrix.mulVecLin_apply, map_sum, Finset.sum_apply]
  simp only [map_smul, Matrix.mulVecLin_apply, futureColumn_mulVec, Pi.smul_apply,
    smul_eq_mul, stateEmissionMass_eq_coordinate, N]
  exact Finset.sum_congr rfl fun v _ => mul_comm _ _

/-- The total of the word norms on centered observables tends to zero. -/
theorem centeredWordNorm_sum_tendsto_zero
    (hM : ∀ a i j, 0 ≤ M a i j) (hP : hiddenTransition M ∈ Matrix.rowStochastic ℝ (Fin d))
    (π : Fin d → ℝ) (hπ : ∀ i, 0 < π i) (hπ₁ : ∑ i, π i = 1)
    (hfull : ∀ u, 0 < emissionMass M π u) :
    Tendsto (fun n : ℕ => ∑ w : Fin n → Fin b, ‖centeredWordOperator M π (List.ofFn w)‖)
      atTop (𝓝 0) := by
  let F := futureCentered M π
  let B := Module.finBasis ℝ F
  let c j := ‖(B.coord j).toContinuousLinearMap‖
  have hlim (j : Fin (Module.finrank ℝ F)) (i : Fin d) :=
    centeredColumn_tendsto_zero M hM hP π hπ hπ₁ hfull (B j) i
  have hsum : Tendsto (fun n : ℕ => ∑ j, c j * ∑ i : Fin d, ∑ w : Fin n → Fin b,
      |((centeredWordOperator M π (List.ofFn w)) (B j)).val i|) atTop (𝓝 0) := by
    have hf j := tendsto_finsetSum Finset.univ (fun i _ => hlim j i)
    simpa only [Finset.sum_const_zero, mul_zero] using
      tendsto_finsetSum Finset.univ (fun j _ => (hf j).const_mul (c j))
  refine squeeze_zero (fun _ => Finset.sum_nonneg fun w _ =>
    ContinuousLinearMap.opNorm_nonneg (centeredWordOperator M π (List.ofFn w))) (fun n => ?_) hsum
  calc
    _ ≤ ∑ w : Fin n → Fin b, ∑ j, c j * ∑ i : Fin d,
        |((centeredWordOperator M π (List.ofFn w)) (B j)).val i| :=
      Finset.sum_le_sum fun w _ => submodule_operator_norm_le_entries F B _
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      rw [← Finset.mul_sum, Finset.sum_comm]

end

end Agafonov.Algthermo.StorageGibbs
