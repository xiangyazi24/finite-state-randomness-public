module
public import Agafonov.Algthermo.StorageGibbs.ClassStationary
public import Agafonov.Algthermo.StorageGibbs.StationaryDiscrimination
public import Agafonov.Algthermo.StorageGibbs.EntranceProjection
@[expose] public section

/-!
# Suppression of a nonmatching class

A cylinder distinguishing the stationary class law from the reference
gives a separating window average in *Gibbs-generic likelihood
ratios*, §3. The path restriction includes every first-entry time.
-/

namespace Agafonov.Algthermo.StorageGibbs

open Algthermo Filter MeasureTheory Topology
open scoped BigOperators Matrix

noncomputable section

private theorem sum_wordIndicator {b r : ℕ} (w : Fin r → Fin b) (p : (Fin r → Fin b) → ℝ) :
    (∑ v : Fin r → Fin b, p v * (if List.ofFn v = List.ofFn w then 1 else 0)) = p w := by
  classical
  rw [Finset.sum_eq_single w]
  · simp
  · intro v _ hv
    simp [show List.ofFn v ≠ List.ofFn w from fun he => hv (List.ofFn_injective he)]
  · simp

private theorem exists_separatingWordScore {b r : ℕ} (w : Fin r → Fin b)
    (p q : (Fin r → Fin b) → ℝ) (hp : ∑ v, p v = 1) (hq : ∑ v, q v = 1)
    (h : p w ≠ q w) :
    ∃ G : List (Fin b) → ℝ, (∀ w, G w ∈ Set.Icc (0:ℝ) 1) ∧
      (∑ v, q v * G (List.ofFn v)) < ∑ v, p v * G (List.ofFn v) := by
  classical
  by_cases hv : q w < p w
  · refine ⟨fun u => if u = List.ofFn w then 1 else 0, fun u => ?_, ?_⟩
    · change (if u = List.ofFn w then (1 : ℝ) else 0) ∈ Set.Icc 0 1
      split <;> norm_num
    · rw [sum_wordIndicator w q,sum_wordIndicator w p]
      exact hv
  · refine ⟨fun u => 1-(if u = List.ofFn w then 1 else 0),fun u => ?_,?_⟩
    · change (1-(if u = List.ofFn w then (1 : ℝ) else 0)) ∈ Set.Icc 0 1
      split <;> norm_num
    · simp only [mul_sub,Finset.sum_sub_distrib,mul_one,hp,hq,sum_wordIndicator w q,sum_wordIndicator w p]
      exact sub_lt_sub_left (lt_of_le_of_ne (le_of_not_gt hv) h) _

private theorem wordScore_stationary_eq {b d : ℕ} (M : Fin b → Matrix (Fin d) (Fin d) ℝ)
    (hM : ∀ a i j, 0 ≤ M a i j) (hS : ∀ i, (∑ a,∑ j,M a i j) = 1)
    (J : Finset (Fin d)) (hJ : IsClosedClass (fun i j => 0 < hiddenTransition M i j) J)
    (π : Fin (Fintype.card {i // i ∈ J}) → ℝ)
    (hπ : FiniteMarkov.IsStationary (hiddenTransition (classEmission M J)) π)
    (r : ℕ) (G : List (Fin b) → ℝ) (hG : ∀ w, 0 ≤ G w)
    (v : Fin d → ℝ) (hv : ∀ i, 0 ≤ v i) (hv₁ : ∑ i, v i ≤ 1) :
    let F := ((closedClasses (fun i j => 0 < hiddenTransition M i j)).erase J).biUnion id
    let N := restrictedEmission M F
    v ᵥ* hiddenTransition N = v →
    dotProduct v (windowScoreVector N G r) ≤
      ∑ w : Fin r → Fin b, emissionMass (classEmission M J) π (List.ofFn w) * G (List.ofFn w) := by
  let F := ((closedClasses (fun i j => 0 < hiddenTransition M i j)).erase J).biUnion id
  let N := restrictedEmission M F
  change v ᵥ* hiddenTransition N = v → dotProduct v (windowScoreVector N G r) ≤ _
  intro hstat
  obtain ⟨c,hc,hc₁,hscale⟩ := restrictedStationary_class_vector M hM hS J hJ π hπ v hv hv₁ hstat
  have hSup := otherClasses_stationary_support M hM hS J v hv hstat
  let E := ∑ w : Fin r → Fin b, emissionMass (classEmission M J) π (List.ofFn w) * G (List.ofFn w)
  have hE : 0 ≤ E := Finset.sum_nonneg fun w _ => mul_nonneg
    (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
      mul_nonneg (hπ.1.1 i) (emissionProduct_nonnegative _ (classEmission_nonneg M J hM) _ _ _)) (hG _)
  have hSub : dotProduct v (windowScoreVector N G r) =
      ∑ i, v (classOriginal J i) * windowScoreVector N G r (classOriginal J i) := by
    rw [classSum_eq J (fun j => v j * windowScoreVector N G r j), dotProduct]
    symm
    exact Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => by rw [hSup i hi,zero_mul])
  rw [hSub]
  have hMass (w : List (Fin b)) (i : Fin (Fintype.card {s // s ∈ J})) :
      stateEmissionMass N (classOriginal J i) w = stateEmissionMass (classEmission M J) i w :=
    restricted_classStateMass M hM J hJ w i
  simp only [hscale, windowScoreVector, hMass]
  calc
    _ = c*E := by
      unfold E
      simp only [emissionMass,stateEmissionMass,Finset.mul_sum,Finset.sum_mul,mul_assoc]
      exact Finset.sum_comm
    _ ≤ _ := mul_le_of_le_one_left hE hc₁

/-- Every nonmatching class has a vanishing likelihood ratio along
the specified Gibbs-generic tape. -/
theorem classEndLikelihood_tendsto_of_nonmatch {b d : ℕ}
    (hb : 2 ≤ b) (μ : Measure (ℕ → Fin b)) (hG : HolderGibbsLaw μ)
    (M : Fin b → Matrix (Fin d) (Fin d) ℝ) (hM : ∀ a i j, 0 ≤ M a i j)
    (hS : ∀ i, (∑ a, ∑ j, M a i j) = 1)
    (α : Fin d → ℝ) (hα : ∀ i, 0 ≤ α i) (hα₁ : ∀ i, α i ≤ 1)
    (J : Finset (Fin d)) (hJ : IsClosedClass (fun i j => 0 < hiddenTransition M i j) J)
    (π : Fin (Fintype.card {i // i∈J}) → ℝ)
    (hπ : FiniteMarkov.IsStationary (hiddenTransition (classEmission M J)) π)
    (hDiff : ∃ w, cylinderProbability μ w ≠ emissionMass (classEmission M J) π w)
    (x : ℕ → Fin b) (hx : CylinderGeneric μ x) :
    Tendsto (fun n : ℕ => classEndMass M α J (prefixList x n) /
      cylinderProbability μ (prefixList x n)) atTop (𝓝 0) := by
  let F := ((closedClasses (fun i j => 0 < hiddenTransition M i j)).erase J).biUnion id
  let N := restrictedEmission M F
  let P := cylinderProbability μ
  obtain ⟨hProb,hShift,φ,p,C,θ,K,_,_,_,hK,_,hBound⟩ := hG
  let : IsProbabilityMeasure μ := hProb
  obtain ⟨hP,hQB⟩ := gibbsCylinderProduct b hb μ hProb φ p K hK hBound
  have hD : 1 ≤ K^3 := one_le_pow₀ hK
  have hP₁ (w : List (Fin b)) : P w ≤ 1 := by
    simpa only [P,cylinderProbability,ENNReal.toReal_one] using
      ENNReal.toReal_mono (by simp) (prob_le_one : μ {z | prefixList z w.length = w} ≤ 1)
  have hN (a : Fin b) (i j : Fin d) : 0 ≤ N a i j := by
    simp only [N, restrictedEmission_apply]
    split <;> simp [hM]
  have hLe (a : Fin b) (i j : Fin d) : N a i j ≤ M a i j := by
    simp only [N, restrictedEmission_apply]
    split <;> simp [hM]
  have hRow (i : Fin d) : (∑ a, ∑ j, N a i j) ≤ 1 :=
    (Finset.sum_le_sum (fun a _ => Finset.sum_le_sum (fun j _ => hLe a i j))).trans (hS i).le
  obtain ⟨w,hw⟩ := hDiff
  let r := w.length
  let q := emissionMass (classEmission M J) π
  have hq₁ : (∑ v : Fin r → Fin b, q (List.ofFn v)) = 1 := by
    have hpS := hiddenTransition_rowStochastic (classEmission M J) (classEmission_nonneg M J hM)
      (classEmission_stochastic M J hM hS hJ)
    have he := emissionMass_sum_suffix (classEmission M J) hpS π [] r
    simpa only [List.nil_append, q] using he.trans (by simp [emissionMass,emissionProduct,Matrix.one_apply,hπ.1.2])
  obtain ⟨G,hG₁,hGap⟩ := exists_separatingWordScore w.get
    (fun v => P (List.ofFn v)) (fun v => q (List.ofFn v))
    (cylinderProbability_sum_of_generic hx r) hq₁ (by simpa only [List.ofFn_get] using hw)
  let c := ∑ v : Fin r → Fin b, q (List.ofFn v)*G (List.ofFn v)
  have hc : 0 ≤ c := Finset.sum_nonneg fun v _ => mul_nonneg
    (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
      mul_nonneg (hπ.1.1 i) (emissionProduct_nonnegative _ (classEmission_nonneg M J hM) _ _ _)) (hG₁ _).1
  obtain ⟨δ,hδ,hdecay⟩ := stationaryScore_genericDecay (by omega) μ hShift x hx (K^3) hD P rfl
    hP hP₁ (fun u v => (hQB u v).1) N hN hRow r G hG₁ c hc hGap
    (fun v hv hv₁ hstat => wordScore_stationary_eq M hM hS J hJ π hπ r G (fun w => (hG₁ w).1) v hv hv₁ hstat)
  have hUpper (w : List (Fin b)) : classEndMass M α J w ≤ totalEmission N w := by
    classical
    simp only [classEndMass,totalEmission,emissionMass,one_mul]
    change (∑ i,∑ j, α i * ((emissionProduct M w*stateProjection J) i j)) ≤ _
    simp only [mul_stateProjection_apply]
    apply Finset.sum_le_sum
    intro i _
    apply Finset.sum_le_sum
    intro j _
    by_cases hj : j∈J
    · rw [ite_eq_left hj, otherClasses_restriction_preserves M hM hJ w i j hj |>.symm]
      simpa only [one_mul] using mul_le_mul_of_nonneg_right (hα₁ i)
        (emissionProduct_nonnegative N hN _ _ _)
    · rw [ite_eq_right hj,mul_zero]
      exact emissionProduct_nonnegative N hN _ _ _
  have hZero : Tendsto (fun n : ℕ => Real.exp (-δ*n)) atTop (𝓝 0) := by
    have hn : Tendsto (fun n : ℕ => δ*(n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.const_mul_atTop hδ
    simpa only [Function.comp_def,neg_mul] using Real.tendsto_exp_neg_atTop_nhds_zero.comp hn
  apply squeeze_zero' (Eventually.of_forall fun n =>
    div_nonneg (classEndMass_nonneg M α hα hM J _) (hP _).le) _ hZero
  filter_upwards [hdecay] with n hn
  apply (div_le_iff₀ (hP _)).mpr
  exact (hUpper _).trans hn

end

end Agafonov.Algthermo.StorageGibbs
