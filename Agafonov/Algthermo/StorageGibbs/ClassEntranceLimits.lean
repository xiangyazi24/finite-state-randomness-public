module
public import Agafonov.Algthermo.StorageGibbs.EntranceProjection
public import Agafonov.Algthermo.StorageGibbs.MatchingEntrance
public import Agafonov.Algthermo.StorageGibbs.CutConvergence
public import Agafonov.Algthermo.StorageGibbs.TransientSuppression
@[expose] public section

/-!
# Likelihood convergence for a matching class contribution

The matching first-entrance series in *Gibbs-generic likelihood
ratios*, §3, is dominated by the suppressed mass of paths whose
pretransition states are all transient.
-/

namespace Agafonov.Algthermo.StorageGibbs

open Algthermo Filter MeasureTheory Topology
open scoped BigOperators Matrix

noncomputable section

/-- The row produced after the transient prefix gives the coefficients
of the state likelihoods after the first class entrance. -/
theorem matrixMass_class_middle {b d : ℕ}
    (M : Fin b → Matrix (Fin d) (Fin d) ℝ) (hM : ∀ a i j, 0 ≤ M a i j)
    (J : Finset (Fin d)) (hJ : IsClosedClass (fun i j => 0 < hiddenTransition M i j) J)
    (A : Matrix (Fin d) (Fin d) ℝ) (α : Fin d → ℝ) (v : List (Fin b)) :
    matrixMass α (A * (stateProjection J * emissionProduct M v)) =
      ∑ i, (α ᵥ* A) (classOriginal J i) * stateEmissionMass (classEmission M J) i v := by
  classical
  have hα : matrixMass α (A * (stateProjection J * emissionProduct M v)) =
      ∑ i, (α ᵥ* (A * (stateProjection J * emissionProduct M v))) i := by
    change (∑ i, ∑ j, α i * (A * (stateProjection J * emissionProduct M v)) i j) = _
    exact Finset.sum_comm
  rw [hα, ← Matrix.vecMul_vecMul]
  let β := α ᵥ* A
  change (∑ j, (β ᵥ* (stateProjection J * emissionProduct M v)) j) =
    ∑ i, β (classOriginal J i) * stateEmissionMass (classEmission M J) i v
  simp only [classStateEmissionMass M J hM hJ]
  rw [classSum_eq J (fun i => β i * stateEmissionMass M i v)]
  have hfilter : Finset.univ.filter (fun i : Fin d => i ∈ J) = J := by
    ext i
    simp
  calc
    _ = ∑ i, if i ∈ J then β i * stateEmissionMass M i v else 0 := by
      simp only [Matrix.vecMul, dotProduct, stateProjection_mul_apply]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      by_cases hi : i ∈ J <;> simp [hi, stateEmissionMass, Finset.mul_sum]
    _ = _ := by rw [← Finset.sum_filter, hfilter]

/-- The transient prefix ratios are summable by the eventual exponential bound. -/
theorem summable_outsideRatio {b d : ℕ}
    (M : Fin b → Matrix (Fin d) (Fin d) ℝ)
    (hM : ∀ a i j, 0 ≤ M a i j) (hS : ∀ i, (∑ a,∑ j, M a i j) = 1)
    (μ : Measure (ℕ → Fin b)) (hμ : HolderGibbsLaw μ) (hb : 2 ≤ b)
    (x : ℕ → Fin b) (hx : CylinderGeneric μ x)
    (hp : ∀ w, 0 < cylinderProbability μ w) :
    let S := (closedClasses (fun i j => 0 < hiddenTransition M i j)).biUnion id
    Summable (fun t : ℕ => totalEmission (fun a => outsideRows S (M a)) (prefixList x t) /
      cylinderProbability μ (prefixList x t)) := by
  let S := (closedClasses (fun i j => 0 < hiddenTransition M i j)).biUnion id
  let T := fun a => outsideRows S (M a)
  have ht (a : Fin b) (i j : Fin d) : 0 ≤ T a i j := by
    simp only [T, outsideRows_apply]
    split
    · exact le_rfl
    · exact hM _ _ _
  obtain ⟨c,hc,hExp⟩ := outside_totalEmission_genericDecay hb μ hμ M hM hS x hx
  obtain ⟨N,hN⟩ := eventually_atTop.mp hExp
  have hsum : Summable (fun n : ℕ => Real.exp (-c*((n+N : ℕ) : ℝ))) :=
    Real.summable_exp_nat_mul_of_ge (neg_lt_zero.mpr hc)
      (fun n => by exact_mod_cast Nat.le_add_right n N)
  apply (summable_nat_add_iff N).mp
  refine Summable.of_nonneg_of_le (fun n => ?_) (fun n => ?_) hsum
  · exact div_nonneg (totalEmission_nonneg T ht _) (hp _).le
  · exact (div_le_iff₀ (hp _)).mpr (hN _ (by omega))

/-- The total likelihood of paths ending in a matching class converges
after division by the reference cylinder probability. -/
theorem classEndLikelihood_tendsto_of_match {b d : ℕ} {μ : Measure (ℕ → Fin b)}
    (hb : 2 ≤ b) (hμ : HolderGibbsLaw μ)
    (M : Fin b → Matrix (Fin d) (Fin d) ℝ) (hM : ∀ a i j, 0 ≤ M a i j)
    (hS : ∀ i, (∑ a, ∑ j, M a i j) = 1)
    (α : Fin d → ℝ) (hα : ∀ i, 0 ≤ α i) (hα₁ : ∀ i, α i ≤ 1)
    (J : Finset (Fin d)) (hJ : IsClosedClass (fun i j => 0 < hiddenTransition M i j) J)
    (π : Fin (Fintype.card {i // i ∈ J}) → ℝ)
    (hπ : ∀ i, 0 < π i) (hπ₁ : ∑ i, π i = 1)
    (hMatch : ∀ w, emissionMass (classEmission M J) π w = cylinderProbability μ w)
    (hRev : ∀ u (z : ℕ → Fin b), ∃ l : ℝ, 0 < l ∧ Tendsto (fun n : ℕ =>
      cylinderProbability μ (u++prefixList z n) / cylinderProbability μ (prefixList z n)) atTop (𝓝 l))
    (x : ℕ → Fin b) (hx : CylinderGeneric μ x) :
    ∃ l, Tendsto (fun n : ℕ => classEndMass M α J (prefixList x n) /
      cylinderProbability μ (prefixList x n)) atTop (𝓝 l) := by
  let S := (closedClasses (fun i j => 0 < hiddenTransition M i j)).biUnion id
  let T := fun a => outsideRows S (M a)
  let P := cylinderProbability μ
  let N := stateEmissionMass (classEmission M J)
  let κ (t : ℕ) i := (α ᵥ* emissionProduct T (prefixList x t)) (classOriginal J i)
  have hμ' := hμ
  obtain ⟨hProb,_,φ,p,C,θ,K,_,_,_,hK,_,hG⟩ := hμ'
  let : IsProbabilityMeasure μ := hProb
  obtain ⟨hp,hQB⟩ := gibbsCylinderProduct b hb μ hProb φ p K hK hG
  have hp₁ (w : List (Fin b)) : P w ≤ 1 := by
    simpa only [P,cylinderProbability,ENNReal.toReal_one] using
      ENNReal.toReal_mono (by simp) (prob_le_one : μ {z | prefixList z w.length = w} ≤ 1)
  have hD : 1 ≤ K^3 := one_le_pow₀ hK
  have ht (a : Fin b) (i j : Fin d) : 0 ≤ T a i j := by
    simp only [T, outsideRows_apply]
    split
    · exact le_rfl
    · exact hM _ _ _
  have hκVec (t : ℕ) (i : Fin d) : 0 ≤ (α ᵥ* emissionProduct T (prefixList x t)) i := by
    change 0 ≤ ∑ j, α j * emissionProduct T (prefixList x t) j i
    exact Finset.sum_nonneg fun j _ => mul_nonneg (hα j) (emissionProduct_nonnegative T ht _ _ _)
  have hκ (t : ℕ) (i : Fin (Fintype.card {i // i ∈ J})) : 0 ≤ κ t i := hκVec _ _
  have hKsum (t : ℕ) : (∑ i, κ t i) ≤ totalEmission T (prefixList x t) := by
    unfold κ
    rw [classSum_eq J (fun j => (α ᵥ* emissionProduct T (prefixList x t)) j)]
    apply (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun j _ _ => hκVec t j)).trans
    simp only [Matrix.vecMul,dotProduct,totalEmission,emissionMass,one_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right (hα₁ i)
        (emissionProduct_nonnegative T ht _ _ _)
  have hMajor : Summable fun t => (∑ i, κ t i) / P (prefixList x t) :=
    Summable.of_nonneg_of_le (fun n => div_nonneg (Finset.sum_nonneg fun i _ => hκ n i) (hp _).le)
      (fun n => div_le_div_of_nonneg_right (hKsum n) (hp _).le)
      (summable_outsideRatio M hM hS μ hμ hb x hx hp)
  obtain ⟨B,hB,hColumn⟩ := futureColumn_norm_le (classEmission M J)
    (classEmission_nonneg M J hM) π hπ P hp hMatch
  have hN (i : Fin (Fintype.card {i // i ∈ J})) (w : List (Fin b)) :
      0 ≤ N i w ∧ N i w ≤ B * P w := by
    refine ⟨Finset.sum_nonneg (fun j _ =>
      emissionProduct_nonnegative _ (classEmission_nonneg M J hM) _ _ _),?_⟩
    rw [show N i w = futureColumn (classEmission M J) w i from stateEmissionMass_eq_coordinate _ _ _]
    exact (le_abs_self _).trans ((norm_le_pi_norm _ i).trans (hColumn w))
  have hShift (t : ℕ) (i : Fin (Fintype.card {i // i ∈ J})) :
      ∃ l, Tendsto (fun n : ℕ => N i (prefixList (tapeShift t x) n) /
        P (prefixList (tapeShift t x) n)) atTop (𝓝 l) :=
    matchingLikelihood_tendsto (by omega) (cylinderGeneric_shift hx t) (K^3) hD hp hp₁
      (fun u v => (hQB u v).1) hRev (classEmission M J) (classEmission_nonneg M J hM)
      (hiddenTransition_rowStochastic _ (classEmission_nonneg M J hM)
        (classEmission_stochastic M J hM hS hJ)) π hπ hπ₁ hMatch i
  obtain ⟨l,hl⟩ := matchingEntrance_tendsto P hp (K^3) (zero_lt_one.trans_le hD)
    (fun u v => (hQB u v).1) N B hB hN κ hκ x hMajor hShift
    (fun t => hRev (prefixList x t) (tapeShift t x))
  refine ⟨l,hl.congr (fun n => ?_)⟩
  rw [classEndMass, classEntrance_product M hM J hJ, map_sum, Finset.sum_div, prefix_length]
  apply Finset.sum_congr rfl
  intro t htN
  have htn : t ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp htN)
  have hsplit : prefixList x n = prefixList x t ++ prefixList (tapeShift t x) (n-t) := by
    have h : prefixList x (t+(n-t)) = prefixList x t ++ prefixList (tapeShift t x) (n-t) :=
      prefix_add x t (n-t)
    rwa [Nat.add_sub_of_le htn] at h
  have hTake : (prefixList x n).take t = prefixList x t := by
    rw [hsplit, List.take_left' (prefix_length _ _)]
  have hDrop : (prefixList x n).drop t = prefixList (tapeShift t x) (n-t) := by
    rw [hsplit, List.drop_left' (prefix_length _ _)]
  rw [hTake,hDrop,matrixMass_class_middle M hM J hJ]

end

end Agafonov.Algthermo.StorageGibbs
