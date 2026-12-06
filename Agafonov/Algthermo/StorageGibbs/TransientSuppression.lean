module
public import Agafonov.Algthermo.StorageGibbs.TransientMass
public import Agafonov.Algthermo.StorageGibbs.SmallWordMass
@[expose] public section

/-!
# Suppression of paths before their first closed class

A strict hidden row bound at one power gives a sufficiently small
total word weight. The sliding suppression estimate then supplies
a summable entrance majorant for *Gibbs-generic likelihood ratios*, §3.
-/

namespace Agafonov.Algthermo.StorageGibbs

open Algthermo Filter MeasureTheory Topology
open scoped BigOperators Matrix

noncomputable section

/-- The total weight of all transient-row words of some positive length
is below any prescribed positive threshold. -/
theorem outside_totalEmission_exists_small {b d : ℕ}
    (M : Fin b → Matrix (Fin d) (Fin d) ℝ) (hm : ∀ a i j, 0 ≤ M a i j)
    (hs : ∀ i, (∑ a, ∑ j, M a i j) = 1) (ε : ℝ) (hε : 0 < ε) :
    let S := (closedClasses (fun i j => 0 < hiddenTransition M i j)).biUnion id
    ∃ k : ℕ, 0 < k ∧ (∑ w : Fin k → Fin b,
      totalEmission (fun a => outsideRows S (M a)) (List.ofFn w)) ≤ ε := by
  let P := hiddenTransition M
  let S := (closedClasses (fun i j => 0 < P i j)).biUnion id
  let T := fun a => outsideRows S (M a)
  have hp := hiddenTransition_rowStochastic M hm hs
  obtain ⟨L,r,hL,hr,hr₁,hRows⟩ := outsideRows_uniform_pow P hp
  let A := outsideRows S P
  have ha (i j : Fin d) : 0 ≤ A i j := by
    simp only [A, outsideRows_apply]
    split
    · exact le_rfl
    · exact Matrix.nonneg_of_mem_rowStochastic hp
  have hPow (n : ℕ) (i : Fin d) : (∑ j, ((A^L)^n) i j) ≤ r^n := by
    induction n generalizing i with
    | zero => simp [Matrix.one_apply]
    | succ n ih =>
        rw [pow_succ, pow_succ r]
        exact matrix_rowSum_mul_le
          (fun i j => Matrix.pow_apply_nonneg (fun q r => Matrix.pow_apply_nonneg ha L q r) n i j)
          ih hRows hr i
  have hlim : Tendsto (fun n : ℕ => (d:ℝ) * r^n) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one hr hr₁).const_mul (d:ℝ)
  obtain ⟨n,hn,hbound⟩ := ((eventually_ge_atTop (1:ℕ)).and (hlim.eventually (gt_mem_nhds hε))).exists
  refine ⟨L*n, Nat.mul_pos hL (Nat.succ_le_iff.mp hn), ?_⟩
  change (∑ w : Fin (L*n) → Fin b, totalEmission T (List.ofFn w)) ≤ ε
  calc
    _ = ∑ i, ∑ j, ((A^L)^n) i j := by
      simp only [totalEmission, emissionMass, one_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_comm]
      simp only [← Matrix.sum_apply, emissionProduct_sum_eq_pow, hiddenTransition_outsideRows, ← pow_mul, T, A, P]
    _ ≤ ∑ _ : Fin d, r^n := Finset.sum_le_sum fun i _ => hPow n i
    _ = (d:ℝ) * r^n := by simp [nsmul_eq_mul]
    _ ≤ ε := hbound.le

/-- On a Gibbs-generic tape the transient-only likelihood ratio
decays exponentially. The numerator also permits a final entrance. -/
theorem outside_totalEmission_genericDecay {b d : ℕ}
    (hb : 2 ≤ b) (μ : Measure (ℕ → Fin b)) (hμ : HolderGibbsLaw μ)
    (M : Fin b → Matrix (Fin d) (Fin d) ℝ)
    (hm : ∀ a i j, 0 ≤ M a i j)
    (hs : ∀ i, (∑ a, ∑ j, M a i j) = 1) (x : ℕ → Fin b) (hx : CylinderGeneric μ x) :
    let S := (closedClasses (fun i j => 0 < hiddenTransition M i j)).biUnion id
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
      totalEmission (fun a => outsideRows S (M a)) (prefixList x n) ≤
        Real.exp (-c*n) * cylinderProbability μ (prefixList x n) := by
  obtain ⟨hProb,_,φ,p,C,θ,K,_,_,_,hK,_,hG⟩ := hμ
  let : IsProbabilityMeasure μ := hProb
  let S := (closedClasses (fun i j => 0 < hiddenTransition M i j)).biUnion id
  let T := fun a => outsideRows S (M a)
  have hD : 1 ≤ K^3 := one_le_pow₀ hK
  obtain ⟨hPos,hQB⟩ := gibbsCylinderProduct b hb μ hProb φ p K hK hG
  have hP₁ (w : List (Fin b)) : cylinderProbability μ w ≤ 1 := by
    unfold cylinderProbability
    simpa only [ENNReal.toReal_one] using ENNReal.toReal_mono (by simp) (prob_le_one : μ _ ≤ 1)
  have hT (a : Fin b) (i j : Fin d) : 0 ≤ T a i j := by
    simp only [T, outsideRows_apply]
    split
    · exact le_rfl
    · exact hm _ _ _
  obtain ⟨k,hk,hsmall⟩ := outside_totalEmission_exists_small M hm hs (1/(4*K^3)) (by positivity)
  exact smallWordMass_genericDecay (by omega) hx (K^3) hD hPos hP₁ (fun u v => (hQB u v).1)
    (totalEmission T) (totalEmission_nonneg T hT) (totalEmission_append_le T hT) k hk hsmall

end

end Agafonov.Algthermo.StorageGibbs
