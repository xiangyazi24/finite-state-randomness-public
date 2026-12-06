module
public import Agafonov.Algthermo.StorageGibbs.GibbsSuppression
@[expose] public section

/-!
# Likelihood convergence for suppressed parts of a presentation

A transient or nonmatching part with an exponentially small typical
set contributes zero to the limiting likelihood in Theorem A of
*Gibbs-generic likelihood ratios*, §2.
-/

namespace Agafonov.Algthermo.StorageGibbs

open Algthermo Filter MeasureTheory Topology
open scoped BigOperators

noncomputable section

/-- A convergent real likelihood sequence is bounded above including its finite initial segment. -/
theorem bounded_ratio_of_tendsto {f : ℕ → ℝ} {l : ℝ}
    (h : Tendsto f atTop (𝓝 l)) : BddAbove (Set.range f) := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp
    (h.eventually (gt_mem_nhds (lt_add_of_pos_right l zero_lt_one)))
  refine ⟨max (l+1) (∑ n ∈ Finset.range N, |f n|), ?_⟩
  rintro _ ⟨n,rfl⟩
  by_cases hn : n < N
  · exact (le_abs_self _).trans ((Finset.single_le_sum (fun j _ => abs_nonneg (f j))
      (Finset.mem_range.mpr hn)).trans (le_max_right _ _))
  · exact (hN n (le_of_not_gt hn)).le.trans (le_max_left _ _)

/-- A probability-weighted initial row is bounded by the total
emission mass used in the suppression theorem. -/
theorem emissionMass_le_totalEmission {b d : ℕ} (M : Fin b → Matrix (Fin d) (Fin d) ℝ)
    (hM : ∀ a i j, 0 ≤ M a i j) (α : Fin d → ℝ) (hα : ∀ i, α i ≤ 1) (w : List (Fin b)) :
    emissionMass M α w ≤ totalEmission M w := by
  simp only [emissionMass, totalEmission, one_mul]
  apply Finset.sum_le_sum
  intro i _
  apply Finset.sum_le_sum
  intro j _
  simpa only [one_mul] using
    mul_le_mul_of_nonneg_right (hα i) (emissionProduct_nonnegative M hM w i j)

/-- The suppressed part of a presentation tends to zero in likelihood
ratio and its full sequence of ratios is bounded. -/
theorem rareLikelihood_tendsto_zero {b d : ℕ} (hb : 2 ≤ b) (hd : 0 < d)
    (μ : Measure (ℕ → Fin b)) (hG : HolderGibbsLaw μ)
    (M : Fin b → Matrix (Fin d) (Fin d) ℝ) (hM : ∀ a i j, 0 ≤ M a i j)
    (hrow : ∀ i, (∑ a, ∑ j, M a i j) ≤ 1)
    (α : Fin d → ℝ) (hα : ∀ i, 0 ≤ α i) (hα₁ : ∀ i, α i ≤ 1)
    (E : (n : ℕ) → Finset (Fin n → Fin b)) {A c : ℝ} (hA : 0 < A) (hc : 0 < c)
    (htyp : Tendsto (fun n => ∑ w ∈ E n, cylinderProbability μ (List.ofFn w)) atTop (𝓝 1))
    (hsmall : ∀ n : ℕ, 0 < n → (∑ w ∈ E n, totalEmission M (List.ofFn w)) ≤
      A * Real.exp (-c*n))
    (x : ℕ → Fin b) (hx : CylinderGeneric μ x) :
    let R := fun n : ℕ => emissionMass M α (prefixList x n) / cylinderProbability μ (prefixList x n)
    Tendsto R atTop (𝓝 0) ∧ BddAbove (Set.range R) := by
  let R := fun n : ℕ => emissionMass M α (prefixList x n) / cylinderProbability μ (prefixList x n)
  have h := genericSuppression_holds b d hb hd μ hG M hM hrow E A c hA hc htyp hsmall x hx
  obtain ⟨hμ, _, φ, p, _, _, K, _, _, _, hK, _, hGibbs⟩ := hG
  have hP := (gibbsCylinderProduct b hb μ hμ φ p K hK hGibbs).1
  have hLo : ∀ n, 0 ≤ R n := by
    intro n
    apply div_nonneg _ (hP _).le
    exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
      mul_nonneg (hα i) (emissionProduct_nonnegative M hM (prefixList x n) i j)
  have hHi : ∀ᶠ n : ℕ in atTop, R n ≤ Real.exp (-c*n/8) := h.mono fun n hn =>
    (div_le_iff₀ (hP _)).mpr ((emissionMass_le_totalEmission M hM α hα₁ _).trans hn)
  have hdecay : Tendsto (fun n : ℕ => Real.exp (-c*n/8)) atTop (𝓝 0) := by
    have harg : Tendsto (fun n : ℕ => -c * n / 8) atTop atBot := by
      apply tendsto_atTop_atBot.2
      intro y
      obtain ⟨N, hN⟩ := exists_nat_ge (-y / (c / 8))
      refine ⟨N, fun n hn => ?_⟩
      have hnR : (N : ℝ) ≤ n := by exact_mod_cast hn
      have h := (div_le_iff₀ (show 0 < c / 8 by positivity)).mp (hN.trans hnR)
      linarith only [h]
    exact Real.tendsto_exp_atBot.comp harg
  have hr : Tendsto R atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hdecay
      (Eventually.of_forall hLo) hHi
  exact ⟨hr, bounded_ratio_of_tendsto hr⟩

end

end Agafonov.Algthermo.StorageGibbs
