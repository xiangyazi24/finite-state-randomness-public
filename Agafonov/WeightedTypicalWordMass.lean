module
public import Agafonov.WeightedOccupationTypicality
@[expose] public section

/-! The high-mass typical-word assertion corresponding to Schnorr--Stimm (4.6). -/
namespace Agafonov
open scoped BigOperators
open Filter Topology
namespace Selector
variable {b : ℕ} {Q : Type*} [Fintype Q] [DecidableEq Q]

/-- Uniformly in the initial state, the mass of good words tends to one. -/
theorem eventually_typical_wordMass (M : Selector (Fin b) Q)
    (α : LetterDistribution b) (hα : α.FullSupport) (hM : ∀ q r, M.Reaches q r)
    {π : Q → ℝ} (hπ : FiniteMarkov.IsStationary (M.transitionMatrix α) π)
    (F : Q → Fin b → ℝ) (ε η : ℝ) (hε : 0 < ε) (hη : 0 < η) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      1 - η < ∑ w ∈ Finset.univ.filter (fun w : Fin n → Fin b =>
        ∀ q, |M.pathReward F q (List.ofFn w) / n - stationaryRewardMean α π F| < ε),
          α.wordMass (List.ofFn w) := by
  classical
  let m := stationaryRewardMean α π F
  have hlim := M.uniformPathDiscrepancy_mean_tendsto_zero α hα hM hπ F
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    (hlim.eventually (gt_mem_nhds (mul_pos hε hη)))
  refine ⟨max N 1, fun n hn => ?_⟩
  have hnR : (0 : ℝ) < n := by
    exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one (le_trans (le_max_right _ _) hn)
  let good : (Fin n → Fin b) → Prop := fun w =>
    ∀ q, |M.pathReward F q (List.ofFn w) / n - m| < ε
  let μ : (Fin n → Fin b) → ℝ := fun w => α.wordMass (List.ofFn w)
  have hb (w : Fin n → Fin b) (hw : ¬ good w) :
      ε ≤ M.uniformPathDiscrepancy F m (List.ofFn w) / n := by
    dsimp [good] at hw
    push Not at hw
    obtain ⟨q, hq⟩ := hw
    have heq : M.pathReward F q (List.ofFn w) / n - m =
        (M.pathReward F q (List.ofFn w) - (n : ℝ) * m) / n := by field_simp
    rw [heq, abs_div, abs_of_pos hnR] at hq
    apply hq.trans
    apply div_le_div_of_nonneg_right _ hnR.le
    simpa only [List.length_ofFn] using M.abs_pathReward_le_uniformPathDiscrepancy F m (List.ofFn w) q
  have hbound : ε * (∑ w ∈ Finset.univ.filter (fun w => ¬ good w), μ w) ≤
      (∑ w, μ w * M.uniformPathDiscrepancy F m (List.ofFn w)) / n := by
    rw [Finset.mul_sum, Finset.sum_filter, Finset.sum_div]
    apply Finset.sum_le_sum
    intro w _
    by_cases hw : good w
    · simp only [hw, not_true_eq_false, ite_false]
      exact div_nonneg (mul_nonneg (α.wordMass_nonneg _)
        (M.uniformPathDiscrepancy_nonneg F m _)) hnR.le
    · simp only [hw, not_false_eq_true, ite_true]
      have h := mul_le_mul_of_nonneg_left (hb w hw) (α.wordMass_nonneg (List.ofFn w))
      simpa only [μ, mul_div_assoc, mul_comm ε] using h
  have htotal : (∑ w ∈ Finset.univ.filter good, μ w) +
      (∑ w ∈ Finset.univ.filter (fun w => ¬ good w), μ w) = 1 := by
    rw [Finset.sum_filter_add_sum_filter_not]
    exact α.sum_wordMass n
  have hsmall := hN n (le_trans (le_max_left _ _) hn)
  change 1 - η < ∑ w ∈ Finset.univ.filter good, μ w
  have hbad : (∑ w ∈ Finset.univ.filter (fun w => ¬ good w), μ w) < η := by
    have hh := hbound.trans_lt hsmall
    nlinarith
  linarith

/-- A finite family of rewards admits one common typical-word length threshold. -/
theorem eventually_typical_wordMass_family (M : Selector (Fin b) Q)
    (α : LetterDistribution b) (hα : α.FullSupport) (hM : ∀ q r, M.Reaches q r)
    {π : Q → ℝ} (hπ : FiniteMarkov.IsStationary (M.transitionMatrix α) π)
    {ι : Type*} [Fintype ι] (F : ι → Q → Fin b → ℝ)
    (ε η : ℝ) (hε : 0 < ε) (hη : 0 < η) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ i,
      1 - η < ∑ w ∈ Finset.univ.filter (fun w : Fin n → Fin b =>
        ∀ q, |M.pathReward (F i) q (List.ofFn w) / n - stationaryRewardMean α π (F i)| < ε),
          α.wordMass (List.ofFn w) := by
  classical
  exact eventually_atTop.mp (eventually_all.mpr fun i =>
    eventually_atTop.mpr (M.eventually_typical_wordMass α hα hM hπ (F i) ε η hε hη))

end Selector
end Agafonov
