module
public import Agafonov.PositiveGamblerRisk
@[expose] public section

/-! Joint capital/risk rates from the existing bottom-component and occupation proofs. -/
namespace Agafonov
open Filter Topology
open scoped BigOperators Classical
noncomputable section

namespace Selector
variable {b : ℕ} {Q : Type*}

/-- Additive reward rates are unchanged by a finite initial prefix, retaining the
exact prefix reward before taking the limit. -/
theorem pathReward_rate_of_tail (M : Selector (Fin b) Q) (F : Q → Fin b → ℝ)
    (x : ℕ → Fin b) (s : ℕ) {L : ℝ}
    (ht : Tendsto (fun n : ℕ => M.pathReward F (M.run M.start (prefixList x s))
      (prefixList (fun i => x (s + i)) n) / n) atTop (𝓝 L)) :
    Tendsto (fun n : ℕ => M.pathReward F M.start (prefixList x n) / n) atTop (𝓝 L) := by
  let C := M.pathReward F M.start (prefixList x s)
  have hC : Tendsto (fun n : ℕ => C / (n + s : ℕ)) atTop (𝓝 0) :=
    (tendsto_const_div_atTop_nhds_zero_nat C).comp (tendsto_add_atTop_nat s)
  have hratio : Tendsto (fun n : ℕ => (n : ℝ) / (n + s : ℕ)) atTop (𝓝 1) := by
    simpa only [Nat.cast_add] using tendsto_natCast_div_add_atTop (s : ℝ)
  have hlim := hC.add (ht.mul hratio)
  simp only [mul_one, zero_add] at hlim
  apply (tendsto_add_atTop_iff_nat s).mp
  apply hlim.congr'
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  rw [Nat.add_comm n s, prefix_add, M.pathReward_append]
  dsimp [C]
  rw [add_div]
  congr 1
  field_simp

end Selector

namespace WeightedGambler
variable {b : ℕ} {α : LetterDistribution b} {Q : Type*}

/-- The stationary mean of state risk is the negative log-factor mean in bits. -/
theorem stationary_mean_stateRisk [Fintype Q] (G : WeightedGambler α Q)
    (hG : G.Positive) (π : Q → ℝ) :
    (∑ q, π q * G.stateRisk hG q) =
      -(Selector.stationaryRewardMean α π (fun q a => Real.log (G.factor q a))) / Real.log 2 := by
  simp only [stateRisk, Selector.stationaryRewardMean, ← mul_div_assoc,
    mul_neg, ← Finset.sum_div, Finset.sum_neg_distrib]

/-- In a strongly connected machine the paired limits use the same produced
stationary law, with exact natural-log/base-two conversion. -/
theorem joint_risk_log_rates [Fintype Q] (G : WeightedGambler α Q)
    (hG : G.Positive) (hα : α.FullSupport) (hM : ∀ q r, G.machine.Reaches q r)
    {x : ℕ → Fin b} (hx : IsWeightedNormal α x) :
    ∃ π : Q → ℝ,
      FiniteMarkov.IsStationary (G.machine.transitionMatrix α) π ∧ (∀ q, 0 < π q) ∧
      Tendsto (fun n : ℕ => G.logCapitalBits hG G.start (prefixList x n) / n)
        atTop (𝓝 (-(∑ q, π q * G.stateRisk hG q))) ∧
      Tendsto (fun n : ℕ => G.risk hG G.start (prefixList x n) / n)
        atTop (𝓝 (∑ q, π q * G.stateRisk hG q)) := by
  obtain ⟨π, hπ, hp, _, _, _⟩ := G.machine.exists_stationary_cesaro α hα hM
  refine ⟨π, hπ, hp, ?_, ?_⟩
  · have ht := G.machine.normal_pathReward_tendsto α hα hM hπ hx
      (fun q a => Real.log (G.factor q a)) G.start
    simp only [← G.log_capital_eq_pathReward hG] at ht
    have h := ht.div_const (Real.log 2)
    rw [G.stationary_mean_stateRisk hG, neg_div, neg_neg]
    convert h using 1
    funext n
    simp only [logCapitalBits]
    ring
  · have ht := G.machine.normal_pathReward_tendsto α hα hM hπ hx
      (fun q _ => G.stateRisk hG q) G.start
    simpa only [risk, Selector.stationaryRewardMean, ← Finset.sum_mul, α.sum_eq_one, one_mul] using ht

/-- Positive stationary weights make zero risk rate equivalent to exact neutrality. -/
theorem stationary_risk_eq_zero_iff [Fintype Q] (G : WeightedGambler α Q)
    (hG : G.Positive) (hα : α.FullSupport) (π : Q → ℝ) (hp : ∀ q, 0 < π q) :
    (∑ q, π q * G.stateRisk hG q) = 0 ↔ ∀ q a, G.factor q a = 1 := by
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun q _ => mul_nonneg (hp q).le (G.stateRisk_nonneg hG q))]
  simp only [Finset.mem_univ, true_implies]
  constructor
  · intro hz q
    apply (G.stateRisk_eq_zero_iff hG hα q).mp
    exact (mul_eq_zero.mp (hz q)).resolve_left (ne_of_gt (hp q))
  · intro hn q
    rw [(G.stateRisk_eq_zero_iff hG hα q).mpr (hn q), mul_zero]

/-- Full-graph paired rates, including the zero-rate transient-only case. No
connectivity, occupation, stationary-law, or rate premise is assumed. -/
theorem exists_positive_risk_rates [Fintype Q] (G : WeightedGambler α Q)
    (hG : G.Positive) (hα : α.FullSupport) {x : ℕ → Fin b} (hx : IsWeightedNormal α x) :
    ∃ R : ℝ, 0 ≤ R ∧
      Tendsto (fun n : ℕ => G.logCapitalBits hG G.start (prefixList x n) / n) atTop (𝓝 (-R)) ∧
      Tendsto (fun n : ℕ => G.risk hG G.start (prefixList x n) / n) atTop (𝓝 R) ∧
      (R = 0 → ∃ s : ℕ, ∀ n : ℕ, s ≤ n →
        G.capital G.start (prefixList x n) = G.capital G.start (prefixList x s) ∧
        G.risk hG G.start (prefixList x n) = G.risk hG G.start (prefixList x s)) := by
  obtain ⟨s, hs⟩ := G.machine.weightedNormal_reaches_closedState α hα hx
  let root := G.run G.start (prefixList x s)
  let H := G.restrict root
  let hH : H.Positive := G.restrict_positive hG root
  let y := fun i => x (s + i)
  have hy : IsWeightedNormal α y := (isWeightedNormal_shift_iff α x s).mpr hx
  have hM : ∀ q r, H.machine.Reaches q r := G.restrict_stronglyConnected hs
  obtain ⟨π, _, hp, hlog, hrisk⟩ := H.joint_risk_log_rates hH hα hM hy
  let R : ℝ := ∑ q, π q * H.stateRisk hH q
  have hR : 0 ≤ R := Finset.sum_nonneg fun q _ => mul_nonneg (hp q).le (H.stateRisk_nonneg hH q)
  refine ⟨R, hR, ?_, ?_, ?_⟩
  · have ht : Tendsto (fun n : ℕ =>
        Real.log (G.capital root (prefixList y n)) / n) atTop (𝓝 (-R * Real.log 2)) := by
      have h := hlog.mul_const (Real.log 2)
      convert h using 1
      funext n
      simp only [logCapitalBits, H, restrict_start_capital]
      field_simp [ne_of_gt (Real.log_pos (by norm_num : (1 : ℝ) < 2))]
    have ht' := G.log_rate_of_tail x (fun n => G.capital_pos hG _ _) s ht
    have h := ht'.div_const (Real.log 2)
    have htwo : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
    simp only [mul_div_cancel_right₀ _ htwo] at h
    convert h using 1
    funext n
    simp only [logCapitalBits]
    ring
  · apply G.machine.pathReward_rate_of_tail (fun q _ => G.stateRisk hG q) x s
    change Tendsto (fun n : ℕ => G.risk hG root (prefixList y n) / n) atTop (𝓝 R)
    apply hrisk.congr
    intro n
    exact congrArg (fun z : ℝ => z / n) (G.restrict_start_risk hG root (prefixList y n))
  · intro hz
    have hn : ∀ q a, H.factor q a = 1 := (H.stationary_risk_eq_zero_iff hH hα π hp).mp hz
    refine ⟨s, fun n hsn => ?_⟩
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hsn
    rw [prefix_add, G.capital_append, G.risk_append]
    have hc := H.capital_eq_one hn H.start (prefixList y d)
    have hr := H.risk_eq_zero_of_neutral hH hn H.start (prefixList y d)
    have hc' : G.capital root (prefixList y d) = 1 := by
      simpa only [H, restrict_start_capital] using hc
    have hr' : G.risk hG root (prefixList y d) = 0 := by
      simpa only [H, G.restrict_start_risk hG root] using hr
    rw [hc', hr', mul_one, add_zero]
    exact ⟨rfl, rfl⟩

end WeightedGambler
end
end Agafonov
