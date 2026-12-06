module
public import Agafonov.FiniteKLRisk
public import Agafonov.PositiveRiskDichotomy
@[expose] public section

/-! A quantitative risk theorem after a constructed reset cutoff. The original
extended cumulative risk is never subtracted from itself. -/
namespace Agafonov.WeightedGambler
open Filter Topology
open scoped BigOperators Classical
noncomputable section
variable {b : ℕ} {α : LetterDistribution b} {Q : Type*}

/-- The original transition/factor process restricted after the selected cutoff. -/
abbrev tailGambler (G : WeightedGambler α Q) (x : ℕ → Fin b) (s : ℕ) :=
  G.restrict (G.run G.start (prefixList x s))

/-- Actual normalized full-process capital after the cutoff. -/
def tailCapital (G : WeightedGambler α Q) (x : ℕ → Fin b) (s n : ℕ) : ℝ :=
  G.capital G.start (prefixList x (s + n)) / G.capital G.start (prefixList x s)

/-- A new finite sum of state risks from the cutoff onward. This definition does
not subtract two possibly infinite original cumulative risks. -/
def resetRisk (G : WeightedGambler α Q) (x : ℕ → Fin b) (s : ℕ)
    (hp : (G.tailGambler x s).Positive) (n : ℕ) : ℝ :=
  (G.tailGambler x s).risk hp (G.tailGambler x s).start (prefixList (fun i => x (s + i)) n)

theorem tailCapital_eq (G : WeightedGambler α Q) (x : ℕ → Fin b) (s : ℕ)
    (hs : 0 < G.capital G.start (prefixList x s)) (n : ℕ) :
    G.tailCapital x s n = (G.tailGambler x s).capital (G.tailGambler x s).start
      (prefixList (fun i => x (s + i)) n) := by
  rw [tailCapital, prefix_add, G.capital_append, restrict_start_capital]
  field_simp [ne_of_gt hs]

/-- The finite reset sum agrees with the extended risk accumulated by the
restricted machine on its tail, without using infinite subtraction. -/
theorem resetRisk_extended (G : WeightedGambler α Q) (hα : α.FullSupport)
    (x : ℕ → Fin b) (s : ℕ) (hp : (G.tailGambler x s).Positive) (n : ℕ) :
    ENNReal.ofReal (G.resetRisk x s hp n) =
      (G.tailGambler x s).extendedRisk (G.tailGambler x s).start
        (prefixList (fun i => x (s + i)) n) :=
  ((G.tailGambler x s).extendedRisk_of_positive hp hα _ _).symm

/-- Exact extended-risk accounting: the original total equals old risk plus the
fresh finite reset sum. This equality remains valid when the old risk is infinite. -/
theorem extendedRisk_prefix_split (G : WeightedGambler α Q) (hα : α.FullSupport)
    (x : ℕ → Fin b) (s : ℕ) (hp : (G.tailGambler x s).Positive) (n : ℕ) :
    G.extendedRisk G.start (prefixList x (s + n)) =
      G.extendedRisk G.start (prefixList x s) + ENNReal.ofReal (G.resetRisk x s hp n) := by
  rw [prefix_add, G.extendedRisk_append, G.resetRisk_extended hα x s hp,
    extendedRisk_restrict_start]

/-- Survival forces positivity on the bottom component actually reached by the
normal input. The cutoff and its positivity certificate are outputs. -/
theorem exists_positive_tail [Fintype Q] (G : WeightedGambler α Q)
    (hα : α.FullSupport) {x : ℕ → Fin b} (hx : IsWeightedNormal α x)
    (hc : ∀ n, 0 < G.capital G.start (prefixList x n)) :
    ∃ s : ℕ, (∀ q r, (G.tailGambler x s).machine.Reaches q r) ∧
      (G.tailGambler x s).Positive := by
  obtain ⟨s, hs⟩ := G.machine.weightedNormal_reaches_closedState α hα hx
  let H := G.tailGambler x s
  have hM : ∀ q r, H.machine.Reaches q r := G.restrict_stronglyConnected hs
  have hy := (isWeightedNormal_shift_iff α x s).mpr hx
  have hcap (n : ℕ) : 0 < H.capital H.start (prefixList (fun i => x (s + i)) n) := by
    rw [← G.tailCapital_eq x s (hc s)]
    exact div_pos (hc _) (hc _)
  exact ⟨s, hM, H.positive_of_survival hα hM hy hcap⟩

/-- Complete reset-risk dichotomy for nonnegative wagers: absorbing ruin, or a
positive tail with the joint rate theorem. Zero rate means exact tail neutrality.
Positive rate gives an eventual strict bound for full capital with its actual
cutoff capital retained as a multiplicative factor. -/
theorem reset_risk_dichotomy [Fintype Q] (G : WeightedGambler α Q)
    (hα : α.FullSupport) {x : ℕ → Fin b} (hx : IsWeightedNormal α x) :
    (∃ s : ℕ, ∀ n : ℕ, s ≤ n → G.capital G.start (prefixList x n) = 0) ∨
    (∃ s : ℕ, 0 < G.capital G.start (prefixList x s) ∧
      ∃ hp : (G.tailGambler x s).Positive, ∃ R : ℝ, 0 ≤ R ∧
        Tendsto (fun n : ℕ => (Real.log (G.tailCapital x s n) / Real.log 2) / n) atTop (𝓝 (-R)) ∧
        Tendsto (fun n : ℕ => G.resetRisk x s hp n / n) atTop (𝓝 R) ∧
        (R = 0 → ∀ n : ℕ, G.tailCapital x s n = 1 ∧ G.resetRisk x s hp n = 0) ∧
        (0 < R →
          Tendsto (fun n : ℕ => G.resetRisk x s hp n) atTop atTop ∧
          Tendsto (fun n : ℕ => (Real.log (G.tailCapital x s n) / Real.log 2) /
            G.resetRisk x s hp n) atTop (𝓝 (-1)) ∧
          ∀ γ : ℝ, γ < 1 → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
            G.capital G.start (prefixList x (s + n)) < G.capital G.start (prefixList x s) *
              (2 : ℝ) ^ (-γ * G.resetRisk x s hp n))) := by
  by_cases hz : ∃ s, G.capital G.start (prefixList x s) = 0
  · obtain ⟨s, hs⟩ := hz
    exact Or.inl ⟨s, G.eventual_zero_of_zero_prefix x s hs⟩
  have hc (n : ℕ) : 0 < G.capital G.start (prefixList x n) :=
    lt_of_le_of_ne (G.capital_nonneg _ _) (Ne.symm (fun h => hz ⟨n, h⟩))
  obtain ⟨s, hM, hp⟩ := G.exists_positive_tail hα hx hc
  let H := G.tailGambler x s
  let y := fun i => x (s + i)
  have hy := (isWeightedNormal_shift_iff α x s).mpr hx
  obtain ⟨π, _, hπ, hl, hr⟩ := H.joint_risk_log_rates hp hα hM hy
  let R := ∑ q, π q * H.stateRisk hp q
  have hR : 0 ≤ R := Finset.sum_nonneg fun q _ => mul_nonneg (hπ q).le (H.stateRisk_nonneg hp q)
  refine Or.inr ⟨s, hc s, hp, R, hR, ?_, hr, ?_, ?_⟩
  · simpa only [G.tailCapital_eq x s (hc s), logCapitalBits] using hl
  · intro hzR n
    have hn : ∀ q a, H.factor q a = 1 := (H.stationary_risk_eq_zero_iff hp hα π hπ).mp hzR
    exact ⟨(G.tailCapital_eq x s (hc s) n).trans (H.capital_eq_one hn H.start _),
      H.risk_eq_zero_of_neutral hp hn H.start _⟩
  · intro hpos
    refine ⟨H.risk_tendsto_atTop_of_rate hp y hpos hr, ?_, ?_⟩
    · simpa only [G.tailCapital_eq x s (hc s), logCapitalBits, resetRisk, H, y] using
        H.logCapital_div_risk_tendsto hp y hpos hl hr
    · intro γ hγ
      obtain ⟨N, hN⟩ := H.eventual_strict_risk_bound_of_rates hp y hpos hl hr γ hγ
      refine ⟨N, fun n hn => ?_⟩
      have h := hN n hn
      rw [← G.tailCapital_eq x s (hc s)] at h
      have h' := (div_lt_iff₀ (hc s)).mp h
      simpa only [mul_comm (G.capital G.start (prefixList x s)), resetRisk, H, y] using h'

end
end Agafonov.WeightedGambler
