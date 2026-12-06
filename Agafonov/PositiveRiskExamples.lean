module
public import Agafonov.PositiveRiskDichotomy
@[expose] public section

/-! Exact neutral and positive-transient counterexamples to the unqualified ADSD
strict risk bound. These are separate from, and do not change, the source text. -/
namespace Agafonov.PositiveRiskExamples
open scoped BigOperators
noncomputable section

abbrev fairCoin : LetterDistribution 2 := LetterDistribution.uniform 2 (by decide)

theorem fairCoin_fullSupport : fairCoin.FullSupport := by
  intro a
  norm_num [fairCoin, LetterDistribution.uniform]

def noBet : WeightedGambler fairCoin Unit where
  step _ _ := ()
  start := ()
  factor _ _ := 1
  factor_nonneg _ _ := zero_le_one
  fair _ := by simpa using fairCoin.sum_eq_one

theorem noBet_positive : noBet.Positive := fun _ _ => zero_lt_one

theorem noBet_rationalWagers : noBet.RationalWagers := by
  intro q a
  exact ⟨1/2, by norm_num [WeightedGambler.wager, noBet, fairCoin, LetterDistribution.uniform]⟩

theorem noBet_capital (w : List (Fin 2)) : noBet.capital () w = 1 :=
  noBet.capital_eq_one (fun _ _ => rfl) () w

theorem noBet_risk (w : List (Fin 2)) : noBet.risk noBet_positive () w = 0 :=
  noBet.risk_eq_zero_of_neutral noBet_positive (fun _ _ => rfl) () w

/-- E02: the printed strict inequality becomes `1 < 1`, at every prefix. -/
theorem E02_noBet_strict_bound_false (x : ℕ → Fin 2) (γ : ℝ) (n : ℕ) :
    ¬ noBet.capital noBet.start (prefixList x n) <
      (2 : ℝ) ^ (-γ * noBet.risk noBet_positive noBet.start (prefixList x n)) := by
  change ¬ noBet.capital () _ < (2 : ℝ) ^ (-γ * noBet.risk noBet_positive () _)
  rw [noBet_capital, noBet_risk]
  norm_num

/-- E03's exact uniform-law multipliers, corresponding to wagers (3/4,1/4)
in the initial state and (1/2,1/2) thereafter. -/
def transient : WeightedGambler fairCoin Bool where
  step _ _ := true
  start := false
  factor q a := if q then 1 else if a = 0 then 3 / 2 else 1 / 2
  factor_nonneg q a := by cases q <;> simp_all; split <;> norm_num
  fair q := by cases q <;> norm_num [Fin.sum_univ_two, fairCoin, LetterDistribution.uniform]

theorem transient_positive : transient.Positive := by
  intro q a
  cases q <;> simp [transient]
  split <;> norm_num

theorem transient_rationalWagers : transient.RationalWagers := by
  intro q a
  refine ⟨if q then (1/2 : ℚ) else if a = 0 then 3/4 else 1/4, ?_⟩
  cases q <;> by_cases ha : a = 0 <;>
    norm_num [WeightedGambler.wager, transient, fairCoin, LetterDistribution.uniform, ha]

theorem transient_tail_capital (w : List (Fin 2)) : transient.capital true w = 1 := by
  induction w with
  | nil => rfl
  | cons a w ih => simpa [WeightedGambler.capital, transient] using ih

theorem transient_tail_risk (w : List (Fin 2)) : transient.risk transient_positive true w = 0 := by
  induction w with
  | nil => rfl
  | cons a w ih => simpa [WeightedGambler.stateRisk, transient] using ih

theorem transient_prefix_capital (x : ℕ → Fin 2) (hx : x 0 = 0) (n : ℕ) :
    transient.capital transient.start (prefixList x (n + 1)) = 3 / 2 := by
  rw [prefixList_succ, WeightedGambler.capital]
  change (if x 0 = 0 then (3/2 : ℝ) else 1/2) * transient.capital true _ = _
  rw [ite_eq_left hx, transient_tail_capital, mul_one]

theorem transient_prefix_risk (x : ℕ → Fin 2) (n : ℕ) :
    transient.risk transient_positive transient.start (prefixList x (n + 1)) =
      transient.stateRisk transient_positive false := by
  rw [prefixList_succ, WeightedGambler.risk_cons]
  change transient.stateRisk transient_positive false + transient.risk transient_positive true _ = _
  rw [transient_tail_risk, add_zero]

theorem transient_initial_risk_pos : 0 < transient.stateRisk transient_positive false := by
  apply transient.stateRisk_pos transient_positive fairCoin_fullSupport
  exact ⟨0, by norm_num [transient]⟩

/-- E03's exact displayed risk is half of `log₂(4/3)`. -/
theorem transient_initial_risk_exact :
    transient.stateRisk transient_positive false = Real.log (4/3) / (2 * Real.log 2) := by
  have hlog : Real.log (3/2) + Real.log (1/2) = -Real.log (4/3) := by
    rw [← Real.log_mul (by norm_num : (3/2 : ℝ) ≠ 0) (by norm_num : (1/2 : ℝ) ≠ 0)]
    have he : (3/2 : ℝ) * (1/2) = (4/3 : ℝ)⁻¹ := by norm_num
    rw [he, Real.log_inv]
  dsimp [WeightedGambler.stateRisk]
  norm_num [Fin.sum_univ_two, transient, fairCoin, LetterDistribution.uniform]
  have htwo : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
  field_simp
  linarith

/-- E03: every nonempty prefix violates even the non-strict proposed bound. -/
theorem E03_transient_risk_bound_false (x : ℕ → Fin 2) (hx : x 0 = 0) (n : ℕ) :
    ¬ transient.capital transient.start (prefixList x (n + 1)) ≤
      (2 : ℝ) ^ (-(1/2 : ℝ) * transient.risk transient_positive transient.start
        (prefixList x (n + 1))) := by
  rw [transient_prefix_capital x hx, transient_prefix_risk]
  have hpow : (2 : ℝ) ^ (-(1/2 : ℝ) * transient.stateRisk transient_positive false) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by nlinarith [transient_initial_risk_pos])
  intro h
  linarith

/-- A zero rate does not mean zero accumulated risk: this positive transient example
has a fixed strictly positive total risk and constant capital after its first symbol. -/
theorem transient_risk_rate_zero (x : ℕ → Fin 2) :
    Filter.Tendsto (fun n : ℕ => transient.risk transient_positive transient.start (prefixList x n) / n)
      Filter.atTop (nhds 0) := by
  apply (Filter.tendsto_add_atTop_iff_nat 1).mp
  simp_rw [transient_prefix_risk]
  exact (tendsto_const_div_atTop_nhds_zero_nat _).comp (Filter.tendsto_add_atTop_nat 1)

/-- Every normal stream yields a normal counterexample stream, by shifting to an
occurrence of zero. Existing normal-stream existence makes this nonvacuous. -/
theorem E03_normal_counterexample_from_normal {x : ℕ → Fin 2}
    (hx : IsWeightedNormal fairCoin x) :
    ∃ y : ℕ → Fin 2, IsWeightedNormal fairCoin y ∧ ∀ n : ℕ,
      ¬ transient.capital transient.start (prefixList y (n + 1)) ≤
        (2 : ℝ) ^ (-(1/2 : ℝ) * transient.risk transient_positive transient.start
          (prefixList y (n + 1))) := by
  obtain ⟨i, hi⟩ := hx.block_occurs [0] (fairCoin.wordMass_pos fairCoin_fullSupport _)
  have hzero : x i = 0 := by simpa [prefixList] using hi
  refine ⟨fun j => x (i + j), (isWeightedNormal_shift_iff fairCoin x i).mpr hx, ?_⟩
  intro n
  exact E03_transient_risk_bound_false _ (by simpa using hzero) n

end
end Agafonov.PositiveRiskExamples
