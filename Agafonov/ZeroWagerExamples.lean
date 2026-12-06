module
public import Agafonov.ResetRiskDichotomy
public import Agafonov.PositiveRiskExamples
@[expose] public section

/-! ADSD E04 and E05 with genuine ENNReal cumulative KL risk. -/
namespace Agafonov.ZeroWagerExamples
open scoped BigOperators ENNReal Classical
open PositiveRiskExamples
noncomputable section

def ruin : WeightedGambler fairCoin Unit where
  step _ _ := ()
  start := ()
  factor _ a := if a = 0 then 2 else 0
  factor_nonneg _ a := by split <;> norm_num
  fair _ := by norm_num [Fin.sum_univ_two, fairCoin, LetterDistribution.uniform]

theorem ruin_rationalWagers : ruin.RationalWagers := by
  intro q a
  refine ⟨if a = 0 then 1 else 0, ?_⟩
  by_cases h : a = 0 <;> norm_num [WeightedGambler.wager, ruin, fairCoin, LetterDistribution.uniform, h]

theorem ruin_stateRisk_top (q : Unit) : ruin.extendedStateRisk q = ∞ := by
  apply (ruin.extendedStateRisk_eq_top_iff fairCoin_fullSupport q).mpr
  exact ⟨1, by norm_num [ruin]⟩

theorem ruin_risk_top (x : ℕ → Fin 2) (n : ℕ) :
    ruin.extendedRisk ruin.start (prefixList x (n + 1)) = ∞ := by
  rw [prefixList_succ, WeightedGambler.extendedRisk, ruin_stateRisk_top, top_add]

/-- E04: normality forces an actual zero wager to be read, after which the exact
extended strict bound becomes `0 < 0`. -/
theorem E04_ruin_counterexample {x : ℕ → Fin 2} (hx : IsWeightedNormal fairCoin x) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ruin.capital ruin.start (prefixList x n) = 0 ∧
      ruin.extendedRisk ruin.start (prefixList x n) = ∞ ∧
      ¬ ruin.capital ruin.start (prefixList x n) <
        WeightedGambler.riskBudget (1/2) (by norm_num) (ruin.extendedRisk ruin.start (prefixList x n)) := by
  obtain ⟨i, hi⟩ := hx.block_occurs [1] (fairCoin.wordMass_pos fairCoin_fullSupport _)
  have hletter : x i = 1 := by simpa [prefixList] using hi
  have hz : ruin.capital ruin.start (prefixList x (i + 1)) = 0 := by
    rw [ruin.capital_prefix_succ]
    simp [ruin, hletter]
  refine ⟨i + 1, fun n hn => ?_⟩
  have hcap := ruin.eventual_zero_of_zero_prefix x (i + 1) hz n hn
  have hr : ruin.extendedRisk ruin.start (prefixList x n) = ∞ := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
    exact ruin_risk_top x k
  exact ⟨hcap, hr, by rw [hcap, hr, WeightedGambler.riskBudget_top]; exact lt_irrefl 0⟩

/-- An initial all-in zero wager, followed by fixed positive fair wagers. -/
def afterZero (A B : ℝ) (hA : 0 < A) (hB : 0 < B) (hf : A + B = 2) :
    WeightedGambler fairCoin Bool where
  step _ _ := true
  start := false
  factor q a := if q then (if a = 0 then A else B) else if a = 0 then 2 else 0
  factor_nonneg q a := by cases q <;> split <;> positivity
  fair q := by
    cases q
    · norm_num [Fin.sum_univ_two, fairCoin, LetterDistribution.uniform]
    · norm_num [Fin.sum_univ_two, fairCoin, LetterDistribution.uniform]
      linarith

theorem afterZero_run_true (A B : ℝ) (hA : 0 < A) (hB : 0 < B) (hf : A + B = 2)
    (w : List (Fin 2)) : (afterZero A B hA hB hf).run true w = true := by
  induction w with
  | nil => rfl
  | cons a w ih => exact ih

theorem afterZero_reachable_true (A B : ℝ) (hA : 0 < A) (hB : 0 < B) (hf : A + B = 2)
    (q : Bool) (hq : (afterZero A B hA hB hf).machine.Reaches true q) : q = true := by
  obtain ⟨w, hw⟩ := hq
  exact hw.symm.trans (afterZero_run_true A B hA hB hf w)

theorem afterZero_restrict_positive (A B : ℝ) (hA : 0 < A) (hB : 0 < B) (hf : A + B = 2) :
    ((afterZero A B hA hB hf).restrict true).Positive := by
  intro q a
  have hq := afterZero_reachable_true A B hA hB hf q.val q.property
  change 0 < if q.val then (if a = 0 then A else B) else if a = 0 then 2 else 0
  rw [hq]
  simp only [↓reduceIte]
  split <;> assumption

theorem afterZero_tail_capital_pos (A B : ℝ) (hA : 0 < A) (hB : 0 < B) (hf : A + B = 2)
    (w : List (Fin 2)) : 0 < (afterZero A B hA hB hf).capital true w := by
  have h := ((afterZero A B hA hB hf).restrict true).capital_pos
    (afterZero_restrict_positive A B hA hB hf) ((afterZero A B hA hB hf).restrict true).start w
  simpa only [WeightedGambler.restrict_start_capital] using h

theorem afterZero_survival (A B : ℝ) (hA : 0 < A) (hB : 0 < B) (hf : A + B = 2)
    (x : ℕ → Fin 2) (hx : x 0 = 0) (n : ℕ) :
    0 < (afterZero A B hA hB hf).capital (afterZero A B hA hB hf).start (prefixList x n) := by
  cases n with
  | zero => exact zero_lt_one
  | succ n =>
    rw [prefixList_succ, WeightedGambler.capital]
    change 0 < (if x 0 = 0 then (2 : ℝ) else 0) * (afterZero A B hA hB hf).capital true _
    rw [ite_eq_left hx]
    exact mul_pos (by norm_num) (afterZero_tail_capital_pos A B hA hB hf _)

theorem afterZero_risk_top (A B : ℝ) (hA : 0 < A) (hB : 0 < B) (hf : A + B = 2)
    (x : ℕ → Fin 2) (n : ℕ) :
    (afterZero A B hA hB hf).extendedRisk (afterZero A B hA hB hf).start (prefixList x (n + 1)) = ∞ := by
  let G := afterZero A B hA hB hf
  have ht : G.extendedStateRisk G.start = ∞ := by
    apply (G.extendedStateRisk_eq_top_iff fairCoin_fullSupport G.start).mpr
    exact ⟨1, by norm_num [G, afterZero]⟩
  rw [prefixList_succ, WeightedGambler.extendedRisk, ht, top_add]

/-- E05: finite positive survival is compatible with infinite original cumulative risk.
The non-strict positive-gamma bound already fails at every nonempty prefix. -/
theorem E05_surviving_infinite_risk (A B : ℝ) (hA : 0 < A) (hB : 0 < B) (hf : A + B = 2)
    (x : ℕ → Fin 2) (hx : x 0 = 0) (γ : ℝ) (hγ : 0 < γ) (n : ℕ) :
    0 < (afterZero A B hA hB hf).capital (afterZero A B hA hB hf).start (prefixList x (n + 1)) ∧
    (afterZero A B hA hB hf).extendedRisk (afterZero A B hA hB hf).start (prefixList x (n + 1)) = ∞ ∧
    ¬ (afterZero A B hA hB hf).capital (afterZero A B hA hB hf).start (prefixList x (n + 1)) ≤
      WeightedGambler.riskBudget γ hγ
        ((afterZero A B hA hB hf).extendedRisk (afterZero A B hA hB hf).start (prefixList x (n + 1))) := by
  have hp := afterZero_survival A B hA hB hf x hx (n + 1)
  have ht := afterZero_risk_top A B hA hB hf x n
  exact ⟨hp, ht, by rw [ht, WeightedGambler.riskBudget_top]; exact not_le_of_gt hp⟩

/-- The exact first E05 example: capital remains two after the missed zero wager. -/
theorem E05_neutral_tail_capital (x : ℕ → Fin 2) (hx : x 0 = 0) (n : ℕ) :
    (afterZero 1 1 (by norm_num) (by norm_num) (by norm_num)).capital false
      (prefixList x (n + 1)) = 2 := by
  let G := afterZero 1 1 (by norm_num) (by norm_num) (by norm_num)
  have ht (w : List (Fin 2)) : G.capital true w = 1 := by
    induction w with
    | nil => rfl
    | cons a w ih => simpa [WeightedGambler.capital, G, afterZero] using ih
  rw [prefixList_succ, WeightedGambler.capital]
  change (if x 0 = 0 then (2 : ℝ) else 0) * G.capital true _ = 2
  rw [ite_eq_left hx, ht, mul_one]

theorem E05_neutral_rationalWagers :
    (afterZero 1 1 (by norm_num) (by norm_num) (by norm_num)).RationalWagers := by
  intro q a
  refine ⟨if q then (1/2 : ℚ) else if a = 0 then 1 else 0, ?_⟩
  cases q <;> by_cases h : a = 0 <;>
    norm_num [WeightedGambler.wager, afterZero, fairCoin, LetterDistribution.uniform, h]

theorem E05_decaying_rationalWagers :
    (afterZero (3/2) (1/2) (by norm_num) (by norm_num) (by norm_num)).RationalWagers := by
  intro q a
  refine ⟨if q then (if a = 0 then (3/4 : ℚ) else 1/4) else if a = 0 then 1 else 0, ?_⟩
  cases q <;> by_cases h : a = 0 <;>
    norm_num [WeightedGambler.wager, afterZero, fairCoin, LetterDistribution.uniform, h]

/-- The stronger E05 example really decays exponentially, while its capital is
positive at every finite time and its original cumulative risk is already infinite. -/
theorem E05_surviving_exponential_loss {x : ℕ → Fin 2}
    (hx : IsWeightedNormal fairCoin x) (hzero : x 0 = 0) :
    (afterZero (3/2) (1/2) (by norm_num) (by norm_num) (by norm_num)).ExponentialLoss x := by
  let G := afterZero (3/2) (1/2) (by norm_num) (by norm_num) (by norm_num)
  let H := G.restrict true
  have hp : H.Positive := afterZero_restrict_positive _ _ _ _ _
  have hM : ∀ q r, H.machine.Reaches q r := by
    intro q r
    have hq := afterZero_reachable_true _ _ _ _ _ q.val q.property
    have hr := afterZero_reachable_true _ _ _ _ _ r.val r.property
    have he : q = r := Subtype.ext (hq.trans hr.symm)
    subst r
    exact Selector.Reaches.refl _ _
  have hy := (isWeightedNormal_shift_iff fairCoin x 1).mpr hx
  have hbad : ∃ q a, H.factor q a ≠ 1 := by
    refine ⟨H.start, 0, ?_⟩
    norm_num [H, G, WeightedGambler.restrict, afterZero]
  obtain ⟨L, hL, ht⟩ := H.negative_log_rate fairCoin_fullSupport hM hp hy hbad
  have hc (n : ℕ) : 0 < G.capital G.start (prefixList x n) :=
    afterZero_survival _ _ _ _ _ x hzero n
  apply G.exponentialLoss_of_log_rate x hc hL
  apply G.log_rate_of_tail x hc 1
  have hroot : G.run G.start (prefixList x 1) = true := by
    simp [G, afterZero, WeightedGambler.run, WeightedGambler.machine, Selector.run, prefixList]
  rw [hroot]
  simpa only [H, WeightedGambler.restrict_start_capital] using ht

/-- E05 also admits normal inputs: shift any normal input to a zero. The witness
keeps positive finite capital, infinite cumulative risk, and a false non-strict bound. -/
theorem E05_normal_counterexample_from_normal {x : ℕ → Fin 2}
    (hx : IsWeightedNormal fairCoin x) :
    ∃ y : ℕ → Fin 2, IsWeightedNormal fairCoin y ∧ ∀ n : ℕ,
      0 < (afterZero 1 1 (by norm_num) (by norm_num) (by norm_num)).capital false
        (prefixList y (n + 1)) ∧
      (afterZero 1 1 (by norm_num) (by norm_num) (by norm_num)).extendedRisk false
        (prefixList y (n + 1)) = ∞ ∧
      ¬ (afterZero 1 1 (by norm_num) (by norm_num) (by norm_num)).capital false
        (prefixList y (n + 1)) ≤ 0 := by
  obtain ⟨i, hi⟩ := hx.block_occurs [0] (fairCoin.wordMass_pos fairCoin_fullSupport _)
  have hletter : x i = 0 := by simpa [prefixList] using hi
  refine ⟨fun j => x (i + j), (isWeightedNormal_shift_iff fairCoin x i).mpr hx, fun n => ?_⟩
  have hz : (fun j => x (i + j)) 0 = 0 := by simpa using hletter
  have hp := afterZero_survival 1 1 (by norm_num) (by norm_num) (by norm_num) (fun j => x (i + j)) hz (n + 1)
  exact ⟨hp, afterZero_risk_top _ _ _ _ _ _ n, not_le_of_gt hp⟩

/-- The stronger decaying counterexample also has a normal witness obtained from
any normal stream, while original extended risk remains infinite at each positive time. -/
theorem E05_decaying_normal_counterexample_from_normal {x : ℕ → Fin 2}
    (hx : IsWeightedNormal fairCoin x) :
    ∃ y : ℕ → Fin 2, IsWeightedNormal fairCoin y ∧
      (afterZero (3/2) (1/2) (by norm_num) (by norm_num) (by norm_num)).ExponentialLoss y ∧
      ∀ n : ℕ,
        0 < (afterZero (3/2) (1/2) (by norm_num) (by norm_num) (by norm_num)).capital false
          (prefixList y (n + 1)) ∧
        (afterZero (3/2) (1/2) (by norm_num) (by norm_num) (by norm_num)).extendedRisk false
          (prefixList y (n + 1)) = ∞ := by
  obtain ⟨i, hi⟩ := hx.block_occurs [0] (fairCoin.wordMass_pos fairCoin_fullSupport _)
  have hletter : x i = 0 := by simpa [prefixList] using hi
  let y := fun j => x (i + j)
  have hy : IsWeightedNormal fairCoin y := (isWeightedNormal_shift_iff fairCoin x i).mpr hx
  have hz : y 0 = 0 := by simpa [y] using hletter
  exact ⟨y, hy, E05_surviving_exponential_loss hy hz, fun n =>
    ⟨afterZero_survival _ _ _ _ _ y hz (n + 1), afterZero_risk_top _ _ _ _ _ y n⟩⟩

theorem afterZero_root_one (A B : ℝ) (hA : 0 < A) (hB : 0 < B) (hf : A + B = 2)
    (x : ℕ → Fin 2) : (afterZero A B hA hB hf).run (afterZero A B hA hB hf).start
      (prefixList x 1) = true := by
  simp [afterZero, WeightedGambler.run, WeightedGambler.machine, Selector.run, prefixList]

theorem afterZero_tail_positive (A B : ℝ) (hA : 0 < A) (hB : 0 < B) (hf : A + B = 2)
    (x : ℕ → Fin 2) : ((afterZero A B hA hB hf).tailGambler x 1).Positive := by
  unfold WeightedGambler.tailGambler
  rw [afterZero_root_one]
  exact afterZero_restrict_positive A B hA hB hf

/-- The E05 neutral tail has zero reset risk, while the original ENNReal risk
remains infinite. The new sum has not been obtained by infinity minus infinity. -/
theorem E05_infinite_original_zero_reset (x : ℕ → Fin 2) (n : ℕ) :
    (afterZero 1 1 (by norm_num) (by norm_num) (by norm_num)).extendedRisk false
      (prefixList x (n + 1)) = ∞ ∧
    (afterZero 1 1 (by norm_num) (by norm_num) (by norm_num)).resetRisk x 1
      (afterZero_tail_positive 1 1 (by norm_num) (by norm_num) (by norm_num) x) n = 0 := by
  let G := afterZero 1 1 (by norm_num) (by norm_num) (by norm_num)
  let H := G.tailGambler x 1
  have hp : H.Positive := afterZero_tail_positive _ _ _ _ _ x
  have hn : ∀ q a, H.factor q a = 1 := by
    intro ⟨q, hq⟩ a
    have hq' : G.machine.Reaches true q := by
      rwa [afterZero_root_one] at hq
    have he := afterZero_reachable_true _ _ _ _ _ q hq'
    change (if q then (if a = 0 then (1 : ℝ) else 1) else if a = 0 then 2 else 0) = 1
    rw [he]
    simp
  exact ⟨afterZero_risk_top _ _ _ _ _ x n, H.risk_eq_zero_of_neutral hp hn H.start _⟩

/-- No finite multiplicative prefactor repairs E05 when the original infinite
cumulative risk is retained. -/
theorem E05_no_finite_prefactor (A B : ℝ) (hA : 0 < A) (hB : 0 < B) (hf : A + B = 2)
    (x : ℕ → Fin 2) (hx : x 0 = 0) (C γ : ℝ) (hγ : 0 < γ) (n : ℕ) :
    ¬ (afterZero A B hA hB hf).capital false (prefixList x (n + 1)) ≤
      C * WeightedGambler.riskBudget γ hγ
        ((afterZero A B hA hB hf).extendedRisk false (prefixList x (n + 1))) := by
  have ht := afterZero_risk_top A B hA hB hf x n
  change (afterZero A B hA hB hf).extendedRisk false (prefixList x (n + 1)) = ∞ at ht
  rw [ht, WeightedGambler.riskBudget_top, mul_zero]
  exact not_le_of_gt (afterZero_survival A B hA hB hf x hx (n + 1))

end
end Agafonov.ZeroWagerExamples
