module
public import Agafonov.Algthermo.AdaptiveCapitalRate
public import Agafonov.Algthermo.SelectionOutputRate
public import Mathlib.Topology.Algebra.Monoid
@[expose] public section

/-!
# Absolute-time binary state balance

A small rational tilt of one state detects any nonvanishing physical-time
imbalance. Conversely, the finite sum of absolute imbalances bounds the
logarithm of every full-support capital. Smoothing preserves an exponential
gain with a strictly smaller positive rate, including for wagers with zeros.
-/

namespace Agafonov.Algthermo

open Filter Topology Multihead
open scoped BigOperators

private theorem balanceCapital_pos {q k : ℕ}
    (G : AdaptiveMultiheadGambler (Fin 2) (Fin q) k)
    (x : ℕ → Fin 2) (hp : ∀ u a, 0 < G.factor u a) (n : ℕ) :
    0 < G.finiteNormalizedCapital (prefixList x n) := by
  induction n with
  | zero =>
      change 0 < G.finiteNormalizedCapital []
      rw [G.finiteNormalizedCapital_nil]
      exact zero_lt_one
  | succ n ih =>
      rw [AdaptiveMultiheadGambler.prefixList_snoc',
        G.finiteNormalizedCapital_snoc, G.finiteBetState_prefix]
      exact mul_pos ih (hp _ _)

/-- Full dimension excludes every strictly positive eventual upper
logarithmic rate threshold, for any strictly positive betting table. -/
private theorem balance_logRate_eventually_lt {h q : ℕ} (hh : 0 < h)
    (x : ℕ → Fin 2) (hd : DimensionNormal h x)
    (G : AdaptiveMultiheadGambler (Fin 2) (Fin q) (h - 1))
    (hp : ∀ u a, 0 < G.factor u a) (c : ℝ) (hc : 0 < c) :
    ∀ᶠ n : ℕ in atTop,
      Real.log (G.finiteNormalizedCapital (prefixList x n)) / (n : ℝ) < c := by
  classical
  have hb : 1 < Real.exp c := by
    rw [← Real.exp_zero]
    exact Real.exp_lt_exp.mpr hc
  have hno : ¬ ExponentialGain
      (fun n => G.finiteNormalizedCapital (prefixList x n)) := by
    intro hg
    have H := adim_lt_one_of_adaptiveExponentialGain
      (by decide : 2 ≤ 2) hh G x hg
    change adim h {x} = 1 at hd
    rw [hd] at H
    exact (lt_irrefl (1 : ℝ)) H
  have hco : ¬ ∀ N : ℕ, ∃ n ≥ N,
      Real.exp c ^ n ≤ G.finiteNormalizedCapital (prefixList x n) :=
    fun H => hno ⟨Real.exp c, hb, H⟩
  obtain ⟨N, hN⟩ := not_forall.mp hco
  refine eventually_atTop.2 ⟨max N 1, ?_⟩
  intro n hn
  have hpos : (0 : ℝ) < n := by
    exact_mod_cast (zero_lt_one.trans_le ((le_max_right N 1).trans hn))
  have hlt : G.finiteNormalizedCapital (prefixList x n) < Real.exp c ^ n :=
    lt_of_not_ge (fun H => hN ⟨n, (le_max_left N 1).trans hn, H⟩)
  have hlog := Real.log_lt_log (balanceCapital_pos G x hp n) hlt
  rw [Real.log_pow, Real.log_exp, mul_comm (n : ℝ) c] at hlog
  exact (div_lt_iff₀ hpos).2 hlog

/-- An elementary uniform lower bound on the log return of a small tilt. -/
private theorem balance_log_tilt_lower (v : ℝ) (hv : -(1 / 2 : ℝ) ≤ v) :
    v - 2 * v ^ 2 ≤ Real.log (1 + v) := by
  have hp : 0 < 1 + v := by
    calc
      0 < (1 / 2 : ℝ) := by norm_num
      _ = 1 + -(1 / 2 : ℝ) := by norm_num
      _ ≤ 1 + v := add_le_add le_rfl hv
  have hlog := Real.log_le_sub_one_of_pos (inv_pos.mpr hp)
  rw [Real.log_inv] at hlog
  have hrec : 1 - (1 + v)⁻¹ ≤ Real.log (1 + v) := by
    calc
      _ = -((1 + v)⁻¹ - 1) := by ring
      _ ≤ -(-Real.log (1 + v)) := neg_le_neg hlog
      _ = _ := neg_neg _
  have hcoef : 0 ≤ 1 + 2 * v := by
    calc
      0 = 1 + 2 * -(1 / 2 : ℝ) := by norm_num
      _ ≤ 1 + 2 * v :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left hv (by norm_num))
  have hprod : (v - 2 * v ^ 2) * (1 + v) ≤
      (1 - (1 + v)⁻¹) * (1 + v) := by
    calc
      _ = v - v ^ 2 * (1 + 2 * v) := by ring
      _ ≤ v := sub_le_self _ (mul_nonneg (sq_nonneg _) hcoef)
      _ = _ := by rw [sub_mul, inv_mul_cancel₀ hp.ne']; ring
  exact (le_of_mul_le_mul_right hprod hp).trans hrec

/-- The signed rational tilt bets uniformly away from the focused state.
At every positive horizon its mean log capital dominates the signed
physical-time imbalance, up to a uniform quadratic loss. -/
private theorem balance_exists_tilt {q k : ℕ}
    (G : AdaptiveMultiheadGambler (Fin 2) (Fin q) k)
    (x : ℕ → Fin 2) (focus : Fin q) (r : ℚ)
    (hr : |(r : ℝ)| < 1 / 2) :
    ∃ F : AdaptiveMultiheadGambler (Fin 2) (Fin q) k,
      (∀ u a, 0 < F.factor u a) ∧
      ∀ n : ℕ, 0 < n →
        (r : ℝ) *
          (frequency (fun t => G.betState x t = focus ∧ x t = 0) n -
            frequency (fun t => G.betState x t = focus ∧ x t = 1) n) -
          4 * (r : ℝ) ^ 2 ≤
        Real.log (F.finiteNormalizedCapital (prefixList x n)) / (n : ℝ) := by
  classical
  have hrlo := (abs_lt.mp hr).1
  have hrhi := (abs_lt.mp hr).2
  let p : ℚ := (1 + r) / 2
  have hpr : (p : ℝ) = (1 + (r : ℝ)) / 2 := by simp [p]
  have hplo : 0 < (p : ℝ) := by
    rw [hpr]
    apply div_pos _ (by norm_num)
    calc
      0 < (1 / 2 : ℝ) := by norm_num
      _ = 1 + -(1 / 2 : ℝ) := by norm_num
      _ ≤ 1 + (r : ℝ) := add_le_add le_rfl hrlo.le
  have hphi : (p : ℝ) < 1 := by
    rw [hpr]
    apply (div_lt_iff₀ (by norm_num : (0 : ℝ) < 2)).2
    calc
      1 + (r : ℝ) ≤ 1 + 1 / 2 := add_le_add le_rfl hrhi.le
      _ < 1 * 2 := by norm_num
  have hp : 0 < p := by exact_mod_cast hplo
  have hp1 : p < 1 := by exact_mod_cast hphi
  let F := adaptiveTiltGambler G focus p hp hp1
  have hfac (u : Fin q) (a : Fin 2) :
      F.factor u a = 2 * (adaptiveTiltBet focus p u a : ℝ) := by
    change (Fintype.card (Fin 2) : ℝ) * (adaptiveTiltBet focus p u a : ℝ) = _
    norm_num
  have hpos : ∀ u a, 0 < F.factor u a := by
    intro u a
    rw [hfac]
    exact mul_pos (by norm_num) (by
      exact_mod_cast adaptiveTiltBet_pos focus p hp hp1 u a)
  have hstate (j : ℕ) : F.betState x j = G.betState x j :=
    adaptiveReweight_betState G (adaptiveTiltBet focus p)
      (fun u a => (adaptiveTiltBet_pos focus p hp hp1 u a).le)
      (adaptiveTiltBet_fair focus p) x j
  have hzero : F.factor focus 0 = 1 + (r : ℝ) := by
    have ht : adaptiveTiltBet focus p focus 0 = p := by simp [adaptiveTiltBet]
    rw [hfac, ht, hpr]
    ring
  have hone : F.factor focus 1 = 1 - (r : ℝ) := by
    have ht : adaptiveTiltBet focus p focus 1 = 1 - p := by
      norm_num [adaptiveTiltBet]
    rw [hfac, ht, Rat.cast_sub, Rat.cast_one, hpr]
    ring
  have hout (u : Fin q) (hu : u ≠ focus) (a : Fin 2) :
      F.factor u a = 1 := by
    rw [hfac]
    norm_num [adaptiveTiltBet, hu]
  refine ⟨F, hpos, ?_⟩
  intro n hn
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  let A : ℝ := adaptiveStateLetterCount G x focus 0 n
  let B : ℝ := adaptiveStateLetterCount G x focus 1 n
  have hcount (u : Fin q) (a : Fin 2) :
      adaptiveStateLetterCount F x u a n = adaptiveStateLetterCount G x u a n := by
    unfold adaptiveStateLetterCount
    simp only [hstate]
  have hlog : Real.log (F.finiteNormalizedCapital (prefixList x n)) =
      A * Real.log (1 + (r : ℝ)) + B * Real.log (1 - (r : ℝ)) := by
    calc
      _ = ∑ t ∈ Finset.range n, Real.log (F.factor (F.betState x t) (x t)) :=
        adaptiveLogCapital F x hpos n
      _ = ∑ u : Fin q, ∑ a : Fin 2,
          (adaptiveStateLetterCount F x u a n : ℝ) * Real.log (F.factor u a) :=
        adaptiveStateReward_counts F x n (fun u a => Real.log (F.factor u a))
      _ = ∑ u : Fin q, ∑ a : Fin 2,
          (adaptiveStateLetterCount G x u a n : ℝ) * Real.log (F.factor u a) := by
        simp only [hcount]
      _ = ∑ a : Fin 2,
          (adaptiveStateLetterCount G x focus a n : ℝ) * Real.log (F.factor focus a) := by
        apply Finset.sum_eq_single focus
        · intro u _ hu
          apply Finset.sum_eq_zero
          intro a _
          rw [hout u hu a, Real.log_one, mul_zero]
        · intro hu
          exact (hu (Finset.mem_univ focus)).elim
      _ = _ := by rw [Fin.sum_univ_two, hzero, hone]
  have hcard (a : Fin 2) : (adaptiveStateLetterCount G x focus a n : ℝ) ≤ n := by
    have hh : adaptiveStateLetterCount G x focus a n ≤ n := by
      unfold adaptiveStateLetterCount
      calc
        _ ≤ (Finset.range n).card :=
          Finset.card_le_card (Finset.filter_subset _ _)
        _ = n := Finset.card_range n
    exact_mod_cast hh
  have hA : 0 ≤ A := Nat.cast_nonneg _
  have hB : 0 ≤ B := Nat.cast_nonneg _
  have hAB : A + B ≤ 2 * (n : ℝ) := by
    calc
      _ ≤ (n : ℝ) + (n : ℝ) := add_le_add (hcard 0) (hcard 1)
      _ = _ := by ring
  have hminus : -(1 / 2 : ℝ) ≤ -(r : ℝ) := neg_le_neg hrhi.le
  have hlo := balance_log_tilt_lower (r : ℝ) hrlo.le
  have hhi : -(r : ℝ) - 2 * (-(r : ℝ)) ^ 2 ≤ Real.log (1 - (r : ℝ)) := by
    simpa only [sub_eq_add_neg] using balance_log_tilt_lower (-(r : ℝ)) hminus
  have hpen : 2 * (r : ℝ) ^ 2 * (A + B) ≤ 4 * (r : ℝ) ^ 2 * (n : ℝ) := by
    calc
      _ ≤ 2 * (r : ℝ) ^ 2 * (2 * (n : ℝ)) :=
        mul_le_mul_of_nonneg_left hAB (mul_nonneg (by norm_num) (sq_nonneg _))
      _ = _ := by ring
  have hbound : (r : ℝ) * (A - B) - 4 * (r : ℝ) ^ 2 * (n : ℝ) ≤
      Real.log (F.finiteNormalizedCapital (prefixList x n)) := by
    calc
      _ ≤ (r : ℝ) * (A - B) - 2 * (r : ℝ) ^ 2 * (A + B) :=
        sub_le_sub_left hpen _
      _ = A * ((r : ℝ) - 2 * (r : ℝ) ^ 2) +
          B * (-(r : ℝ) - 2 * (-(r : ℝ)) ^ 2) := by ring
      _ ≤ A * Real.log (1 + (r : ℝ)) + B * Real.log (1 - (r : ℝ)) :=
        add_le_add (mul_le_mul_of_nonneg_left hlo hA)
          (mul_le_mul_of_nonneg_left hhi hB)
      _ = _ := hlog.symm
  rw [adaptiveState_frequency_eq]
  apply (le_div_iff₀ hnR).2
  calc
    ((r : ℝ) * ((A - B) / (n : ℝ)) - 4 * (r : ℝ) ^ 2) * (n : ℝ) =
        (r : ℝ) * (((A - B) / (n : ℝ)) * (n : ℝ)) -
          4 * (r : ℝ) ^ 2 * (n : ℝ) := by ring
    _ = (r : ℝ) * (A - B) - 4 * (r : ℝ) ^ 2 * (n : ℝ) := by
      rw [div_mul_cancel₀ _ hnR.ne']
    _ ≤ _ := hbound

/-- A full-dimension tape has vanishing signed imbalance at every state
of every controller with the given number of heads. -/
private theorem balance_of_dimensionNormal {h q : ℕ} (hh : 0 < h)
    (x : ℕ → Fin 2) (hd : DimensionNormal h x)
    (G : AdaptiveMultiheadGambler (Fin 2) (Fin q) (h - 1)) (u : Fin q) :
    Tendsto (fun n => frequency (fun t => G.betState x t = u ∧ x t = 0) n -
      frequency (fun t => G.betState x t = u ∧ x t = 1) n) atTop (𝓝 0) := by
  apply Metric.tendsto_atTop.2
  intro ε hε
  have hmin : 0 < min (1 / 2 : ℝ) (ε / 8) :=
    lt_min (by norm_num) (div_pos hε (by norm_num))
  obtain ⟨r, hrpos, hrmin⟩ := exists_rat_btwn hmin
  have hrhalf : |(r : ℝ)| < 1 / 2 := by
    rw [abs_of_pos hrpos]
    exact hrmin.trans_le (min_le_left _ _)
  have hrneg : |((-r : ℚ) : ℝ)| < 1 / 2 := by
    simpa only [Rat.cast_neg, abs_neg] using hrhalf
  obtain ⟨F, hFpos, hF⟩ := balance_exists_tilt G x u r hrhalf
  obtain ⟨H, hHpos, hH⟩ := balance_exists_tilt G x u (-r) hrneg
  let c : ℝ := (r : ℝ) * ε / 2
  have hc : 0 < c := div_pos (mul_pos hrpos hε) (by norm_num)
  have hrε : (r : ℝ) < ε / 8 := hrmin.trans_le (min_le_right _ _)
  have hpen : 4 * (r : ℝ) ^ 2 ≤ c := by
    have hfour : 4 * (r : ℝ) ≤ ε / 2 := by
      calc
        _ ≤ 4 * (ε / 8) := mul_le_mul_of_nonneg_left hrε.le (by norm_num)
        _ = _ := by ring
    calc
      _ = (r : ℝ) * (4 * (r : ℝ)) := by ring
      _ ≤ (r : ℝ) * (ε / 2) := mul_le_mul_of_nonneg_left hfour hrpos.le
      _ = c := by dsimp [c]; ring
  obtain ⟨NF, hNF⟩ := eventually_atTop.1
    (balance_logRate_eventually_lt hh x hd F hFpos c hc)
  obtain ⟨NH, hNH⟩ := eventually_atTop.1
    (balance_logRate_eventually_lt hh x hd H hHpos c hc)
  refine ⟨max (max NF NH) 1, ?_⟩
  intro n hn
  have hnpos : 0 < n := zero_lt_one.trans_le ((le_max_right _ _).trans hn)
  have hnF : NF ≤ n :=
    (le_max_left NF NH).trans ((le_max_left (max NF NH) 1).trans hn)
  have hnH : NH ≤ n :=
    (le_max_right NF NH).trans ((le_max_left (max NF NH) 1).trans hn)
  let D : ℝ := frequency (fun t => G.betState x t = u ∧ x t = 0) n -
    frequency (fun t => G.betState x t = u ∧ x t = 1) n
  have hplus : (r : ℝ) * D - 4 * (r : ℝ) ^ 2 < c :=
    (hF n hnpos).trans_lt (hNF n hnF)
  have hminus : (r : ℝ) * (-D) - 4 * (r : ℝ) ^ 2 < c := by
    have H' : ((-r : ℚ) : ℝ) * D - 4 * ((-r : ℚ) : ℝ) ^ 2 < c :=
      (hH n hnpos).trans_lt (hNH n hnH)
    simpa only [Rat.cast_neg, neg_sq, neg_mul, mul_neg] using H'
  have hsolve (z : ℝ) (hz : (r : ℝ) * z - 4 * (r : ℝ) ^ 2 < c) :
      z < ε := by
    have hmul : (r : ℝ) * z < (r : ℝ) * ε := by
      calc
        (r : ℝ) * z = ((r : ℝ) * z - 4 * (r : ℝ) ^ 2) +
            4 * (r : ℝ) ^ 2 := by ring
        _ < c + 4 * (r : ℝ) ^ 2 := add_lt_add_of_lt_of_le hz le_rfl
        _ ≤ c + c := add_le_add le_rfl hpen
        _ = (r : ℝ) * ε := by dsimp [c]; ring
    apply lt_of_not_ge
    intro hge
    exact (not_lt_of_ge (mul_le_mul_of_nonneg_left hge hrpos.le)) hmul
  change dist D 0 < ε
  rw [Real.dist_eq, sub_zero, abs_lt]
  exact ⟨by simpa only [neg_neg] using neg_lt_neg (hsolve (-D) hminus),
    hsolve D hplus⟩

/-- If all absolute-time imbalances vanish, the mean log capital of a
strictly positive table is eventually below every positive threshold. -/
private theorem balance_logRate_of_balance {h : ℕ} (x : ℕ → Fin 2)
    (hbal : ∀ q (G : AdaptiveMultiheadGambler (Fin 2) (Fin q) (h - 1)) u,
      Tendsto (fun n => frequency (fun t => G.betState x t = u ∧ x t = 0) n -
        frequency (fun t => G.betState x t = u ∧ x t = 1) n) atTop (𝓝 0))
    {q : ℕ} (G : AdaptiveMultiheadGambler (Fin 2) (Fin q) (h - 1))
    (hp : ∀ u a, 0 < G.factor u a) (c : ℝ) (hc : 0 < c) :
    ∀ᶠ n : ℕ in atTop,
      Real.log (G.finiteNormalizedCapital (prefixList x n)) / (n : ℝ) < c := by
  let D (u : Fin q) (n : ℕ) : ℝ :=
    frequency (fun t => G.betState x t = u ∧ x t = 0) n -
      frequency (fun t => G.betState x t = u ∧ x t = 1) n
  let K (u : Fin q) : ℝ :=
    |Real.log (G.factor u 0) - Real.log (G.factor u 1)|
  let S (n : ℕ) : ℝ := ∑ u : Fin q, |D u n| / 2 * K u
  have hrow (u : Fin q) :
      Tendsto (fun n => |D u n| / 2 * K u) atTop (𝓝 0) := by
    have hcont : Continuous (fun z : ℝ => |z| / 2 * K u) :=
      (continuous_abs.div_const 2).mul continuous_const
    have hD : Tendsto (D u) atTop (𝓝 0) := hbal q G u
    have H := (hcont.tendsto (0 : ℝ)).comp hD
    change Tendsto (fun n => |D u n| / 2 * K u) atTop
      (𝓝 (|(0 : ℝ)| / 2 * K u)) at H
    rw [abs_zero, zero_div, zero_mul] at H
    exact H
  have hsum : Tendsto S atTop (𝓝 (∑ _u : Fin q, (0 : ℝ))) :=
    tendsto_finsetSum Finset.univ (fun u _ => hrow u)
  have hlim : Tendsto S atTop (𝓝 0) := by
    simpa only [Finset.sum_const_zero] using hsum
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hlim c hc
  refine eventually_atTop.2 ⟨max N 1, ?_⟩
  intro n hn
  have hnR : (0 : ℝ) < n := by
    exact_mod_cast (zero_lt_one.trans_le ((le_max_right N 1).trans hn))
  have hsmall := hN n ((le_max_left N 1).trans hn)
  rw [Real.dist_eq, sub_zero] at hsmall
  have hupper := div_le_div_of_nonneg_right
    (adaptiveLogCapital_le_imbalance G x hp n) hnR.le
  have heq :
      (∑ u : Fin q,
        |(adaptiveStateLetterCount G x u 0 n : ℝ) -
          (adaptiveStateLetterCount G x u 1 n : ℝ)| / 2 * K u) / (n : ℝ) =
      S n := by
    unfold S
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro u _
    change _ = |frequency (fun t => G.betState x t = u ∧ x t = 0) n -
      frequency (fun t => G.betState x t = u ∧ x t = 1) n| / 2 * K u
    rw [adaptiveState_frequency_eq, abs_div, abs_of_nonneg hnR.le]
    ring
  change Real.log (G.finiteNormalizedCapital (prefixList x n)) / (n : ℝ) ≤
    (∑ u : Fin q,
      |(adaptiveStateLetterCount G x u 0 n : ℝ) -
        (adaptiveStateLetterCount G x u 1 n : ℝ)| / 2 * K u) / (n : ℝ) at hupper
  rw [heq] at hupper
  exact hupper.trans_lt ((le_abs_self (S n)).trans_lt hsmall)

/-- Binary absolute-time state balance characterizes full adaptive
predimension without a lower-density assumption on any state. -/
theorem stateBalance : StateBalanceStatement := by
  intro h hh x
  constructor
  · intro hd q G u
    exact balance_of_dimensionNormal hh x hd G u
  · intro hbal
    apply le_antisymm (adim_le_one (by decide : 2 ≤ 2) hh {x})
    apply le_of_not_gt
    intro hlt
    have hne : (adaptiveSuccessParameters h ({x} : Set (ℕ → Fin 2))).Nonempty :=
      ⟨2, adaptiveParameters_above_one (by decide : 2 ≤ 2) hh {x}
        (by norm_num : (1 : ℝ) < 2)⟩
    change sInf (adaptiveSuccessParameters h ({x} : Set (ℕ → Fin 2))) < 1 at hlt
    obtain ⟨s, hs, hslt⟩ := exists_lt_of_csInf_lt hne hlt
    rcases hs with ⟨_, _, q, _, G, C, hC, hwin⟩
    obtain ⟨t, hst, ht⟩ := exists_between hslt
    obtain ⟨F, hpos, hgain⟩ :=
      exists_positiveSelectionCapital (by decide : 2 ≤ 2) G x C s t hC hst
        (hwin x (by simp))
    have hp (u : Fin q) (a : Fin 2) : 0 < F.factor u a := by
      unfold AdaptiveMultiheadGambler.factor
      exact mul_pos (by norm_num) (by exact_mod_cast hpos u a)
    let c : ℝ := (1 - t) * Real.log 2
    have hc : 0 < c := mul_pos (sub_pos.mpr ht) (Real.log_pos (by norm_num))
    obtain ⟨N, hN⟩ := eventually_atTop.1
      (balance_logRate_of_balance x hbal F hp c hc)
    obtain ⟨n, hn, hraw⟩ := hgain (max N 1)
    have hnR : (0 : ℝ) < n := by
      exact_mod_cast (zero_lt_one.trans_le ((le_max_right N 1).trans hn))
    have hlog := Real.log_le_log
      (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) ((1 - t) * (n : ℝ))) hraw
    rw [Real.log_rpow (by norm_num : (0 : ℝ) < 2)] at hlog
    have hlow : c ≤ Real.log (F.finiteNormalizedCapital (prefixList x n)) / (n : ℝ) := by
      apply (le_div_iff₀ hnR).2
      calc
        c * (n : ℝ) = ((1 - t) * (n : ℝ)) * Real.log 2 := by dsimp [c]; ring
        _ ≤ _ := hlog
    exact (not_lt_of_ge hlow) (hN n ((le_max_left N 1).trans hn))

end Agafonov.Algthermo
