module
public import Agafonov.OneStateRate
public import Mathlib.Data.Nat.Sqrt
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
@[expose] public section

/-! A concrete counterexample to the fixed-rate ratio assertion in the proof on
Schnorr–Stimm (1972), p.354. The exponential-winning theorem is unaffected. -/
namespace Agafonov.SchnorrStimmRatioCounterexample
open Filter Topology
open scoped BigOperators
noncomputable section

def ones (n : ℕ) : ℕ := n - n / 4 + Nat.sqrt (n / 4)

theorem ones_zero : ones 0 = 0 := by simp [ones]

theorem ones_step (n : ℕ) : ones (n + 1) = ones n ∨ ones (n + 1) = ones n + 1 := by
  have hn := Nat.div_le_self n 4
  have hn' := Nat.div_le_self (n+1) 4
  have hd : n / 4 ≤ (n+1)/4 := Nat.div_le_div_right (by omega)
  have hu : (n+1)/4 ≤ n/4+1 := by omega
  rcases (show (n+1)/4 = n/4 ∨ (n+1)/4 = n/4+1 by omega) with h | h
  · right; simp only [ones, h]; omega
  · have hs := Nat.sqrt_le_sqrt (show n/4 ≤ n/4+1 by omega)
    have ht := Nat.sqrt_succ_le_succ_sqrt (n/4)
    simp only [Nat.succ_eq_add_one] at ht
    simp only [ones, h]
    omega

def input (n : ℕ) : Fin 2 := if ones (n+1) = ones n + 1 then 1 else 0

theorem ones_eq_sum (n : ℕ) :
    (∑ i ∈ Finset.range n, if input i = 1 then 1 else 0) = ones n := by
  induction n with
  | zero => simp [ones]
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    rcases ones_step n with h | h
    · simp [input, h]
    · simp [input, h]

theorem ones_square_block (m : ℕ) : ones (4*m^2) = 3*m^2+m := by
  simp [ones, Nat.sqrt_eq']
  omega

def gambler : PositiveGambler (Fin 2) Unit where
  step _ _ := ()
  start := ()
  factor _ a := if a = 1 then 3/2 else 1/2
  factor_pos _ a := by split <;> norm_num
  fair _ := by norm_num [Fin.sum_univ_two]

/-- Actual capital along the single fixed binary input. -/
theorem log_capital (n : ℕ) :
    Real.log (gambler.capital () (prefixList input n)) =
      (ones n : ℝ) * Real.log 3 - n * Real.log 2 := by
  rw [gambler.unit_log_capital_prefix]
  have h (i : ℕ) : Real.log (gambler.capital () (prefixList (fun j => input (i+j)) 1)) =
      (if input i = 1 then (1 : ℝ) else 0) * Real.log 3 - Real.log 2 := by
    simp only [prefixList, List.ofFn_succ, List.ofFn_zero, Fin.val_zero, Nat.add_zero,
      PositiveGambler.capital, gambler, mul_one]
    split_ifs <;> norm_num [Real.log_div]
  simp_rw [h]
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul]
  have hc : (∑ i ∈ Finset.range n, if input i = 1 then (1 : ℝ) else 0) = ones n := by
    exact_mod_cast ones_eq_sum n
  rw [hc]
  simp

/-- All cutoffs, not merely block endpoints, have limiting one-symbol frequency 3/4. -/
theorem ones_frequency : Tendsto (fun n : ℕ => (ones n : ℝ) / n) atTop (𝓝 (3/4)) := by
  have hrem : Tendsto (fun n : ℕ => ((n % 4 : ℕ) : ℝ) / n) atTop (𝓝 0) := by
    apply squeeze_zero (fun n => by positivity) (fun n => ?_)
      (tendsto_const_div_atTop_nhds_zero_nat (3 : ℝ))
    exact div_le_div_of_nonneg_right (by exact_mod_cast (show n % 4 ≤ 3 by omega))
      (Nat.cast_nonneg n)
  have hq : Tendsto (fun n : ℕ => (n / 4 : ℕ) / (n : ℝ)) atTop (𝓝 (1/4)) := by
    have h := ((tendsto_const_nhds (x := (1 : ℝ))).sub hrem).div_const (4 : ℝ)
    have heq : (fun n : ℕ => (1 - ((n % 4 : ℕ) : ℝ) / n) / 4) =ᶠ[atTop]
        (fun n : ℕ => (n / 4 : ℕ) / (n : ℝ)) := by
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
      have hh : ((n % 4 : ℕ) : ℝ) + 4 * (n / 4 : ℕ) = n := by
        exact_mod_cast Nat.mod_add_div n 4
      field_simp
      linarith
    simpa using h.congr' heq
  have hsqs : Tendsto (fun n : ℕ => ((Nat.sqrt (n/4) : ℝ) / n)^2) atTop (𝓝 0) := by
    apply squeeze_zero (fun n => sq_nonneg _) (fun n => ?_)
      (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ))
    by_cases hn : n = 0
    · subst n; simp
    have hnR : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hsq : (Nat.sqrt (n/4) : ℝ)^2 ≤ n := by
      exact_mod_cast (Nat.sqrt_le' (n/4)).trans (Nat.div_le_self n 4)
    rw [div_pow]
    apply (div_le_iff₀ (sq_pos_of_pos hnR)).2
    have heq : (1 : ℝ) / n * (n : ℝ)^2 = n := by field_simp
    rw [heq]
    exact hsq
  have hs : Tendsto (fun n : ℕ => (Nat.sqrt (n/4) : ℝ) / n) atTop (𝓝 0) := by
    have h := Real.continuous_sqrt.continuousAt.tendsto.comp hsqs
    have ha (n : ℕ) : |(Nat.sqrt (n/4) : ℝ) / n| = (Nat.sqrt (n/4) : ℝ) / n :=
      abs_of_nonneg (by positivity)
    simpa only [Function.comp_def, Real.sqrt_sq_eq_abs, ha, Real.sqrt_zero] using h
  have h := ((tendsto_const_nhds (x := (1 : ℝ))).sub hq).add hs
  have heq : (fun n : ℕ => 1 - (n/4 : ℕ) / (n : ℝ) + (Nat.sqrt (n/4) : ℝ) / n) =ᶠ[atTop]
      (fun n : ℕ => (ones n : ℝ) / n) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    simp only [ones, Nat.cast_add, Nat.cast_sub (Nat.div_le_self n 4)]
    field_simp
  convert h.congr' heq using 1; norm_num

/-- The exact rate in the p=2, u=empty, delta=1/4, alpha=1/2 instance on p.354. -/
def sourceRate : ℝ := Real.exp ((3/4 : ℝ) * Real.log 3 - Real.log 2)

theorem sourceRate_eq_printed : sourceRate =
    (3/2 : ℝ) ^ (3/4 : ℝ) * (1/2 : ℝ) ^ (1/4 : ℝ) := by
  rw [Real.rpow_def_of_pos (by norm_num), Real.rpow_def_of_pos (by norm_num),
    ← Real.exp_add]
  unfold sourceRate
  congr 1
  norm_num [Real.log_div]
  ring

theorem sourceRate_pos : 0 < sourceRate := Real.exp_pos _

theorem sourceRate_four : sourceRate ^ 4 = (27/16 : ℝ) := by
  unfold sourceRate
  rw [← Real.exp_nat_mul]
  norm_num only [Nat.cast_ofNat]
  have h : (4 : ℝ) * (3/4 * Real.log 3 - Real.log 2) =
      3 * Real.log 3 - 4 * Real.log 2 := by ring
  rw [h, Real.exp_sub]
  rw [show (3 : ℝ) = (3 : ℕ) by norm_num, Real.exp_nat_mul,
    show (4 : ℝ) = (4 : ℕ) by norm_num, Real.exp_nat_mul]
  norm_num [Real.exp_log]

theorem sourceRate_one_lt : 1 < sourceRate := by
  have hp := sourceRate_pos
  have hf := sourceRate_four
  by_contra h
  have hle : sourceRate ≤ 1 := le_of_not_gt h
  have := pow_le_pow_left₀ (le_of_lt hp) hle 4
  norm_num at this
  linarith

def ratio (n : ℕ) : ℝ := gambler.capital () (prefixList input n) / sourceRate ^ n

theorem log_ratio (n : ℕ) : Real.log (ratio n) =
    ((ones n : ℝ) - (3/4 : ℝ) * n) * Real.log 3 := by
  unfold ratio
  rw [Real.log_div (ne_of_gt (gambler.capital_pos () _))
    (ne_of_gt (pow_pos sourceRate_pos n)), log_capital, Real.log_pow]
  simp only [sourceRate, Real.log_exp]
  ring

/-- The normalized capital equals 3^m at actual input length 4m². -/
theorem ratio_square_block (m : ℕ) : ratio (4*m^2) = (3 : ℝ)^m := by
  have h := log_ratio (4*m^2)
  rw [ones_square_block] at h
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at h
  have hh : Real.log (ratio (4*m^2)) = (m : ℝ) * Real.log 3 := by nlinarith [h]
  have hp : 0 < ratio (4*m^2) :=
    div_pos (gambler.capital_pos () _) (pow_pos sourceRate_pos _)
  rw [← Real.exp_log hp, hh, Real.exp_nat_mul, Real.exp_log (by norm_num)]

/-- In particular the printed normalized ratio has no finite limsup equal to one. -/
theorem ratio_subsequence_unbounded : Tendsto (fun m : ℕ => ratio (4*m^2)) atTop atTop := by
  simp_rw [ratio_square_block]
  exact tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 3)

/-- The valid normalized-log conclusion holds for this same actual gambler and input. -/
theorem normalized_log_capital :
    Tendsto (fun n : ℕ => Real.log (gambler.capital () (prefixList input n)) / n)
      atTop (𝓝 (Real.log sourceRate)) := by
  have h := (ones_frequency.mul_const (Real.log 3)).sub_const (Real.log 2)
  have heq : (fun n : ℕ => (ones n : ℝ) / n * Real.log 3 - Real.log 2) =ᶠ[atTop]
      (fun n : ℕ => Real.log (gambler.capital () (prefixList input n)) / n) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    rw [log_capital]
    field_simp
  simpa only [sourceRate, Real.log_exp] using h.congr' heq

/-- A finite-limsup-one assertion would imply an eventual finite upper bound;
this actual normalized capital violates every such bound. -/
theorem ratio_arbitrarily_large (B : ℝ) (N : ℕ) :
    ∃ n : ℕ, N ≤ n ∧ B < ratio n := by
  obtain ⟨M, hM⟩ := eventually_atTop.mp (ratio_subsequence_unbounded.eventually
    (eventually_ge_atTop (B+1)))
  let m := max M (N+1)
  have hmM : M ≤ m := le_max_left _ _
  have hmN : N+1 ≤ m := le_max_right _ _
  refine ⟨4*m^2, by nlinarith, ?_⟩
  have h := hM m hmM
  linarith

/-- The correct exponential-winning conclusion holds along arbitrarily late prefixes. -/
theorem exponential_wins (N : ℕ) : ∃ n : ℕ, N ≤ n ∧
    sourceRate ^ n < gambler.capital () (prefixList input n) := by
  obtain ⟨n, hn, hr⟩ := ratio_arbitrarily_large 1 N
  refine ⟨n, hn, ?_⟩
  simpa only [one_mul] using (lt_div_iff₀ (pow_pos sourceRate_pos n)).mp hr

/-- The source's one-symbol occurrence frequency is the same concrete count. -/
theorem blockCount_one (n : ℕ) : blockCount input [1] n = ones n := by
  induction n with
  | zero => simp [blockCount, ones]
  | succ n ih =>
    have h : blockCount input [1] (n+1) = blockCount input [1] n +
        (if input n = 1 then 1 else 0) := by
      simp [blockCount, List.range_succ, List.countP_append, prefixList]
    rw [h, ih]
    rcases ones_step n with h | h <;> simp [input, h]

theorem input_not_normal : ¬ IsNormal input := by
  intro hx
  have h := hx.blockFrequency_tendsto (by decide : 0 < 2) [1]
  simp only [blockCount_one, List.length_singleton, pow_one] at h
  have heq := tendsto_nhds_unique ones_frequency h
  norm_num at heq

end
end Agafonov.SchnorrStimmRatioCounterexample
