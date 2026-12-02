import Agafonov.Wall1949.WallDeBruijnStream
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Growth estimates for concatenated de Bruijn periods

The corrected concatenation criterion in Wall, *Normal numbers* (1949),
Section 5. The analytic limits below discharge the finite-budget
hypothesis in the de Bruijn stream construction.
-/

namespace Agafonov.Wall1949

open Filter Topology
open scoped BigOperators

private theorem wallGrowth_pow_pos (m : ℕ) :
    (0 : ℝ) < (2 : ℝ) ^ m := pow_pos (by norm_num) _

private theorem wallGrowth_error_nonneg (m k : ℕ) :
    0 ≤ wallConcatCycleError m k := by
  unfold wallConcatCycleError
  split_ifs <;> positivity

private theorem wallGrowth_polynomial_geometric_tendsto (d : ℕ) :
    Tendsto (fun m : ℕ => (m : ℝ) ^ d / (2 : ℝ) ^ m)
      atTop (𝓝 (0 : ℝ)) := by
  have hs : Summable
      (fun m : ℕ => (m : ℝ) ^ d * (1 / 2 : ℝ) ^ m) :=
    summable_pow_mul_geometric_of_norm_lt_one d (by norm_num)
  have ht := hs.tendsto_atTop_zero
  simpa only [one_div, one_mul, inv_pow, div_eq_mul_inv] using ht

private theorem wallGrowth_cycle_sqrt_tendsto (k : ℕ) :
    Tendsto
      (fun m : ℕ =>
        Real.sqrt (((2 * k - 1 : ℕ) : ℝ) /
          ((m - k + 1 : ℕ) : ℝ)))
      atTop (𝓝 (0 : ℝ)) := by
  have hden : Tendsto (fun m : ℕ => m - k + 1) atTop atTop := by
    apply tendsto_atTop.2
    intro B
    filter_upwards [eventually_ge_atTop (B + k)] with m hm
    omega
  have hdenR :
      Tendsto (fun m : ℕ => ((m - k + 1 : ℕ) : ℝ))
        atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hden
  have hquot :
      Tendsto
        (fun m : ℕ => ((2 * k - 1 : ℕ) : ℝ) /
          ((m - k + 1 : ℕ) : ℝ))
        atTop (𝓝 (0 : ℝ)) :=
    tendsto_const_nhds.div_atTop hdenR
  simpa using hquot.sqrt

/-- For each fixed word length the square-root discrepancy of a
de Bruijn period is negligible relative to the period length.
Wall (1949), Section 5, corrected concatenation estimate W9-K. -/
theorem wallConcatCycleError_ratio_tendsto (k : ℕ) :
    Tendsto
      (fun m : ℕ =>
        wallConcatCycleError m k / (2 : ℝ) ^ m)
      atTop (𝓝 (0 : ℝ)) := by
  have hroot := wallGrowth_cycle_sqrt_tendsto k
  have hpoly := wallGrowth_polynomial_geometric_tendsto 1
  have hsmall :
      Tendsto
        (fun m : ℕ =>
          Real.sqrt (((2 * k - 1 : ℕ) : ℝ) /
              ((m - k + 1 : ℕ) : ℝ)) +
            ((m : ℝ) / (2 * (2 : ℝ) ^ m)))
        atTop (𝓝 (0 : ℝ)) := by
    have htail :
        Tendsto (fun m : ℕ =>
            (m : ℝ) / (2 * (2 : ℝ) ^ m))
          atTop (𝓝 (0 : ℝ)) := by
      have h : Tendsto (fun m : ℕ =>
          ((m : ℝ) ^ 1 / (2 : ℝ) ^ m) / 2)
          atTop (𝓝 (0 : ℝ)) := by
        simpa using hpoly.div_const (2 : ℝ)
      simpa only [pow_one, div_div, mul_comm] using h
    simpa only [zero_add] using hroot.add htail
  apply squeeze_zero'
    (Filter.Eventually.of_forall (fun m =>
      div_nonneg (wallGrowth_error_nonneg m k)
        (wallGrowth_pow_pos m).le))
    ?_ hsmall
  filter_upwards [eventually_ge_atTop k] with m hm
  have hp : (0 : ℝ) < (2 : ℝ) ^ m :=
    wallGrowth_pow_pos m
  have hsub : ((m - k : ℕ) : ℝ) ≤ (m : ℝ) := by
    exact_mod_cast Nat.sub_le m k
  have hbound :
      ((m - k : ℕ) : ℝ) / (2 * (2 : ℝ) ^ m) ≤
        (m : ℝ) / (2 * (2 : ℝ) ^ m) :=
    div_le_div_of_nonneg_right hsub (by positivity)
  change
    (if k ≤ m then
      (((2 ^ m : ℕ) : ℝ) *
        Real.sqrt (((2 * k - 1 : ℕ) : ℝ) /
          ((m - k + 1 : ℕ) : ℝ)) +
        ((m - k : ℕ) : ℝ) / 2)
      else ((2 ^ m : ℕ) : ℝ)) /
      (2 : ℝ) ^ m ≤ _
  rw [if_pos hm, Nat.cast_pow]
  calc
    (((2 : ℝ) ^ m *
        Real.sqrt (((2 * k - 1 : ℕ) : ℝ) /
          ((m - k + 1 : ℕ) : ℝ)) +
        ((m - k : ℕ) : ℝ) / 2) /
        (2 : ℝ) ^ m) =
      Real.sqrt (((2 * k - 1 : ℕ) : ℝ) /
          ((m - k + 1 : ℕ) : ℝ)) +
        ((m - k : ℕ) : ℝ) / (2 * (2 : ℝ) ^ m) := by
          field_simp [hp.ne']
    _ ≤ Real.sqrt (((2 * k - 1 : ℕ) : ℝ) /
          ((m - k + 1 : ℕ) : ℝ)) +
        (m : ℝ) / (2 * (2 : ℝ) ^ m) :=
      add_le_add le_rfl hbound



private theorem wallGrowth_start_ge_index (n : ℕ → ℕ) (i : ℕ) :
    i ≤ wallBlockStart n i := by
  induction i with
  | zero => simp [wallBlockStart]
  | succ i ih =>
      rw [wallBlockStart_succ]
      have hp : 0 < 2 ^ n i :=
        pow_pos (by norm_num : (0 : ℕ) < 2) _
      omega

private theorem wallGrowth_start_ge_last (n : ℕ → ℕ) (i : ℕ) :
    2 ^ n i ≤ wallBlockStart n (i + 1) := by
  rw [wallBlockStart_succ]
  omega

private theorem wallGrowth_start_ge_exp (n : ℕ → ℕ)
    (horder : ∀ j, j ≤ n j) (i : ℕ) (hi : 0 < i) :
    2 ^ (i - 1) ≤ wallBlockStart n i := by
  have hpred : i - 1 + 1 = i := by omega
  have hp : 2 ^ n (i - 1) ≤ wallBlockStart n i := by
    have h := wallGrowth_start_ge_last n (i - 1)
    rw [hpred] at h
    exact h
  have he : 2 ^ (i - 1) ≤ 2 ^ n (i - 1) := by
    exact pow_le_pow_right₀ (by norm_num : (1 : ℕ) ≤ 2)
      (horder (i - 1))
  exact he.trans hp

/-- The total error of all completed cycles is negligible compared
with their cumulative length. This is weighted Cesaro summation of
the single-cycle error ratio; only divergence of orders is used, with
no lower bound on the initial order
is needed. Wall (1949), Section 5, corrected W9-K. -/
theorem wallConcat_completed_small
    (n : ℕ → ℕ) (hn : Tendsto n atTop atTop)
    (k : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ i : ℕ in atTop,
      (∑ j ∈ Finset.range i, wallConcatCycleError (n j) k) ≤
        ε * (wallBlockStart n i : ℝ) := by
  let δ : ℝ := ε / 2
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hratio :
      Tendsto
        (fun j : ℕ =>
          wallConcatCycleError (n j) k / (2 : ℝ) ^ n j)
        atTop (𝓝 (0 : ℝ)) :=
    (wallConcatCycleError_ratio_tendsto k).comp hn
  obtain ⟨J, hJ⟩ := eventually_atTop.mp
    (hratio.eventually (eventually_le_nhds hδ))
  have htail (j : ℕ) (hj : J ≤ j) :
      wallConcatCycleError (n j) k ≤
        δ * (2 : ℝ) ^ n j :=
    (div_le_iff₀ (wallGrowth_pow_pos (n j))).mp (hJ j hj)
  let C : ℝ := ∑ j ∈ Finset.range J, wallConcatCycleError (n j) k
  obtain ⟨K, hK⟩ : ∃ K : ℕ, C / δ < K :=
    exists_nat_gt (C / δ)
  have hC : C ≤ δ * (K : ℝ) := by
    calc
      C ≤ (K : ℝ) * δ := (div_le_iff₀ hδ).mp hK.le
      _ = δ * (K : ℝ) := mul_comm _ _
  refine eventually_atTop.mpr ⟨max J K, ?_⟩
  intro i hi
  have hJi : J ≤ i := (le_max_left J K).trans hi
  have hKi : K ≤ i := (le_max_right J K).trans hi
  have hCsmall : C ≤ δ * (wallBlockStart n i : ℝ) := by
    calc
      C ≤ δ * (K : ℝ) := hC
      _ ≤ δ * (i : ℝ) :=
        mul_le_mul_of_nonneg_left (by exact_mod_cast hKi) hδ.le
      _ ≤ δ * (wallBlockStart n i : ℝ) :=
        mul_le_mul_of_nonneg_left
          (by exact_mod_cast wallGrowth_start_ge_index n i) hδ.le
  have htailSum :
      (∑ j ∈ Finset.Ico J i, wallConcatCycleError (n j) k) ≤
        δ * (∑ j ∈ Finset.Ico J i, (2 : ℝ) ^ n j) := by
    calc
      (∑ j ∈ Finset.Ico J i, wallConcatCycleError (n j) k) ≤
          ∑ j ∈ Finset.Ico J i, δ * (2 : ℝ) ^ n j := by
        apply Finset.sum_le_sum
        intro j hj
        exact htail j (Finset.mem_Ico.mp hj).1
      _ = δ * (∑ j ∈ Finset.Ico J i, (2 : ℝ) ^ n j) := by
        rw [Finset.mul_sum]
  have hparts :
      (wallBlockStart n i : ℝ) =
        (∑ j ∈ Finset.range J, (2 : ℝ) ^ n j) +
          (∑ j ∈ Finset.Ico J i, (2 : ℝ) ^ n j) := by
    change ((∑ j ∈ Finset.range i, 2 ^ n j : ℕ) : ℝ) = _
    rw [Nat.cast_sum]
    simp only [Nat.cast_pow, Nat.cast_ofNat]
    exact (Finset.sum_range_add_sum_Ico _ hJi).symm
  have htailLe :
      δ * (∑ j ∈ Finset.Ico J i, (2 : ℝ) ^ n j) ≤
        δ * (wallBlockStart n i : ℝ) := by
    apply mul_le_mul_of_nonneg_left _ hδ.le
    rw [hparts]
    have hnonneg :
        0 ≤ (∑ j ∈ Finset.range J, (2 : ℝ) ^ n j) :=
      Finset.sum_nonneg (fun j _ => (wallGrowth_pow_pos (n j)).le)
    linarith
  have hsumEq :
      (∑ j ∈ Finset.range i, wallConcatCycleError (n j) k) =
        C + (∑ j ∈ Finset.Ico J i, wallConcatCycleError (n j) k) := by
    dsimp [C]
    exact (Finset.sum_range_add_sum_Ico _ hJi).symm
  calc
    (∑ j ∈ Finset.range i, wallConcatCycleError (n j) k) =
        C + ∑ j ∈ Finset.Ico J i, wallConcatCycleError (n j) k := hsumEq
    _ ≤ C + δ * (∑ j ∈ Finset.Ico J i, (2 : ℝ) ^ n j) :=
      add_le_add le_rfl htailSum
    _ ≤ δ * (wallBlockStart n i : ℝ) +
        δ * (wallBlockStart n i : ℝ) :=
      add_le_add hCsmall htailLe
    _ = ε * (wallBlockStart n i : ℝ) := by
      dsimp [δ]
      ring

private theorem wallGrowth_seam_ratio_tendsto
    (n : ℕ → ℕ) (horder : ∀ j, j ≤ n j) (k : ℕ) :
    Tendsto
      (fun i : ℕ =>
        (k * (i + 1) : ℕ) / (wallBlockStart n i : ℝ))
      atTop (𝓝 (0 : ℝ)) := by
  have hmajor :
      Tendsto (fun i : ℕ =>
        (2 * (k : ℝ)) *
          (((i : ℝ) + 1) / (2 : ℝ) ^ i))
        atTop (𝓝 (0 : ℝ)) := by
    have ht :
        Tendsto (fun i : ℕ =>
          ((i : ℝ) + 1) / (2 : ℝ) ^ i)
          atTop (𝓝 (0 : ℝ)) := by
      have ha := wallGrowth_polynomial_geometric_tendsto 1
      have hb : Tendsto (fun i : ℕ =>
          (1 : ℝ) / (2 : ℝ) ^ i)
          atTop (𝓝 (0 : ℝ)) := by
        have h := tendsto_pow_atTop_nhds_zero_of_lt_one
          (by norm_num : (0 : ℝ) ≤ 1 / 2)
          (by norm_num : (1 / 2 : ℝ) < 1)
        simpa only [one_div, inv_pow] using h
      simpa only [pow_one, add_div, zero_add] using ha.add hb
    simpa using ht.const_mul (2 * (k : ℝ))
  apply squeeze_zero'
    (Filter.Eventually.of_forall (fun i =>
      div_nonneg (Nat.cast_nonneg _)
        (Nat.cast_nonneg _)))
    ?_ hmajor
  filter_upwards [eventually_ge_atTop 1] with i hi
  have hS : (0 : ℝ) < (wallBlockStart n i : ℝ) := by
    have h := wallGrowth_start_ge_index n i
    have hpos : 0 < i := by omega
    exact_mod_cast lt_of_lt_of_le hpos h
  have hP : (0 : ℝ) < (2 : ℝ) ^ i :=
    wallGrowth_pow_pos i
  have hpowNat := wallGrowth_start_ge_exp n horder i hi
  have hpowR : (2 : ℝ) ^ i ≤
      2 * (wallBlockStart n i : ℝ) := by
    have hpow : (2 : ℝ) ^ (i - 1) ≤
        (wallBlockStart n i : ℝ) := by
      exact_mod_cast hpowNat
    have heq : (2 : ℝ) ^ i =
        2 * (2 : ℝ) ^ (i - 1) := by
      have hiEq : i - 1 + 1 = i := by omega
      have hp := pow_succ (2 : ℝ) (i - 1)
      rw [hiEq] at hp
      calc
        (2 : ℝ) ^ i = (2 : ℝ) ^ (i - 1) * 2 := hp
        _ = 2 * (2 : ℝ) ^ (i - 1) := by ring
    rw [heq]
    exact mul_le_mul_of_nonneg_left hpow (by norm_num)
  have hbound :
      ((k * (i + 1) : ℕ) : ℝ) /
          (wallBlockStart n i : ℝ) ≤
        (2 * (k : ℝ)) *
          (((i : ℝ) + 1) / (2 : ℝ) ^ i) := by
    have hki : (0 : ℝ) ≤
        (k : ℝ) * ((i : ℝ) + 1) := by positivity
    calc
      ((k * (i + 1) : ℕ) : ℝ) /
          (wallBlockStart n i : ℝ) =
        ((k : ℝ) * ((i : ℝ) + 1)) /
          (wallBlockStart n i : ℝ) := by push_cast; ring
      _ ≤ ((2 * (k : ℝ)) * ((i : ℝ) + 1)) /
          (2 : ℝ) ^ i := by
        apply (div_le_div_iff₀ hS hP).2
        nlinarith [mul_le_mul_of_nonneg_left hpowR hki]
      _ = (2 * (k : ℝ)) *
          (((i : ℝ) + 1) / (2 : ℝ) ^ i) := by ring
  exact hbound

/-- Boundary seams contribute only o(S_i) when the order of block
i is at least i; strict increase is not required.
Wall (1949), Section 5, corrected W9-K. -/
theorem wallConcat_seam_small
    (n : ℕ → ℕ) (horder : ∀ j, j ≤ n j)
    (k : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ i : ℕ in atTop,
      ((k * (i + 1) : ℕ) : ℝ) ≤
        ε * (wallBlockStart n i : ℝ) := by
  have hlim := wallGrowth_seam_ratio_tendsto n horder k
  filter_upwards
    [hlim.eventually (eventually_le_nhds hε),
      eventually_ge_atTop 1] with i hbound hi
  have hS : (0 : ℝ) < (wallBlockStart n i : ℝ) := by
    have h := wallGrowth_start_ge_index n i
    have hpos : 0 < i := by omega
    exact_mod_cast lt_of_lt_of_le hpos h
  exact (div_le_iff₀ hS).mp hbound



private theorem wallGrowth_exp_ge_square_eventually :
    ∀ᶠ m : ℕ in atTop,
      (m : ℝ) ^ 2 ≤ (2 : ℝ) ^ m := by
  have h :=
    wallGrowth_polynomial_geometric_tendsto 2
  filter_upwards
    [h.eventually (eventually_le_nhds (by norm_num : (0 : ℝ) < 1))]
    with m hm
  simpa only [one_mul] using
    (div_le_iff₀ (wallGrowth_pow_pos m)).mp hm

private theorem wallGrowth_scaled_cycle_bound
    (m k : ℕ) (hk : 1 ≤ k) (hm : 2 * k ≤ m)
    (hpow : (m : ℝ) ^ 2 ≤ (2 : ℝ) ^ m) :
    wallConcatCycleError m k * Real.sqrt (m : ℝ) ≤
      (2 * (k : ℝ) + 1) * (2 : ℝ) ^ m := by
  have hkm : k ≤ m := by omega
  have hmPos : (1 : ℝ) ≤ m := by
    exact_mod_cast (by omega : 1 ≤ m)
  have hkPos : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have htwo : (2 : ℝ) * k ≤ m := by exact_mod_cast hm
  have hnum :
      ((2 * k - 1 : ℕ) : ℝ) = 2 * (k : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ 2 * k)]
    push_cast
    ring
  have hden :
      ((m - k + 1 : ℕ) : ℝ) = (m : ℝ) - k + 1 := by
    simp only [Nat.cast_add, Nat.cast_sub hkm, Nat.cast_one]
  have hdPos : (0 : ℝ) < ((m - k + 1 : ℕ) : ℝ) := by
    positivity
  have hfrac :
      (m : ℝ) *
          (((2 * k - 1 : ℕ) : ℝ) /
            ((m - k + 1 : ℕ) : ℝ)) ≤
        (2 * (k : ℝ)) ^ 2 := by
    have hd : (m : ℝ) ≤ 2 * ((m - k + 1 : ℕ) : ℝ) := by
      rw [hden]
      nlinarith
    have hdiv :
        (m : ℝ) / ((m - k + 1 : ℕ) : ℝ) ≤ 2 :=
      (div_le_iff₀ hdPos).2 hd
    have hnumNonneg :
        0 ≤ ((2 * k - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    have hmul := mul_le_mul_of_nonneg_right hdiv hnumNonneg
    have hlast :
        2 * ((2 * k - 1 : ℕ) : ℝ) ≤ (2 * (k : ℝ)) ^ 2 := by
      rw [hnum]
      have hkp : 0 ≤ (k : ℝ) - 1 := by linarith
      nlinarith [mul_nonneg (by positivity : 0 ≤ (k : ℝ)) hkp]
    calc
      (m : ℝ) * (((2 * k - 1 : ℕ) : ℝ) /
          ((m - k + 1 : ℕ) : ℝ)) =
          ((m : ℝ) / ((m - k + 1 : ℕ) : ℝ)) *
            ((2 * k - 1 : ℕ) : ℝ) := by ring
      _ ≤ 2 * ((2 * k - 1 : ℕ) : ℝ) := hmul
      _ ≤ (2 * (k : ℝ)) ^ 2 := hlast
  have hroot :
      Real.sqrt (((2 * k - 1 : ℕ) : ℝ) /
          ((m - k + 1 : ℕ) : ℝ)) *
          Real.sqrt (m : ℝ) ≤ 2 * (k : ℝ) := by
    have h := Real.sqrt_le_sqrt hfrac
    rw [Real.sqrt_mul (Nat.cast_nonneg m)] at h
    rw [Real.sqrt_sq (by positivity : 0 ≤ 2 * (k : ℝ))] at h
    nlinarith
  have hrootLe : Real.sqrt (m : ℝ) ≤ (m : ℝ) := by
    apply (Real.sqrt_le_iff).2
    constructor
    · exact Nat.cast_nonneg _
    · nlinarith [mul_nonneg
        (show (0 : ℝ) ≤ (m : ℝ) by positivity)
        (show (0 : ℝ) ≤ (m : ℝ) - 1 by linarith)]
  have htail :
      (((m - k : ℕ) : ℝ) / 2) * Real.sqrt (m : ℝ) ≤
        (2 : ℝ) ^ m := by
    calc
      (((m - k : ℕ) : ℝ) / 2) * Real.sqrt (m : ℝ) ≤
          (m : ℝ) * Real.sqrt (m : ℝ) := by
        apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
        have hsub : ((m - k : ℕ) : ℝ) ≤ (m : ℝ) := by
          exact_mod_cast Nat.sub_le m k
        linarith
      _ ≤ (m : ℝ) * (m : ℝ) :=
        mul_le_mul_of_nonneg_left hrootLe (Nat.cast_nonneg _)
      _ = (m : ℝ) ^ 2 := by ring
      _ ≤ (2 : ℝ) ^ m := hpow
  have hA : 0 ≤ (2 : ℝ) ^ m := (wallGrowth_pow_pos m).le
  change
    (if k ≤ m then
      ((2 ^ m : ℕ) : ℝ) *
        Real.sqrt (((2 * k - 1 : ℕ) : ℝ) /
          ((m - k + 1 : ℕ) : ℝ)) +
        ((m - k : ℕ) : ℝ) / 2
    else ((2 ^ m : ℕ) : ℝ)) * Real.sqrt (m : ℝ) ≤ _
  rw [if_pos hkm, Nat.cast_pow]
  calc
    ((2 : ℝ) ^ m *
      Real.sqrt (((2 * k - 1 : ℕ) : ℝ) /
        ((m - k + 1 : ℕ) : ℝ)) +
      ((m - k : ℕ) : ℝ) / 2) * Real.sqrt (m : ℝ) =
      (2 : ℝ) ^ m *
        (Real.sqrt (((2 * k - 1 : ℕ) : ℝ) /
          ((m - k + 1 : ℕ) : ℝ)) * Real.sqrt (m : ℝ)) +
        (((m - k : ℕ) : ℝ) / 2) * Real.sqrt (m : ℝ) := by
          ring
    _ ≤ (2 : ℝ) ^ m * (2 * (k : ℝ)) + (2 : ℝ) ^ m :=
      add_le_add
        (mul_le_mul_of_nonneg_left hroot hA) htail
    _ = (2 * (k : ℝ) + 1) * (2 : ℝ) ^ m := by ring

private theorem wallGrowth_hypothesis_shift
    (n : ℕ → ℕ)
    (hgrowth : ∀ ε : ℝ, 0 < ε →
      ∀ᶠ i : ℕ in atTop,
        (2 : ℝ) ^ n (i + 1) ≤
          ε * Real.sqrt (n (i + 1) : ℝ) *
            (wallBlockStart n (i + 1) : ℝ))
    (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ i : ℕ in atTop,
      (2 : ℝ) ^ n i ≤
        δ * Real.sqrt (n i : ℝ) *
          (wallBlockStart n i : ℝ) := by
  obtain ⟨J, hJ⟩ := eventually_atTop.mp (hgrowth δ hδ)
  refine eventually_atTop.mpr ⟨J + 1, ?_⟩
  intro i hi
  have heq : i - 1 + 1 = i := by omega
  have h := hJ (i - 1) (by omega)
  simpa only [heq] using h

private theorem wallGrowth_current_small
    (n : ℕ → ℕ) (horder : ∀ j, j ≤ n j)
    (hgrowth : ∀ ε : ℝ, 0 < ε →
      ∀ᶠ i : ℕ in atTop,
        (2 : ℝ) ^ n (i + 1) ≤
          ε * Real.sqrt (n (i + 1) : ℝ) *
            (wallBlockStart n (i + 1) : ℝ))
    (k : ℕ) (hk : 1 ≤ k) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ i : ℕ in atTop,
      wallConcatCycleError (n i) k ≤
        ε * (wallBlockStart n i : ℝ) := by
  let C : ℝ := 2 * (k : ℝ) + 1
  have hC : 0 < C := by dsimp [C]; positivity
  let δ : ℝ := ε / C
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hbound :
      ∀ᶠ i : ℕ in atTop,
        wallConcatCycleError (n i) k *
          Real.sqrt (n i : ℝ) ≤
            C * (2 : ℝ) ^ n i := by
    have hsmall :=
      wallGrowth_exp_ge_square_eventually
    have hcomp := (tendsto_atTop_mono horder tendsto_id).eventually hsmall
    filter_upwards
      [hcomp, eventually_ge_atTop (2 * k)] with i hs hi
    have hge : 2 * k ≤ n i :=
      hi.trans (horder i)
    change wallConcatCycleError (n i) k *
      Real.sqrt (n i : ℝ) ≤
        (2 * (k : ℝ) + 1) * (2 : ℝ) ^ n i
    exact wallGrowth_scaled_cycle_bound (n i) k hk hge hs
  have hlarge :=
    wallGrowth_hypothesis_shift n hgrowth δ hδ
  filter_upwards [hbound, hlarge, eventually_ge_atTop (2 * k)]
    with i herror hpow hi
  have hni : 0 < n i := by
    have hge : 2 * k ≤ n i :=
      hi.trans (horder i)
    omega
  have hroot : 0 < Real.sqrt (n i : ℝ) :=
    Real.sqrt_pos.2 (by exact_mod_cast hni)
  have hAle : (2 : ℝ) ^ n i ≤
      δ * Real.sqrt (n i : ℝ) *
        (wallBlockStart n i : ℝ) := hpow
  calc
    wallConcatCycleError (n i) k ≤
        (C * (2 : ℝ) ^ n i) /
          Real.sqrt (n i : ℝ) :=
      (le_div_iff₀ hroot).2 herror
    _ ≤ (C * (δ * Real.sqrt (n i : ℝ) *
          (wallBlockStart n i : ℝ))) /
          Real.sqrt (n i : ℝ) := by
        apply div_le_div_of_nonneg_right _ hroot.le
        exact mul_le_mul_of_nonneg_left hAle hC.le
    _ = ε * (wallBlockStart n i : ℝ) := by
      dsimp [δ]
      field_simp [hroot.ne', hC.ne']



/-- Slow enough growth makes the completed-cycle, current-cycle,
and inter-block seam discrepancy simultaneously negligible.
Wall (1949), Section 5, corrected concatenation theorem W9-K. -/
theorem wallConcatBudget_eventually_small
    (n : ℕ → ℕ) (horder : ∀ j, j ≤ n j)
    (hgrowth : ∀ ε : ℝ, 0 < ε →
      ∀ᶠ i : ℕ in atTop,
        (2 : ℝ) ^ n (i + 1) ≤
          ε * Real.sqrt (n (i + 1) : ℝ) *
            (wallBlockStart n (i + 1) : ℝ)) :
    ∀ k : ℕ, 1 ≤ k →
      ∀ ε : ℝ, 0 < ε →
        ∀ᶠ i : ℕ in atTop,
          wallConcatBudget n k i ≤
            ε * (wallBlockStart n i : ℝ) := by
  intro k hk ε hε
  let δ : ℝ := ε / 3
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hcompleted := wallConcat_completed_small n
    (tendsto_atTop_mono horder tendsto_id) k δ hδ
  have hcurrent := wallGrowth_current_small n horder hgrowth k hk δ hδ
  have hseam := wallConcat_seam_small n horder k δ hδ
  filter_upwards [hcompleted, hcurrent, hseam]
    with i hcomp hcur hseam
  unfold wallConcatBudget
  calc
    (∑ j ∈ Finset.range i, wallConcatCycleError (n j) k) +
        wallConcatCycleError (n i) k +
        (k : ℝ) * ((i : ℝ) + 1) ≤
      δ * (wallBlockStart n i : ℝ) +
        δ * (wallBlockStart n i : ℝ) +
        δ * (wallBlockStart n i : ℝ) := by
      have hseam' : (k : ℝ) * ((i : ℝ) + 1) ≤ δ * (wallBlockStart n i : ℝ) :=
        (by push_cast; ring : (k : ℝ) * ((i : ℝ) + 1) =
          ((k * (i + 1) : ℕ) : ℝ)).trans_le hseam
      exact add_le_add (add_le_add hcomp hcur) hseam'
    _ = ε * (wallBlockStart n i : ℝ) := by
      dsimp [δ]
      ring

/-- Arbitrarily rooted de Bruijn cycles whose orders satisfy n(i) ≥ i
produce a normal binary stream under the square-root
relative growth condition. Wall (1949), Section 5, corrected W9-K. -/
theorem wallConcatStream_isNormal
    (n : ℕ → ℕ) (horder : ∀ j, j ≤ n j)
    (hgrowth : ∀ ε : ℝ, 0 < ε →
      ∀ᶠ i : ℕ in atTop,
        (2 : ℝ) ^ n (i + 1) ≤
          ε * Real.sqrt (n (i + 1) : ℝ) *
            (wallBlockStart n (i + 1) : ℝ))
    (c : ∀ i, Fin (2 ^ n i) → Fin 2)
    (hc : ∀ i, IsCyclicDeBruijn (n i) (c i)) :
    Agafonov.IsNormal (wallConcatStream n c) :=
  wallConcatStream_isNormal_of_budget n c hc
    (wallConcatBudget_eventually_small n horder hgrowth)

/-- The corrected growth theorem also gives Wall Class II for the
binary real defined by the concatenated stream.
Wall (1949), Section 5, corrected W9-K. -/
theorem wallConcatStream_classII
    (n : ℕ → ℕ) (horder : ∀ j, j ≤ n j)
    (hgrowth : ∀ ε : ℝ, 0 < ε →
      ∀ᶠ i : ℕ in atTop,
        (2 : ℝ) ^ n (i + 1) ≤
          ε * Real.sqrt (n (i + 1) : ℝ) *
            (wallBlockStart n (i + 1) : ℝ))
    (c : ∀ i, Fin (2 ^ n i) → Fin 2)
    (hc : ∀ i, IsCyclicDeBruijn (n i) (c i)) :
    WallClassII 2 (by decide)
      (wallDigitsReal 2 (by decide) (wallConcatStream n c)) :=
  wallConcatStream_classII_of_budget n c hc
    (wallConcatBudget_eventually_small n horder hgrowth)

private theorem wallGrowth_consecutive_start_formula (i : ℕ) :
    wallBlockStart (fun j : ℕ => j + 1) i + 2 = 2 ^ (i + 1) := by
  induction i with
  | zero =>
      simp [wallBlockStart]
  | succ i ih =>
      rw [wallBlockStart_succ]
      rw [pow_succ (2 : ℕ) (i + 1)]
      omega

private theorem wallGrowth_consecutive_growth :
    ∀ ε : ℝ, 0 < ε →
      ∀ᶠ i : ℕ in atTop,
        (2 : ℝ) ^ ((i + 1) + 1) ≤
          ε * Real.sqrt (((i + 1) + 1 : ℕ) : ℝ) *
            (wallBlockStart (fun j : ℕ => j + 1) (i + 1) : ℝ) := by
  intro ε hε
  have hnat : Tendsto (fun i : ℕ => i + 2) atTop atTop := by
    apply tendsto_atTop.2
    intro B
    filter_upwards [eventually_ge_atTop B] with i hi
    omega
  have hroot :
      Tendsto (fun i : ℕ => Real.sqrt ((i + 2 : ℕ) : ℝ))
        atTop atTop :=
    Real.tendsto_sqrt_atTop.comp
      (tendsto_natCast_atTop_atTop.comp hnat)
  have hthreshold :
      ∀ᶠ i : ℕ in atTop,
        2 ≤ ε * Real.sqrt ((i + 2 : ℕ) : ℝ) := by
    filter_upwards
      [hroot.eventually (eventually_ge_atTop (2 / ε))]
      with i hi
    simpa only [mul_comm] using (div_le_iff₀ hε).mp hi
  filter_upwards [hthreshold] with i hi
  have hstart :
      (2 : ℝ) ^ (i + 1) ≤
        (wallBlockStart (fun j : ℕ => j + 1) (i + 1) : ℝ) := by
    exact_mod_cast
      wallGrowth_start_ge_last (fun j : ℕ => j + 1) i
  have hpow :
      (2 : ℝ) ^ ((i + 1) + 1) =
        2 * (2 : ℝ) ^ (i + 1) := by
    rw [pow_succ]
    ring
  have hconst : 0 ≤ ε * Real.sqrt (((i + 1) + 1 : ℕ) : ℝ) := by
    positivity
  rw [hpow]
  calc
    2 * (2 : ℝ) ^ (i + 1) ≤
        (ε * Real.sqrt (((i + 1) + 1 : ℕ) : ℝ)) *
          (2 : ℝ) ^ (i + 1) :=
      mul_le_mul_of_nonneg_right (by simpa only [Nat.add_assoc] using hi)
        (wallGrowth_pow_pos _).le
    _ ≤ (ε * Real.sqrt (((i + 1) + 1 : ℕ) : ℝ)) *
          (wallBlockStart (fun j : ℕ => j + 1) (i + 1) : ℝ) :=
      mul_le_mul_of_nonneg_left hstart hconst
    _ = ε * Real.sqrt (((i + 1) + 1 : ℕ) : ℝ) *
          (wallBlockStart (fun j : ℕ => j + 1) (i + 1) : ℝ) := by
      ring

/-- Concatenating arbitrary de Bruijn cycles of orders 1,2,3,...
with arbitrary rotations produces a normal binary stream.
Wall (1949), Section 5, corrected consecutive-order corollary W9-K. -/
theorem wallConcatStream_consecutive_isNormal
    (c : ∀ i, Fin (2 ^ (i + 1)) → Fin 2)
    (hc : ∀ i, IsCyclicDeBruijn (i + 1) (c i)) :
    Agafonov.IsNormal
      (wallConcatStream (fun i : ℕ => i + 1) c) :=
  wallConcatStream_isNormal (fun i : ℕ => i + 1)
    (fun i => by omega)
    wallGrowth_consecutive_growth c hc

/-- The binary real formed from de Bruijn cycles of consecutive
positive orders belongs to Wall Class II.
Wall (1949), Section 5, corrected consecutive-order corollary W9-K. -/
theorem wallConcatStream_consecutive_classII
    (c : ∀ i, Fin (2 ^ (i + 1)) → Fin 2)
    (hc : ∀ i, IsCyclicDeBruijn (i + 1) (c i)) :
    WallClassII 2 (by decide)
      (wallDigitsReal 2 (by decide)
        (wallConcatStream (fun i : ℕ => i + 1) c)) :=
  wallConcatStream_classII (fun i : ℕ => i + 1)
    (fun i => by omega)
    wallGrowth_consecutive_growth c hc

end Agafonov.Wall1949

#print axioms Agafonov.Wall1949.wallConcatCycleError_ratio_tendsto
#print axioms Agafonov.Wall1949.wallConcat_completed_small
#print axioms Agafonov.Wall1949.wallConcat_seam_small
#print axioms Agafonov.Wall1949.wallConcatBudget_eventually_small
#print axioms Agafonov.Wall1949.wallConcatStream_isNormal
#print axioms Agafonov.Wall1949.wallConcatStream_classII
#print axioms Agafonov.Wall1949.wallConcatStream_consecutive_isNormal
#print axioms Agafonov.Wall1949.wallConcatStream_consecutive_classII
