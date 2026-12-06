module
public import Agafonov.Algthermo.StorageRun
public import Mathlib.Analysis.Convex.Jensen
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
@[expose] public section

/-! Logarithmic accounting for duration and finite descriptor costs. -/

namespace Agafonov.Algthermo.Storage

open scoped BigOperators

noncomputable section

private theorem logBits_mono_pos {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
    logBits x ≤ logBits y :=
  div_le_div_of_nonneg_right (Real.log_le_log hx hxy)
    (Real.log_pos (by norm_num : (1 : ℝ) < 2)).le

private theorem logBits_mul_pos {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    logBits (x * y) = logBits x + logBits y := by
  simp only [logBits, Real.log_mul hx.ne' hy.ne', add_div]

private theorem logBits_two : logBits 2 = 1 := by
  unfold logBits
  exact div_self (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne'

/-- Uniformly absorb finite header costs into the logarithm of the block width. -/
theorem logarithmic_overhead_absorb
    (a b d c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : 0 ≤ d) (hc : 0 ≤ c) :
    let C := a + 2 * b + d * (1 + logBits (3 + c))
    0 ≤ C ∧ ∀ k : ℕ, 2 ≤ k →
      a + b * logBits ((k : ℝ) + 1) +
        d * logBits (3 + c * (k : ℝ)) ≤ C * logBits (k : ℝ) := by
  have hbase : 1 ≤ logBits (3 + c) := by
    rw [← logBits_two]
    exact logBits_mono_pos (by norm_num) (by linarith)
  have hbc : 0 ≤ 2 * b := mul_nonneg (by norm_num) hb
  have hdc : 0 ≤ d * (1 + logBits (3 + c)) := mul_nonneg hd (by linarith)
  refine ⟨add_nonneg (add_nonneg ha hbc) hdc, ?_⟩
  intro k hk
  have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hkp : 0 < (k : ℝ) := by linarith
  have hklog : 1 ≤ logBits (k : ℝ) := by
    rw [← logBits_two]
    exact logBits_mono_pos (by norm_num) hk2
  have h1 : logBits ((k : ℝ) + 1) ≤ 2 * logBits (k : ℝ) := by
    calc
      _ ≤ logBits (2 * (k : ℝ)) := logBits_mono_pos (by linarith) (by linarith)
      _ = 1 + logBits (k : ℝ) := by rw [logBits_mul_pos (by norm_num) hkp, logBits_two]
      _ ≤ _ := by linarith
  have h2 : logBits (3 + c * (k : ℝ)) ≤
      (1 + logBits (3 + c)) * logBits (k : ℝ) := by
    calc
      _ ≤ logBits ((3 + c) * (k : ℝ)) := by
        apply logBits_mono_pos
        · have H := mul_nonneg hc hkp.le
          linarith
        · nlinarith
      _ = logBits (3 + c) + logBits (k : ℝ) := logBits_mul_pos (by linarith) hkp
      _ ≤ _ := by
        have H := mul_le_mul_of_nonneg_left hklog (show 0 ≤ logBits (3 + c) by linarith)
        nlinarith
  calc
    _ ≤ a * logBits (k : ℝ) + b * (2 * logBits (k : ℝ)) +
        d * ((1 + logBits (3 + c)) * logBits (k : ℝ)) := by
      have h0 := mul_le_mul_of_nonneg_left hklog ha
      rw [mul_one] at h0
      exact add_le_add (add_le_add h0 (mul_le_mul_of_nonneg_left h1 hb))
        (mul_le_mul_of_nonneg_left h2 hd)
    _ = _ := by ring

/-- The number and total duration of the intervals bound their logarithmic cost. -/
theorem interval_log_sum_bound
    {I : Type*} (S : Finset I) (length : I → ℕ)
    (c k N : ℕ)
    (hN : 1 ≤ N) (hk : 1 ≤ k)
    (hcard : S.card ≤ 2 * N)
    (htotal : (∑ i ∈ S, length i) ≤ c * (N * k + 1) + 2 * N) :
    (∑ i ∈ S, logBits ((length i : ℝ) + 1)) ≤
      (2 * (N : ℝ)) * logBits (3 + (c : ℝ) * (k : ℝ)) := by
  let R := 2 * (N : ℝ)
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hR : 0 < R := by dsimp [R]; linarith
  have hcard' : (S.card : ℝ) ≤ R := by dsimp [R]; exact_mod_cast hcard
  have hsumW : (∑ _i ∈ S, (1 / R : ℝ)) = S.card / R := by
    simp [div_eq_mul_inv]
  have hv : 0 ≤ 1 - (S.card : ℝ) / R := by
    apply sub_nonneg.mpr
    exact (div_le_one hR).2 hcard'
  have j := ConcaveOn.map_add_sum_le (StrictConcaveOn.concaveOn strictConcaveOn_log_Ioi)
    (t := S) (w := fun _ => 1 / R)
    (p := fun i => (length i : ℝ) + 1)
    (v := 1 - (S.card : ℝ) / R) (q := 1)
    (fun _ _ => le_of_lt (one_div_pos.mpr hR))
    (by rw [hsumW]; ring)
    (fun i _ => by change 0 < (length i : ℝ) + 1; positivity)
    hv (by change (0 : ℝ) < 1; norm_num)
  have hmean :
      (1 - (S.card : ℝ) / R) +
        ∑ i ∈ S, (1 / R) * ((length i : ℝ) + 1) =
      1 + (∑ i ∈ S, (length i : ℝ)) / R := by
    simp_rw [mul_add, mul_one]
    rw [Finset.sum_add_distrib, hsumW, ← Finset.mul_sum]
    ring
  have hJ :
      (∑ i ∈ S, Real.log ((length i : ℝ) + 1)) / R ≤
      Real.log (1 + (∑ i ∈ S, (length i : ℝ)) / R) := by
    simp only [smul_eq_mul, Real.log_one, mul_zero, zero_add, mul_one, hmean] at j
    rwa [← Finset.mul_sum, one_div_mul_eq_div] at j
  have ht : (∑ i ∈ S, (length i : ℝ)) ≤
      (c : ℝ) * ((N : ℝ) * (k : ℝ) + 1) + 2 * (N : ℝ) := by exact_mod_cast htotal
  have hnkp : (1 : ℝ) ≤ (N : ℝ) * (k : ℝ) := one_le_mul_of_one_le_of_one_le hN' hk'
  have hcap :
      1 + (∑ i ∈ S, (length i : ℝ)) / R ≤ 3 + (c : ℝ) * (k : ℝ) := by
    have ht' : (∑ i ∈ S, (length i : ℝ)) ≤ (2 + (c : ℝ) * (k : ℝ)) * R := by
      apply ht.trans
      have hp := mul_nonneg (Nat.cast_nonneg c : (0 : ℝ) ≤ c) (sub_nonneg.mpr hnkp)
      dsimp [R]
      nlinarith
    have hd := (div_le_iff₀ hR).2 ht'
    linarith
  have hs : 0 ≤ ∑ i ∈ S, (length i : ℝ) := Finset.sum_nonneg (fun _ _ => Nat.cast_nonneg _)
  have hpos : 0 < 1 + (∑ i ∈ S, (length i : ℝ)) / R := by
    have h := div_nonneg hs hR.le
    linarith
  have H := (div_le_iff₀ hR).1 (hJ.trans (Real.log_le_log hpos hcap))
  have H' := div_le_div_of_nonneg_right H
    (Real.log_pos (by norm_num : (1 : ℝ) < 2)).le
  change (∑ i ∈ S, logBits ((length i : ℝ) + 1)) ≤
    R * logBits (3 + (c : ℝ) * (k : ℝ))
  simp only [logBits]
  rw [← Finset.sum_div, ← mul_div_assoc, mul_comm R]
  exact H'

/-- A telescoping prior for the duration of a finite interval. -/
def intervalPrior (t : ℕ) : ℝ := 1 / (((t : ℝ) + 1) * ((t : ℝ) + 2))

private theorem intervalPrior_eq_sub (t : ℕ) :
    intervalPrior t = 1 / ((t : ℝ) + 1) - 1 / ((t : ℝ) + 2) := by
  have h : 0 ≤ (t : ℝ) := Nat.cast_nonneg t
  have h1 : (t : ℝ) + 1 ≠ 0 := by linarith
  have h2 : (t : ℝ) + 2 ≠ 0 := by linarith
  unfold intervalPrior
  field_simp [h1, h2]
  ring

/-- The finite prefix sum of the duration prior. -/
theorem intervalPrior_sum (T : ℕ) :
    (∑ t ∈ Finset.range (T + 1), intervalPrior t) =
      1 - 1 / ((T : ℝ) + 2) := by
  induction T with
  | zero => norm_num [intervalPrior, Finset.sum_range_succ]
  | succ T ih =>
    rw [Finset.sum_range_succ, ih, intervalPrior_eq_sub]
    push_cast
    have h : (T : ℝ) + 1 + 1 = (T : ℝ) + 2 := by ring
    rw [h]
    ring

/-- The duration prior is positive and has logarithmic description cost. -/
theorem intervalPrior_cost (t : ℕ) :
    0 < intervalPrior t ∧
      logBits (1 / intervalPrior t) ≤ 2 * logBits ((t : ℝ) + 1) + 1 := by
  have h : 0 ≤ (t : ℝ) := Nat.cast_nonneg t
  have h1 : 0 < (t : ℝ) + 1 := by linarith
  have h2 : 0 < (t : ℝ) + 2 := by linarith
  refine ⟨one_div_pos.mpr (mul_pos h1 h2), ?_⟩
  have he : 1 / intervalPrior t = ((t : ℝ) + 1) * ((t : ℝ) + 2) := by
    simp [intervalPrior, one_div]
  have hlog : logBits ((t : ℝ) + 2) ≤ 1 + logBits ((t : ℝ) + 1) := by
    calc
      _ ≤ logBits (2 * ((t : ℝ) + 1)) := logBits_mono_pos h2 (by linarith)
      _ = _ := by rw [logBits_mul_pos (by norm_num) h1, logBits_two]
  rw [he, logBits_mul_pos h1 h2]
  linarith

end
end Agafonov.Algthermo.Storage
