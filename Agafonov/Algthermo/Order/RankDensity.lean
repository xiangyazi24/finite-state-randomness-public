module
public import Agafonov.Algthermo.SelectionOrder
public import Agafonov.Kamae1973.SelectorCounting
@[expose] public section

/-!
# Rank clocks under positive natural density

In item 7, Theorem 5, positive natural density identifies the ratios
of physical slopes in every affine patch occurring at unbounded ranks.
-/

namespace Agafonov.Algthermo.Order

open Agafonov.Algthermo Agafonov.Kamae1973 Filter Topology

private theorem frequency_at_selector_image {e : ℕ → ℕ} (he : StrictMono e) (t : ℕ) :
    frequency (fun n => n ∈ Set.range e) (e t) = (t : ℝ) / (e t : ℝ) := by
  classical
  have hfilter : (Finset.range (e t)).filter (fun n => n ∈ Set.range e) =
      (Finset.range (e t)).filter (fun n => rangeIndicator e n = true) := by
    ext n
    simp only [Finset.mem_filter, rangeIndicator_eq_true_iff]
  unfold frequency
  rw [hfilter, ← rangeOneCount, rangeIndicator_count_below he]

/-- The enumeration of a positive-density set has reciprocal asymptotic slope. -/
theorem enumeration_ratio_of_density {e : ℕ → ℕ} (he : StrictMono e)
    {δ : ℝ} (hδ : 0 < δ)
    (hd : Tendsto (frequency (fun n => n ∈ Set.range e)) atTop (𝓝 δ)) :
    Tendsto (fun n : ℕ => (e n : ℝ) / (n : ℝ)) atTop (𝓝 δ⁻¹) := by
  have H := hd.comp he.tendsto_atTop
  have H' : Tendsto (fun t : ℕ => (t : ℝ) / (e t : ℝ)) atTop (𝓝 δ) :=
    H.congr (frequency_at_selector_image he)
  clear H
  simpa only [inv_div] using H'.inv₀ hδ.ne'

/-- Positive natural density implies the linear-growth hypothesis. -/
theorem linearGrowth_of_naturalDensity {e : ℕ → ℕ} (he : StrictMono e)
    {δ : ℝ} (hδ : 0 < δ)
    (hd : Tendsto (frequency (fun n => n ∈ Set.range e)) atTop (𝓝 δ)) :
    HasLinearGrowth e := by
  refine ⟨δ⁻¹ + 1, ?_⟩
  have H := (enumeration_ratio_of_density he hδ hd).eventually
    (Iio_mem_nhds (show δ⁻¹ < δ⁻¹ + 1 by linarith))
  filter_upwards [H, eventually_ge_atTop (1 : ℕ)] with n hn hp
  exact ((div_lt_iff₀ (by exact_mod_cast (show 0 < n by omega))).mp hn).le

/-- A physical affine equation holding at unbounded dilated ranks must
have the dilation's slope ratio. -/
theorem rankEquation_slope_of_naturalDensity {e : ℕ → ℕ} (he : StrictMono e)
    {δ : ℝ} (hδ : 0 < δ)
    (hd : Tendsto (frequency (fun n => n ∈ Set.range e)) atTop (𝓝 δ))
    {q : ℕ} (hq : 0 < q) (a b : ℕ) (c : ℤ)
    (H : ∃ᶠ t : ℕ in atTop, (a : ℤ) * e (q * t) - (b : ℤ) * e t = c) :
    q * a = b := by
  have htop : Tendsto (fun t : ℕ => q * t) atTop atTop :=
    (show StrictMono (fun t : ℕ => q * t) from
      fun _ _ h => Nat.mul_lt_mul_of_pos_left h hq).tendsto_atTop
  have heδ := enumeration_ratio_of_density he hδ hd
  have hqδ : Tendsto (fun t : ℕ => (e (q * t) : ℝ) / (t : ℝ))
      atTop (𝓝 (δ⁻¹ * (q : ℝ))) := by
    apply ((heδ.comp htop).mul_const (q : ℝ)).congr'
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with t ht
    have hn : (t : ℝ) ≠ 0 := by exact_mod_cast (show t ≠ 0 by omega)
    have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
    simp only [Function.comp_apply, Nat.cast_mul]
    field_simp
  let D (t : ℕ) : ℝ :=
    (a : ℝ) * ((e (q * t) : ℝ) / (t : ℝ)) - (b : ℝ) * ((e t : ℝ) / (t : ℝ))
  let d : ℝ := (a : ℝ) * (δ⁻¹ * (q : ℝ)) - (b : ℝ) * δ⁻¹
  have hL : Tendsto D atTop (𝓝 d) := (hqδ.const_mul (a : ℝ)).sub (heδ.const_mul (b : ℝ))
  have hzero : Tendsto (fun t : ℕ => (c : ℝ) / (t : ℝ)) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat (c : ℝ)
  have heq : ∃ᶠ t : ℕ in atTop, D t = (c : ℝ) / (t : ℝ) := H.mono fun t ht => by
    have hr : (a : ℝ) * e (q * t) - (b : ℝ) * e t = c := by exact_mod_cast ht
    dsimp only [D]
    rw [← mul_div_assoc, ← mul_div_assoc, ← sub_div, hr]
  have hD : d = 0 := by
    by_contra! hn
    have hp : 0 < |d| / 2 := div_pos (abs_pos.mpr hn) (by norm_num)
    have Ha := (Metric.tendsto_nhds.mp hL) (|d| / 2) hp
    have Hb := (Metric.tendsto_nhds.mp hzero) (|d| / 2) hp
    obtain ⟨t, ht, h₁, h₂⟩ := (heq.and_eventually (Ha.and Hb)).exists
    rw [Real.dist_eq, ht] at h₁
    rw [Real.dist_eq, sub_zero] at h₂
    have hbound := abs_sub_le d ((c : ℝ) / (t : ℝ)) 0
    simp only [sub_zero, abs_sub_comm d ((c : ℝ) / (t : ℝ))] at hbound
    linarith
  have heq : δ⁻¹ * ((q : ℝ) * (a : ℝ) - (b : ℝ)) = 0 := by
    dsimp [d] at hD
    linear_combination hD
  have hb : (q : ℝ) * (a : ℝ) - (b : ℝ) = 0 :=
    (mul_eq_zero.mp heq).resolve_left (inv_ne_zero hδ.ne')
  exact_mod_cast sub_eq_zero.mp hb

end Agafonov.Algthermo.Order
