module
public import Agafonov.Algthermo.Order.AffineQueries
@[expose] public section

/-!
# Affine source counts on stretch phases

The phases in item 7, Theorem 4 have endpoints at integer-divided
cutoffs. Subtracting the original prefix counts gives the same
limiting source law on every positive-mass phase.
-/

namespace Agafonov.Algthermo.Order

open Agafonov.Algthermo Filter Topology
open scoped BigOperators Classical

noncomputable section

/-- Dividing the horizon by a fixed positive integer gives a cofinal cutoff. -/
theorem stretch_div_tendsto {a : ℕ} (ha : 0 < a) : Tendsto (fun N : ℕ => N/a) atTop atTop := by
  apply tendsto_atTop.mpr
  intro k
  filter_upwards [eventually_ge_atTop (k*a)] with N hN
  exact (Nat.le_div_iff_mul_le ha).mpr hN

/-- Integer rounding does not change the limiting stretch ratio. -/
theorem stretch_div_ratio_tendsto {a : ℕ} (ha : 0 < a) :
    Tendsto (fun N : ℕ => ((N/a : ℕ) : ℝ) / (N : ℝ)) atTop (𝓝 (1/(a : ℝ))) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have htail := (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).eventually (Iio_mem_nhds hε)
  filter_upwards [htail, eventually_ge_atTop (1 : ℕ)] with N htailN hN
  have hpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hapos : (0 : ℝ) < a := by exact_mod_cast ha
  have H : (a : ℝ) * ((N/a : ℕ) : ℝ) + ((N%a : ℕ) : ℝ) = N := by
    exact_mod_cast Nat.div_add_mod N a
  have hEq : ((N/a : ℕ) : ℝ) / (N : ℝ) - 1/(a : ℝ) =
      -(((N%a : ℕ) : ℝ) / ((a : ℝ)*N)) := by
    field_simp [hpos.ne', hapos.ne']
    linarith [H]
  rw [Real.dist_eq, hEq, abs_neg, abs_of_nonneg (by positivity)]
  apply lt_of_le_of_lt _ htailN
  rw [← div_div]
  apply div_le_div_of_nonneg_right _ hpos.le
  exact (div_le_one hapos).mpr (by exact_mod_cast (Nat.mod_lt N ha).le)

/-- A prefix frequency with limit p contributes p/a at the stretched
cutoff when the original normalization is retained. -/
theorem stretch_count_tendsto {P : ℕ → Prop} {a : ℕ} (ha : 0 < a) {p : ℝ}
    (hP : Tendsto (frequency P) atTop (𝓝 p)) :
    Tendsto (fun N : ℕ => (((Finset.range (N/a)).filter P).card : ℝ) / (N : ℝ))
      atTop (𝓝 (p / (a : ℝ))) := by
  have H := (hP.comp (stretch_div_tendsto ha)).mul (stretch_div_ratio_tendsto ha)
  rw [mul_one_div] at H
  apply H.congr'
  filter_upwards [(stretch_div_tendsto ha).eventually (eventually_ge_atTop (1 : ℕ))] with N hN
  have hQ : ((N/a : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (show N/a ≠ 0 by omega)
  have hN' : (N : ℝ) ≠ 0 := by
    exact_mod_cast ((show 0 < N/a by omega).trans_le (Nat.div_le_self N a)).ne'
  simp only [Function.comp_apply, frequency]
  field_simp [hQ, hN']

/-- On an interval between two stretched cutoffs, the original frequency
is multiplied by the limiting relative interval length. -/
theorem stretch_interval_count_tendsto {P : ℕ → Prop} {a b : ℕ} (ha : 0 < a) (hab : a ≤ b)
    {p : ℝ} (hp : Tendsto (frequency P) atTop (𝓝 p)) :
    Tendsto (fun N : ℕ => (((Finset.Ico (N/b) (N/a)).filter P).card : ℝ) / (N : ℝ))
      atTop (𝓝 (p/(a : ℝ)-p/(b : ℝ))) := by
  have hb := ha.trans_le hab
  apply ((stretch_count_tendsto ha hp).sub (stretch_count_tendsto hb hp)).congr
  intro N
  have hcut : N/b ≤ N/a := Nat.div_le_div_left hab ha
  let A := (Finset.range (N/a)).filter P
  let B := (Finset.range (N/b)).filter P
  have hBA : B ⊆ A := by
    intro t ht
    obtain ⟨ht, hp⟩ := Finset.mem_filter.mp ht
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ((Finset.mem_range.mp ht).trans_le hcut), hp⟩
  have hEq : A \ B = (Finset.Ico (N/b) (N/a)).filter P := by
    ext t
    by_cases hP : P t
    · simp only [A, B, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_range, Finset.mem_Ico,
        hP, and_true, not_lt]
      exact and_comm
    · simp [A, B, hP]
  have H : ((A\B).card : ℝ) = (A.card : ℝ)-B.card := by
    rw [Finset.card_sdiff_of_subset hBA, Nat.cast_sub (Finset.card_le_card hBA)]
  have H' : (((Finset.Ico (N/b) (N/a)).filter P).card : ℝ) = (A.card : ℝ)-B.card := hEq ▸ H
  change (A.card : ℝ)/N - (B.card : ℝ)/N = _
  rw [← sub_div, H']

end

end Agafonov.Algthermo.Order
