import Agafonov.Wall1949.WallDeBruijnGrowth
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Condition (G) for concatenated de Bruijn cycles

The real-analysis layer of the corrected Section 5 concatenation theorem of
Wall (1949), plan row W9-K. Condition (G) says that the next dyadic block
length `2^(n i)` is subexponentially dominated by the preceding total
length `wallBlockStart n i`: for every `η > 0`, eventually
`2^(n i) ≤ wallBlockStart n i * exp (η * n i)`. Under (G) the exceptional
term of the local de Bruijn prefix estimate, the block order `n i`, the
completed-cycle errors and the seam errors are all eventually at most any
fixed fraction of the block start. A strictly increasing order sequence
with `(n (i+1) - n i) / n (i+1) → 0` satisfies (G).
-/

namespace Agafonov.Wall1949

open Filter Topology
open scoped BigOperators

/-- Subexponential domination of the next dyadic block by the preceding
total length. Wall (1949), Section 5, corrected condition (G). -/
def WallConditionG (n : ℕ → ℕ) : Prop :=
  ∀ η : ℝ, 0 < η → ∀ᶠ i : ℕ in atTop,
    (2 : ℝ) ^ n i ≤ (wallBlockStart n i : ℝ) *
      Real.exp (η * (n i : ℝ))

private theorem wallConditionG_exp_neg_tendsto
    (n : ℕ → ℕ) (hn : Tendsto n atTop atTop)
    (a : ℝ) (ha : 0 < a) :
    Tendsto (fun i : ℕ => Real.exp (-(a * (n i : ℝ))))
      atTop (𝓝 0) := by
  have hnR : Tendsto (fun i : ℕ => (n i : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hn
  have hscale : Tendsto (fun i : ℕ => a * (n i : ℝ)) atTop atTop :=
    hnR.const_mul_atTop ha
  exact Real.tendsto_exp_neg_atTop_nhds_zero.comp hscale

private theorem wallConditionG_linear_exp_tendsto
    (n : ℕ → ℕ) (hn : Tendsto n atTop atTop)
    (a : ℝ) (ha : 0 < a) :
    Tendsto (fun i : ℕ =>
      (n i : ℝ) * Real.exp (-(a * (n i : ℝ))))
      atTop (𝓝 0) := by
  have hnR : Tendsto (fun i : ℕ => (n i : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hn
  have hscale : Tendsto (fun i : ℕ => a * (n i : ℝ)) atTop atTop :=
    hnR.const_mul_atTop ha
  have hpow :=
    (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp hscale
  simpa [pow_one, div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm, ha.ne'] using
    hpow.div_const a

private theorem wallConditionG_two_pow_eq_exp (m : ℕ) :
    (2 : ℝ) ^ m = Real.exp (Real.log 2 * (m : ℝ)) := by
  calc
    (2 : ℝ) ^ m = (Real.exp (Real.log 2)) ^ m := by
      rw [Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    _ = Real.exp ((m : ℝ) * Real.log 2) := by
      rw [← Real.exp_nat_mul]
    _ = Real.exp (Real.log 2 * (m : ℝ)) := by
      congr 1
      ring

/-- The exponential exceptional-prefix term is negligible relative to the
cumulative block length under condition (G). Wall (1949), Section 5. -/
theorem wallConditionG_exceptional_small
    (n : ℕ → ℕ) (hG : WallConditionG n)
    (hn : Tendsto n atTop atTop)
    (k : ℕ) (hk : 1 ≤ k) (c ε : ℝ)
    (hc : 0 < c) (hε : 0 < ε) :
    ∀ᶠ i : ℕ in atTop,
      2 * (k : ℝ) * (2 : ℝ) ^ n i *
        Real.exp (-c * ((n i : ℝ) - (k : ℝ) + 1)) ≤
          ε * (wallBlockStart n i : ℝ) := by
  have hkR : 0 < (k : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le (by decide : 0 < 1) hk)
  have hcoef : 0 ≤ 2 * (k : ℝ) :=
    mul_nonneg (by norm_num) hkR.le
  have hc2 : 0 < c / 2 := by positivity
  have hGevent := hG (c / 2) hc2
  have hExp := wallConditionG_exp_neg_tendsto n hn (c / 2) hc2
  have hlim' :
      Tendsto
        (fun i : ℕ =>
          (2 * (k : ℝ) * Real.exp (c * ((k : ℝ) - 1))) *
            Real.exp (-((c / 2) * (n i : ℝ))))
        atTop (𝓝 0) := by
    simpa using
      hExp.const_mul (2 * (k : ℝ) * Real.exp (c * ((k : ℝ) - 1)))
  have hdec : ∀ᶠ i : ℕ in atTop,
      (2 * (k : ℝ) * Real.exp (c * ((k : ℝ) - 1))) *
        Real.exp (-((c / 2) * (n i : ℝ))) ≤ ε :=
    hlim'.eventually (eventually_le_nhds hε)
  filter_upwards [hGevent, hdec] with i hGi hsmall
  have hexp :
      Real.exp ((c / 2) * (n i : ℝ)) *
          Real.exp (-c * ((n i : ℝ) - (k : ℝ) + 1)) =
        Real.exp (c * ((k : ℝ) - 1)) *
          Real.exp (-((c / 2) * (n i : ℝ))) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  have hmul :
      2 * (k : ℝ) * (2 : ℝ) ^ n i *
          Real.exp (-c * ((n i : ℝ) - (k : ℝ) + 1)) ≤
        2 * (k : ℝ) *
          ((wallBlockStart n i : ℝ) *
            Real.exp ((c / 2) * (n i : ℝ))) *
          Real.exp (-c * ((n i : ℝ) - (k : ℝ) + 1)) := by
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hGi hcoef)
      (Real.exp_pos (-c * ((n i : ℝ) - (k : ℝ) + 1))).le
  calc
    2 * (k : ℝ) * (2 : ℝ) ^ n i *
        Real.exp (-c * ((n i : ℝ) - (k : ℝ) + 1))
        ≤ 2 * (k : ℝ) *
          ((wallBlockStart n i : ℝ) *
            Real.exp ((c / 2) * (n i : ℝ))) *
          Real.exp (-c * ((n i : ℝ) - (k : ℝ) + 1)) := hmul
    _ = (wallBlockStart n i : ℝ) *
          (2 * (k : ℝ) *
            (Real.exp ((c / 2) * (n i : ℝ)) *
              Real.exp (-c * ((n i : ℝ) - (k : ℝ) + 1)))) := by ring
    _ = (wallBlockStart n i : ℝ) *
          ((2 * (k : ℝ) * Real.exp (c * ((k : ℝ) - 1))) *
            Real.exp (-((c / 2) * (n i : ℝ)))) := by
          rw [hexp]
          ring
    _ ≤ (wallBlockStart n i : ℝ) * ε :=
      mul_le_mul_of_nonneg_left (by simpa [mul_assoc] using hsmall)
        (Nat.cast_nonneg _)
    _ = ε * (wallBlockStart n i : ℝ) := by ring

/-- The block order is negligible relative to the accumulated length under
condition (G). Wall (1949), Section 5. -/
theorem wallConditionG_order_small
    (n : ℕ → ℕ) (hG : WallConditionG n)
    (hn : Tendsto n atTop atTop)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ i : ℕ in atTop,
      (n i : ℝ) ≤ ε * (wallBlockStart n i : ℝ) := by
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  let a : ℝ := Real.log 2 / 2
  have ha : 0 < a := by
    dsimp [a]
    exact div_pos hlog (by norm_num)
  have hGevent := hG a ha
  have hlim := wallConditionG_linear_exp_tendsto n hn a ha
  have hdec := hlim.eventually (eventually_le_nhds hε)
  filter_upwards [hGevent, hdec] with i hGi hsmall
  have hpow :
      (2 : ℝ) ^ n i =
        Real.exp (a * (n i : ℝ)) * Real.exp (a * (n i : ℝ)) := by
    rw [wallConditionG_two_pow_eq_exp]
    rw [← Real.exp_add]
    congr 1
    dsimp [a]
    ring
  have hmul :
      Real.exp (a * (n i : ℝ)) * Real.exp (a * (n i : ℝ)) ≤
        (wallBlockStart n i : ℝ) * Real.exp (a * (n i : ℝ)) := by
    rw [← hpow]
    exact hGi
  have hS :
      Real.exp (a * (n i : ℝ)) ≤ (wallBlockStart n i : ℝ) :=
    le_of_mul_le_mul_right hmul (Real.exp_pos (a * (n i : ℝ)))
  have hmult :
      ((n i : ℝ) * Real.exp (-(a * (n i : ℝ)))) *
          Real.exp (a * (n i : ℝ)) ≤
        ε * Real.exp (a * (n i : ℝ)) :=
    mul_le_mul_of_nonneg_right hsmall
      (Real.exp_pos (a * (n i : ℝ))).le
  have hcancel :
      Real.exp (-(a * (n i : ℝ))) *
        Real.exp (a * (n i : ℝ)) = 1 := by
    rw [← Real.exp_add]
    simp
  have hnBound : (n i : ℝ) ≤ ε * Real.exp (a * (n i : ℝ)) := by
    calc
      (n i : ℝ) =
          (n i : ℝ) *
            (Real.exp (-(a * (n i : ℝ))) *
              Real.exp (a * (n i : ℝ))) := by rw [hcancel, mul_one]
      _ = ((n i : ℝ) * Real.exp (-(a * (n i : ℝ)))) *
            Real.exp (a * (n i : ℝ)) := by ring
      _ ≤ ε * Real.exp (a * (n i : ℝ)) := hmult
  calc
    (n i : ℝ) ≤ ε * Real.exp (a * (n i : ℝ)) := hnBound
    _ ≤ ε * (wallBlockStart n i : ℝ) :=
      mul_le_mul_of_nonneg_left hS hε.le

/-- The completed-cycle, exceptional-prefix, half-window and seam errors
are jointly negligible under condition (G). The exceptional term has
the same casts and exponent as the local de Bruijn prefix estimate.
Wall (1949), Section 5. -/
theorem wallConditionG_other_errors_small
    (n : ℕ → ℕ) (hG : WallConditionG n)
    (horder : ∀ j, j ≤ n j)
    (k : ℕ) (hk : 1 ≤ k) (δ ε : ℝ)
    (hδ : 0 < δ) (hε : 0 < ε) :
    ∀ᶠ i : ℕ in atTop,
      (∑ j ∈ Finset.range i, wallConcatCycleError (n j) k) +
        (2 * (k : ℝ)) * ((2 ^ n i : ℕ) : ℝ) *
          Real.exp (-2 * δ ^ 2 *
            ((n i - k + 1 : ℕ) : ℝ) / (k : ℝ) ^ 2) +
        ((n i - k : ℕ) : ℝ) / 2 +
        ((k * (i + 1) : ℕ) : ℝ) ≤
          ε * (wallBlockStart n i : ℝ) := by
  have hn : Tendsto n atTop atTop :=
    tendsto_atTop_mono horder tendsto_id
  have hquarter : 0 < ε / 4 := by positivity
  have hcompleted := wallConcat_completed_small n hn k (ε / 4) hquarter
  have horderSmall := wallConditionG_order_small n hG hn (ε / 4) hquarter
  have hseam := wallConcat_seam_small n horder k (ε / 4) hquarter
  have hkR : 0 < (k : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le (by decide : 0 < 1) hk)
  let c : ℝ := 2 * δ ^ 2 / (k : ℝ) ^ 2
  have hc : 0 < c := by dsimp [c]; positivity
  have hexception := wallConditionG_exceptional_small
    n hG hn k hk c (ε / 4) hc hquarter
  filter_upwards
    [hcompleted, horderSmall, hseam, hexception, eventually_ge_atTop k]
    with i hcomp horderErr hseamErr hexErr hik
  have hki : k ≤ n i := le_trans hik (horder i)
  have hcast :
      ((n i - k + 1 : ℕ) : ℝ) =
        (n i : ℝ) - (k : ℝ) + 1 := by
    rw [Nat.cast_add, Nat.cast_sub hki, Nat.cast_one]
  have hexpEq :
      -c * ((n i : ℝ) - (k : ℝ) + 1) =
        -2 * δ ^ 2 * ((n i - k + 1 : ℕ) : ℝ) / (k : ℝ) ^ 2 := by
    rw [hcast]
    dsimp [c]
    ring
  have hpowCast : ((2 ^ n i : ℕ) : ℝ) = (2 : ℝ) ^ n i := by
    norm_cast
  have hexErr' :
      (2 * (k : ℝ)) * ((2 ^ n i : ℕ) : ℝ) *
          Real.exp (-2 * δ ^ 2 *
            ((n i - k + 1 : ℕ) : ℝ) / (k : ℝ) ^ 2) ≤
        (ε / 4) * (wallBlockStart n i : ℝ) := by
    have h := hexErr
    rw [← hpowCast, hexpEq] at h
    exact h
  have hthird :
      ((n i - k : ℕ) : ℝ) / 2 ≤ (n i : ℝ) := by
    have hsub : ((n i - k : ℕ) : ℝ) ≤ (n i : ℝ) := by
      exact_mod_cast Nat.sub_le (n i) k
    have hnonneg : 0 ≤ (n i : ℝ) := Nat.cast_nonneg _
    nlinarith
  have hthird' :
      ((n i - k : ℕ) : ℝ) / 2 ≤
        (ε / 4) * (wallBlockStart n i : ℝ) :=
    hthird.trans horderErr
  calc
    (∑ j ∈ Finset.range i, wallConcatCycleError (n j) k) +
        (2 * (k : ℝ)) * ((2 ^ n i : ℕ) : ℝ) *
          Real.exp (-2 * δ ^ 2 *
            ((n i - k + 1 : ℕ) : ℝ) / (k : ℝ) ^ 2) +
        ((n i - k : ℕ) : ℝ) / 2 +
        ((k * (i + 1) : ℕ) : ℝ)
        ≤ (ε / 4) * (wallBlockStart n i : ℝ) +
          (ε / 4) * (wallBlockStart n i : ℝ) +
          (ε / 4) * (wallBlockStart n i : ℝ) +
          (ε / 4) * (wallBlockStart n i : ℝ) := by
      exact add_le_add
        (add_le_add (add_le_add hcomp hexErr') hthird')
        hseamErr
    _ = ε * (wallBlockStart n i : ℝ) := by ring

/-- A vanishing relative increment of successive orders implies condition
(G); the estimate is obtained at index i+1 and then shifted. Wall (1949),
Section 5, corrected concatenation criterion. -/
theorem wallConditionG_of_ratio
    (n : ℕ → ℕ) (hstrict : StrictMono n)
    (hratio : Tendsto
      (fun i : ℕ =>
        ((n (i + 1) : ℝ) - (n i : ℝ)) / (n (i + 1) : ℝ))
      atTop (𝓝 0)) :
    WallConditionG n := by
  intro η hη
  have hlog : 0 < Real.log 2 :=
    Real.log_pos (by norm_num : (1 : ℝ) < 2)
  let q : ℝ := η / Real.log 2
  have hq : 0 < q := by dsimp [q]; positivity
  obtain ⟨J, hJ⟩ := Filter.eventually_atTop.mp
    (hratio.eventually (eventually_le_nhds hq))
  have hnext : ∀ᶠ i : ℕ in atTop,
      (2 : ℝ) ^ n (i + 1) ≤
        (wallBlockStart n (i + 1) : ℝ) *
          Real.exp (η * (n (i + 1) : ℝ)) := by
    filter_upwards [eventually_ge_atTop J] with i hi
    have hlt : n i < n (i + 1) :=
      hstrict (Nat.lt_succ_self i)
    have hposNat : 0 < n (i + 1) := by omega
    have hpos : 0 < (n (i + 1) : ℝ) := by exact_mod_cast hposNat
    have hratioSmall := hJ i hi
    have hdiff :
        (n (i + 1) : ℝ) - (n i : ℝ) ≤
          q * (n (i + 1) : ℝ) :=
      (div_le_iff₀ hpos).mp hratioSmall
    have hlogDiff :
        Real.log 2 * ((n (i + 1) : ℝ) - (n i : ℝ)) ≤
          η * (n (i + 1) : ℝ) := by
      calc
        Real.log 2 * ((n (i + 1) : ℝ) - (n i : ℝ)) ≤
            Real.log 2 * (q * (n (i + 1) : ℝ)) :=
          mul_le_mul_of_nonneg_left hdiff hlog.le
        _ = η * (n (i + 1) : ℝ) := by
          dsimp [q]
          field_simp [hlog.ne']
    have hsum :
        n i + (n (i + 1) - n i) = n (i + 1) :=
      Nat.add_sub_of_le hlt.le
    have hcast :
        (n (i + 1) : ℝ) =
          (n i : ℝ) + ((n (i + 1) - n i : ℕ) : ℝ) := by
      exact_mod_cast hsum.symm
    have hdiffEq :
        (n (i + 1) : ℝ) - (n i : ℝ) =
          ((n (i + 1) - n i : ℕ) : ℝ) := by
      rw [hcast]
      ring
    have hlogDiff' :
        Real.log 2 * ((n (i + 1) - n i : ℕ) : ℝ) ≤
          η * (n (i + 1) : ℝ) := by
      rw [← hdiffEq]
      exact hlogDiff
    have hpowEq :
        (2 : ℝ) ^ n (i + 1) =
          (2 : ℝ) ^ n i *
            Real.exp (Real.log 2 *
              ((n (i + 1) - n i : ℕ) : ℝ)) := by
      calc
        (2 : ℝ) ^ n (i + 1) =
            Real.exp (Real.log 2 * (n (i + 1) : ℝ)) :=
          wallConditionG_two_pow_eq_exp _
        _ = Real.exp
            (Real.log 2 * (n i : ℝ) +
              Real.log 2 * ((n (i + 1) - n i : ℕ) : ℝ)) := by
          rw [hcast, mul_add]
        _ = Real.exp (Real.log 2 * (n i : ℝ)) *
              Real.exp (Real.log 2 *
                ((n (i + 1) - n i : ℕ) : ℝ)) :=
          Real.exp_add _ _
        _ = (2 : ℝ) ^ n i *
              Real.exp (Real.log 2 *
                ((n (i + 1) - n i : ℕ) : ℝ)) := by
          rw [← wallConditionG_two_pow_eq_exp]
    have hstartNat :
        2 ^ n i ≤ wallBlockStart n (i + 1) := by
      rw [wallBlockStart_succ]
      omega
    have hstart : (2 : ℝ) ^ n i ≤
        (wallBlockStart n (i + 1) : ℝ) := by
      exact_mod_cast hstartNat
    have hexp :
        Real.exp (Real.log 2 *
          ((n (i + 1) - n i : ℕ) : ℝ)) ≤
          Real.exp (η * (n (i + 1) : ℝ)) :=
      Real.exp_le_exp.mpr hlogDiff'
    calc
      (2 : ℝ) ^ n (i + 1) =
          (2 : ℝ) ^ n i *
            Real.exp (Real.log 2 *
              ((n (i + 1) - n i : ℕ) : ℝ)) := hpowEq
      _ ≤ (2 : ℝ) ^ n i *
            Real.exp (η * (n (i + 1) : ℝ)) :=
        mul_le_mul_of_nonneg_left hexp
          (pow_pos (by norm_num : (0 : ℝ) < 2) _).le
      _ ≤ (wallBlockStart n (i + 1) : ℝ) *
            Real.exp (η * (n (i + 1) : ℝ)) :=
        mul_le_mul_of_nonneg_right hstart (Real.exp_pos _).le
  obtain ⟨J', hJ'⟩ := Filter.eventually_atTop.mp hnext
  refine Filter.eventually_atTop.mpr ⟨J' + 1, ?_⟩
  intro i hi
  have h := hJ' (i - 1) (by omega)
  have heq : i - 1 + 1 = i := by omega
  simpa only [heq] using h

#print axioms wallConditionG_exceptional_small
#print axioms wallConditionG_order_small
#print axioms wallConditionG_other_errors_small
#print axioms wallConditionG_of_ratio

end Agafonov.Wall1949
