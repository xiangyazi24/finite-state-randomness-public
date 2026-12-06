module
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.MeasureTheory.Measure.Basic
public import Mathlib.MeasureTheory.Measure.CompleteLattice
public import Mathlib.MeasureTheory.Measure.Continuity
public import Mathlib.MeasureTheory.Measure.Filter
public import Mathlib.MeasureTheory.Measure.Interval
public import Mathlib.MeasureTheory.Measure.Module
public import Mathlib.MeasureTheory.Measure.OuterMeasure
public import Mathlib.MeasureTheory.Measure.Sum
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
@[expose] public section

/-!
# A geometric tail for the occupancy of one lag band

The lag-band estimate of *Selection-based multi-head Kamae–Weiss*
(§3.7.2) groups queries with disjoint flag windows. On each residue
class the hit indicators are independent, with a common upper
bound on their probabilities. A base-two moment bounds a count
above twice that mean bound.
-/

namespace Agafonov.Algthermo.Heads

open MeasureTheory
open scoped BigOperators ENNReal Classical

noncomputable section

/-- The number of successful indicators in one finite lag-band row. -/
def bandHitCount {n : ℕ} (w : Fin n → Bool) : ℕ :=
  (Finset.univ.filter (fun i => w i = true)).card

private theorem bandHitCount_moment {n : ℕ} (p : Fin n → ℝ) :
    (∑ w : Fin n → Bool,
        (∏ i, if w i then p i else 1-p i) * (2 : ℝ)^bandHitCount w) =
      ∏ i, (1+p i) := by
  have hpw (w : Fin n → Bool) :
      (2 : ℝ)^bandHitCount w = ∏ i, if w i then (2 : ℝ) else 1 := by
    rw [Finset.prod_ite]
    simp [bandHitCount]
  simp_rw [hpw, ← Finset.prod_mul_distrib]
  let f (i : Fin n) (b : Bool) : ℝ := (if b then p i else 1-p i) * (if b then 2 else 1)
  change (∑ w : Fin n → Bool, ∏ i, f i (w i)) = _
  rw [← Fintype.prod_sum f]
  apply Finset.prod_congr rfl
  intro i _
  simp [f]
  ring

/-- The probability of at least `2*p*n+t` hits in a finite independent
row is at most `2^(-t)` when each hit has probability at most `p`. -/
theorem bandHitCount_mass_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {n : ℕ} (Y : Ω → Fin n → Bool) (p : Fin n → ℝ) (q t : ℝ)
    (hp : ∀ i, 0 ≤ p i) (hp' : ∀ i, p i ≤ 1) (hq : ∀ i, p i ≤ q)
    (hrow : ∀ w, μ {ω | Y ω = w} = ENNReal.ofReal (∏ i, if w i then p i else 1-p i)) :
    μ {ω | 2*q*n+t ≤ (bandHitCount (Y ω) : ℝ)} ≤ ENNReal.ofReal ((2 : ℝ)^(-t)) := by
  let m (w : Fin n → Bool) : ℝ := ∏ i, if w i then p i else 1-p i
  let B : Finset (Fin n → Bool) := Finset.univ.filter (fun w => 2*q*n+t ≤ (bandHitCount w : ℝ))
  have hm (w : Fin n → Bool) : 0 ≤ m w := by
    apply Finset.prod_nonneg
    intro i _
    by_cases h : w i = true <;> simp [h,hp i,sub_nonneg.mpr (hp' i)]
  have hsum : (∑ w ∈ B, m w) * (2 : ℝ)^(2*q*n+t) ≤ (2 : ℝ)^(2*q*n) := by
    calc
      _ = ∑ w ∈ B, m w * (2 : ℝ)^(2*q*n+t) := by rw [Finset.sum_mul]
      _ ≤ ∑ w ∈ B, m w * (2 : ℝ)^bandHitCount w := by
        apply Finset.sum_le_sum
        intro w hw
        apply mul_le_mul_of_nonneg_left _ (hm w)
        rw [← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (Finset.mem_filter.mp hw).2
      _ ≤ ∑ w, m w * (2 : ℝ)^bandHitCount w := by
        apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ B)
        intro w _ _
        exact mul_nonneg (hm w) (by positivity)
      _ = ∏ i, (1+p i) := bandHitCount_moment p
      _ ≤ ∏ i, (2 : ℝ)^(2*q) := by
        apply Finset.prod_le_prod₀ (fun i _ => by linarith [hp i])
        intro i _
        have hln : (1/2 : ℝ) ≤ Real.log 2 := by
          have H := Real.log_le_sub_one_of_pos (by norm_num : 0 < (1/2 : ℝ))
          rw [one_div, Real.log_inv] at H
          linarith
        have hq₀ : 0 ≤ q := (hp i).trans (hq i)
        have hexp : p i ≤ Real.log 2 * (2*q) := by
          have H := mul_le_mul_of_nonneg_right hln (show 0 ≤ 2*q by positivity)
          linarith [hq i]
        calc
          _ ≤ Real.exp (p i) := by linarith [Real.add_one_le_exp (p i)]
          _ ≤ Real.exp (Real.log 2*(2*q)) := Real.exp_le_exp.mpr hexp
          _ = _ := by rw [Real.rpow_def_of_pos (by norm_num)]
      _ = _ := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
          ← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2)]
  have hb : (∑ w ∈ B, m w) ≤ (2 : ℝ)^(-t) := by
    refine le_of_mul_le_mul_right ?_
      (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) (2*q*n+t))
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
      show -t + (2*q*(n : ℝ)+t) = 2*q*n by ring]
    exact hsum
  have he : {ω | 2*q*n+t ≤ (bandHitCount (Y ω) : ℝ)} = ⋃ w ∈ B, {ω | Y ω = w} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
    constructor
    · intro h
      exact ⟨Y ω,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩,rfl⟩
    · rintro ⟨w,hw,h⟩
      rw [h]
      exact (Finset.mem_filter.mp hw).2
  rw [he]
  calc
    _ ≤ ∑ w ∈ B, μ {ω | Y ω = w} := measure_biUnion_finset_le _ _
    _ = ENNReal.ofReal (∑ w ∈ B, m w) := by
      rw [ENNReal.ofReal_sum_of_nonneg (fun w _ => hm w)]
      exact Finset.sum_congr rfl (fun w _ => hrow w)
    _ ≤ _ := ENNReal.ofReal_le_ofReal hb

end
end Agafonov.Algthermo.Heads
