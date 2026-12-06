module
public import Agafonov.Algthermo.Heads.FlagCountTail
@[expose] public section

/-!
# Lower tails of independent finite indicators

The physical preparation of the restricted blind separator (§2.2)
counts independent guard matches and then independent flank matches.
A moment with base one half bounds the shortfall below half the
expected count.
-/

namespace Agafonov.Algthermo.Heads

open MeasureTheory
open scoped BigOperators ENNReal Classical

noncomputable section

private theorem boolean_lower_moment {n : ℕ} (p : ℝ) :
    (∑ w : Fin n → Bool, (∏ i, if w i then p else 1-p)*(1/2 : ℝ)^bandHitCount w) =
      (1-p/2)^n := by
  have hpow (w : Fin n → Bool) :
      (1/2 : ℝ)^bandHitCount w = ∏ i, if w i then (1/2 : ℝ) else 1 := by
    rw [Finset.prod_ite]
    simp [bandHitCount]
  simp_rw [hpow,← Finset.prod_mul_distrib]
  let f (_ : Fin n) (b : Bool) : ℝ := (if b then p else 1-p)*(if b then 1/2 else 1)
  change (∑ w : Fin n → Bool, ∏ i, f i (w i)) = _
  rw [← Fintype.prod_sum f]
  have he (i : Fin n) : (∑ b : Bool, f i b) = 1-p/2 := by simp [f]; ring
  simp only [he,Finset.prod_const,Finset.card_univ,Fintype.card_fin]

/-- The probability of fewer than half the expected successes in an
independent constant-probability row decays exponentially in its length. -/
theorem bernoulli_half_lower_tail {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {n : ℕ} (Y : Ω → Fin n → Bool) (p : ℝ) (hp : 0 ≤ p) (hp₁ : p ≤ 1)
    (hY : ∀ w, μ {x | Y x = w} = ENNReal.ofReal (∏ i, if w i then p else 1-p)) :
    μ {x | (bandHitCount (Y x) : ℝ) < p*n/2} ≤
      ENNReal.ofReal (Real.exp (-((1-Real.log 2)*p/2)*(n : ℝ))) := by
  let m (w : Fin n → Bool) := ∏ i, if w i then p else 1-p
  let B : Finset (Fin n → Bool) := Finset.univ.filter (fun w => (bandHitCount w : ℝ) < p*n/2)
  have hm (w : Fin n → Bool) : 0 ≤ m w := by
    apply Finset.prod_nonneg
    intro i _
    split
    · exact hp
    · linarith only [hp₁]
  have hM : (∑ w ∈ B, m w)*(1/2 : ℝ)^(p*n/2) ≤ (1-p/2)^n := by
    rw [Finset.sum_mul]
    calc
      _ ≤ ∑ w ∈ B, m w*(1/2 : ℝ)^bandHitCount w := by
        apply Finset.sum_le_sum
        intro w hw
        apply mul_le_mul_of_nonneg_left _ (hm w)
        rw [← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (Finset.mem_filter.mp hw).2.le
      _ ≤ ∑ w, m w*(1/2 : ℝ)^bandHitCount w :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun w _ _ =>
          mul_nonneg (hm w) (by positivity))
      _ = _ := boolean_lower_moment p
  have hs := (le_div_iff₀ (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 1/2) (p*n/2))).2 hM
  rw [one_div,Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 2),div_eq_mul_inv,inv_inv] at hs
  have hsum : ∑ w ∈ B, m w ≤ Real.exp (-((1-Real.log 2)*p/2)*(n : ℝ)) := by
    refine hs.trans ?_
    have hb : (1-p/2 : ℝ) ≤ Real.exp (-p/2) := by linarith only [Real.add_one_le_exp (-p/2)]
    calc
      _ ≤ (Real.exp (-p/2))^n * (2 : ℝ)^(p*n/2) := by
        exact mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (by linarith only [hp₁]) hb _) (by positivity)
      _ = _ := by rw [← Real.exp_nat_mul,Real.rpow_def_of_pos (by norm_num),← Real.exp_add]; congr 1; ring
  have hE : {x | (bandHitCount (Y x) : ℝ) < p*n/2} = ⋃ w ∈ B, {x | Y x = w} := by
    ext x
    simp only [Set.mem_ofPred_eq,Set.mem_iUnion,B,Finset.mem_filter,Finset.mem_univ,true_and]
    exact ⟨fun h => ⟨Y x,h,rfl⟩,fun ⟨w,h,he⟩ => he.symm ▸ h⟩
  rw [hE]
  calc
    _ ≤ ∑ w ∈ B, μ {x | Y x = w} := measure_biUnion_finset_le _ _
    _ = ENNReal.ofReal (∑ w ∈ B, m w) := by
      rw [ENNReal.ofReal_sum_of_nonneg (fun w _ => hm w)]
      exact Finset.sum_congr rfl (fun w _ => hY w)
    _ ≤ _ := ENNReal.ofReal_le_ofReal hsum

end
end Agafonov.Algthermo.Heads
