module
public import Agafonov.Algthermo.Heads.PairingStrideReplay
public import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
@[expose] public section

/-!
# Simultaneous counts along pairing stride rows

The pairing walk in the adaptive three-head separation (§5) is
tested on all deterministic stride rows up to a given horizon.
The additive row error grows logarithmically with the horizon,
and the probability of any failure is summable.
-/

namespace Agafonov.Algthermo.Heads

open Filter MeasureTheory
open scoped BigOperators ENNReal Classical

noncomputable section

/-- Real upper bound on the chance of a hit after one stride. -/
def pairingStrideBandBound (d w : ℕ) : ℝ :=
  (4*(w : ℝ))*(Real.sqrt ((2 : ℝ)/((d/16+1 : ℕ) : ℝ))+Real.exp (-(d : ℝ)/16))

private theorem pairingStrideBandBound_nonneg (d w : ℕ) : 0 ≤ pairingStrideBandBound d w := by
  unfold pairingStrideBandBound
  positivity

/-- Physical lag-band hit count along one complete stride row. -/
def pairingStrideBandCount (A B : ℕ → Fin 2) (a m d z w : ℕ) : ℕ :=
  ((Finset.range m).filter (fun j =>
    let l := Int.natAbs (4*pairingExcursionWalk A B (a+(j+1)*d)+1)
    z ≤ l ∧ l < z+4*w)).card

/-- A stride row falls above its linear count bound plus a real
threshold with probability at most the base-two threshold tail. -/
theorem pairingStrideBandCount_tail {I : Type*} [DecidableEq I] (a₀ b₀ : ℕ → I)
    (ha : Function.Injective a₀) (hb : Function.Injective b₀) (hab : ∀ i j, a₀ i ≠ b₀ j)
    (a m d z w : ℕ) (hw : 0 < w) (t : ℝ) :
    fairRootLaw I {x | 2*pairingStrideBandBound d w*(m : ℝ)+t <
      (pairingStrideBandCount (x ∘ a₀) (x ∘ b₀) a m d z w : ℝ)} ≤
      ENNReal.ofReal ((2 : ℝ)^(-t)) := by
  let p := pairingStrideBandBound d w
  let K := ⌈2*p*(m : ℝ)+t⌉₊
  have hp : 0 ≤ p := pairingStrideBandBound_nonneg d w
  have hP : ((4*w : ℕ) : ℝ≥0∞)*pairingStrideAtomBound d = ENNReal.ofReal p := by
    unfold pairingStrideAtomBound p pairingStrideBandBound
    rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_add (Real.sqrt_nonneg _) (Real.exp_nonneg _)]
    push_cast
    rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4),ENNReal.ofReal_ofNat,ENNReal.ofReal_natCast]
  have hsub : {x | 2*p*(m : ℝ)+t < (pairingStrideBandCount (x ∘ a₀) (x ∘ b₀) a m d z w : ℝ)} ⊆
      {x | let q := pairingStrideSample a m d (pairingExcursionPrefix (x ∘ a₀) (x ∘ b₀) (a+m*d))
        K ≤ causalHitCount (pairingStrideHit (pairingStrideDisplacement q.1) z w) [] (List.ofFn q.2)} := by
    intro x hx
    change 2*p*(m : ℝ)+t < _ at hx
    have hK := Nat.ceil_le.mpr hx.le
    simpa only [Set.mem_ofPred_eq,pairingStrideSample_count_eq,pairingStrideBandCount] using hK
  refine (measure_mono hsub).trans
    ((pairingStrideSample_tail a₀ b₀ ha hb hab a m d z w hw K).trans ?_)
  rw [hP,← ENNReal.ofReal_one,← ENNReal.ofReal_add (by norm_num) hp,
    ← ENNReal.ofReal_pow (by positivity),
    show (2 : ℝ≥0∞) = ENNReal.ofReal (2 : ℝ) by rw [ENNReal.ofReal_ofNat],
    ← ENNReal.ofReal_inv_of_pos (by norm_num),
    ← ENNReal.ofReal_pow (by positivity),← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have hlog : (1/2 : ℝ) ≤ Real.log 2 := by
    have H := Real.log_le_sub_one_of_pos (by norm_num : 0 < (1/2 : ℝ))
    rw [one_div,Real.log_inv] at H
    linarith
  have hM : (1+p)^m ≤ (2 : ℝ)^(2*p*(m : ℝ)) := by
    calc
      _ ≤ (Real.exp p)^m := pow_le_pow_left₀ (by positivity)
        (by linarith only [Real.add_one_le_exp p]) _
      _ ≤ _ := by
        rw [← Real.exp_nat_mul,Real.rpow_def_of_pos (by norm_num)]
        apply Real.exp_le_exp.mpr
        have h := mul_le_mul_of_nonneg_right hlog (show 0 ≤ 2*p*(m : ℝ) by positivity)
        nlinarith only [h]
  have hK : 2*p*(m : ℝ)+t ≤ K := Nat.le_ceil _
  calc
    _ ≤ (2 : ℝ)^(2*p*(m : ℝ))*((2 : ℝ)⁻¹)^K := mul_le_mul_of_nonneg_right hM (by positivity)
    _ = (2 : ℝ)^(2*p*(m : ℝ)-(K : ℝ)) := by
      rw [← Real.rpow_natCast,Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 2),
        ← div_eq_mul_inv,← Real.rpow_sub (by norm_num)]
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [hK])

/-- For any deterministic stride and positive width schedules, all
rows indexed up to the square dyadic horizon satisfy their linear
bound with a logarithmic additive error, eventually almost surely. -/
theorem pairingStrideBandCount_ae_uniform {I : Type*} [DecidableEq I] (a₀ b₀ : ℕ → I)
    (ha : Function.Injective a₀) (hb : Function.Injective b₀) (hab : ∀ i j, a₀ i ≠ b₀ j)
    (d w : ℕ → ℕ) (hw : ∀ j, 0 < w j) :
    ∀ᵐ x ∂(fairRootLaw I), ∀ᶠ j : ℕ in atTop, ∀ a m z : ℕ,
      a ≤ (2^j)^2 → m ≤ (2^j)^2 → z ≤ (2^j)^2 →
      (pairingStrideBandCount (x ∘ a₀) (x ∘ b₀) a m (d j) z (w j) : ℝ) ≤
        2*pairingStrideBandBound (d j) (w j)*(m : ℝ)+8*((j : ℝ)+1) := by
  let N (j : ℕ) : ℕ := (2^j)^2
  let E (j : ℕ) (p : Fin (N j+1) × Fin (N j+1) × Fin (N j+1)) : Set (I → Fin 2) :=
    {x | 2*pairingStrideBandBound (d j) (w j)*(p.2.1.val : ℝ)+8*((j : ℝ)+1) <
      (pairingStrideBandCount (x ∘ a₀) (x ∘ b₀) p.1.val p.2.1.val (d j) p.2.2.val (w j) : ℝ)}
  have hdom (j : ℕ) : fairRootLaw I (⋃ p, E j p) ≤ ENNReal.ofReal ((1/4 : ℝ)^j) := by
    refine (measure_iUnion_fintype_le _ _).trans ((Finset.sum_le_sum (fun p _ =>
      pairingStrideBandCount_tail a₀ b₀ ha hb hab p.1.val p.2.1.val (d j) p.2.2.val (w j)
        (hw j) (8*((j : ℝ)+1)))).trans ?_)
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_prod,Fintype.card_fin,nsmul_eq_mul]
    rw [← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    apply ENNReal.ofReal_le_ofReal
    have hN : ((N j : ℕ) : ℝ) = (4 : ℝ)^j := by
      push_cast [N]
      rw [← pow_mul,Nat.mul_comm,pow_mul]
      norm_num
    have hM : ((N j : ℕ) : ℝ)+1 ≤ 2*(4 : ℝ)^j := by
      rw [hN]
      linarith only [one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 4) (n := j)]
    have ht : (2 : ℝ)^(-(8*((j : ℝ)+1))) = (1/256)*(1/256 : ℝ)^j := by
      rw [show -(8*((j : ℝ)+1)) = (-8 : ℝ)+(-8)*(j : ℝ) by ring,
        Real.rpow_add (by norm_num),Real.rpow_mul (by norm_num),Real.rpow_natCast]
      norm_num [Real.rpow_neg]
    push_cast
    rw [ht]
    calc
      _ = (((N j : ℕ) : ℝ)+1)^3*((1/256)*(1/256 : ℝ)^j) := by ring
      _ ≤ (2*(4 : ℝ)^j)^3*((1/256)*(1/256 : ℝ)^j) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hM 3) (by positivity)
      _ ≤ _ := by
        rw [mul_pow,← pow_mul,Nat.mul_comm,pow_mul]
        norm_num
        have he : ((64 : ℝ)^j)*((1/256 : ℝ)^j) = (1/4 : ℝ)^j := by
          rw [← mul_pow]; norm_num
        nlinarith only [he,show 0 ≤ (1/4 : ℝ)^j by positivity]
  have hs : Summable (fun j : ℕ => (1/4 : ℝ)^j) :=
    summable_geometric_of_norm_lt_one (by norm_num [Real.norm_eq_abs])
  have hsum : (∑' j, fairRootLaw I (⋃ p, E j p)) ≠ ∞ :=
    ne_top_of_le_ne_top hs.tsum_ofReal_ne_top (tsum_le_tsum hdom)
  filter_upwards [ae_eventually_notMem (μ := fairRootLaw I) hsum] with x hx
  filter_upwards [hx] with j hj a m z ha' hm hz
  apply le_of_not_gt
  intro h
  exact hj (Set.mem_iUnion.mpr ⟨(⟨a,Nat.lt_succ_of_le ha'⟩,⟨m,Nat.lt_succ_of_le hm⟩,⟨z,Nat.lt_succ_of_le hz⟩),h⟩)

end
end Agafonov.Algthermo.Heads
