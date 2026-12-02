import Agafonov.Algthermo.BinaryEntropyVariance
import Agafonov.Algthermo.EmpiricalFiberVariance
import Agafonov.Algthermo.NormalOutput

/-!
# Empirical binary conditional variance

The empirical entropy and conditional mean are computed on exactly the
same sample fibers. Averaging the Bernoulli bound gives a lower bound
on the upper limiting conditional variance of every past context.
-/

namespace Agafonov.Algthermo

open Filter Topology
open scoped BigOperators Classical

noncomputable section

/-- Represent a Boolean letter as a real zero or one. -/
def binaryMaskValue (z : ℕ → Bool) (t : ℕ) : ℝ :=
  if z t = true then 1 else 0

private theorem binaryMaskValue_unit (z : ℕ → Bool) (t : ℕ) :
    0 ≤ binaryMaskValue z t ∧ binaryMaskValue z t ≤ 1 := by
  by_cases h : z t = true <;> simp [binaryMaskValue, h]

private theorem binaryFiber_entropy_sum {D : Type*} (I : Finset ℕ)
    (z : ℕ → Bool) (c : ℕ → D) (d : D) :
    (∑ t ∈ I.filter (fun t => c t = d), Real.logb 2
      (((I.filter (fun u => c u = c t)).card : ℝ) /
        (I.filter (fun u => c u = c t ∧ z u = z t)).card)) =
      ((I.filter (fun t => c t = d)).card : ℝ) *
        (Real.binEntropy (empiricalFiberMean I (binaryMaskValue z) c d) / Real.log 2) := by
  let J := I.filter (fun t => c t = d)
  let T := J.filter (fun t => z t = true)
  let U := J.filter (fun t => ¬ z t = true)
  let p : ℝ := (T.card : ℝ) / (J.card : ℝ)
  let q : ℝ := (U.card : ℝ) / (J.card : ℝ)
  change (∑ t ∈ J, Real.logb 2
      (((I.filter (fun u => c u = c t)).card : ℝ) /
        (I.filter (fun u => c u = c t ∧ z u = z t)).card)) =
    (J.card : ℝ) * (Real.binEntropy (empiricalFiberMean I (binaryMaskValue z) c d) / Real.log 2)
  by_cases hJ : J.card = 0
  · have hEmpty : J = ∅ := Finset.card_eq_zero.mp hJ
    simp only [hEmpty, Finset.sum_empty, Finset.card_empty, Nat.cast_zero, zero_mul]
  · have hne : (J.card : ℝ) ≠ 0 := by exact_mod_cast hJ
    have hcard : T.card + U.card = J.card :=
      Finset.card_filter_add_card_filter_not (s := J) (fun t => z t = true)
    have hpq : p + q = 1 := by
      dsimp only [p, q]
      rw [← add_div, ← Nat.cast_add, hcard, div_self hne]
    have hq : q = 1 - p := by
      apply eq_sub_of_add_eq
      rw [add_comm, hpq]
    have hp : empiricalFiberMean I (binaryMaskValue z) c d = p := by
      change (∑ t ∈ J, if z t = true then (1 : ℝ) else 0) / (J.card : ℝ) =
        (T.card : ℝ) / (J.card : ℝ)
      rw [← Finset.sum_filter]
      simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
      apply congrArg (fun S : Finset ℕ => (S.card : ℝ) / (J.card : ℝ))
      exact Finset.filter_congr (fun _ _ => Iff.rfl)
    let A := Real.logb 2 ((J.card : ℝ) / (T.card : ℝ))
    let B := Real.logb 2 ((J.card : ℝ) / (U.card : ℝ))
    have hterm (t : ℕ) (ht : t ∈ J) :
        Real.logb 2 (((I.filter (fun u => c u = c t)).card : ℝ) /
          (I.filter (fun u => c u = c t ∧ z u = z t)).card) =
          if z t = true then A else B := by
      have hc : c t = d := (Finset.mem_filter.mp ht).2
      have hnum : I.filter (fun u => c u = c t) = J := by
        change I.filter (fun u => c u = c t) = I.filter (fun u => c u = d)
        rw [hc]
      rw [hnum]
      by_cases hz : z t = true
      · rw [if_pos hz]
        have hden : I.filter (fun u => c u = c t ∧ z u = z t) = T := by
          ext u
          simp only [T, J, Finset.mem_filter, hc, hz, and_assoc]
        rw [hden]
      · rw [if_neg hz]
        have hf : z t = false := by
          cases hzt : z t <;> simp_all
        have hden : I.filter (fun u => c u = c t ∧ z u = z t) = U := by
          ext u
          simp only [U, J, Finset.mem_filter, hc, hf, and_assoc]
          cases z u <;> simp
        rw [hden]
    have hsplit : (∑ t ∈ J, if z t = true then A else B) =
        (T.card : ℝ) * A + (U.card : ℝ) * B := by
      calc
        _ = ∑ t ∈ J, ((if z t = true then A else 0) +
            (if ¬ z t = true then B else 0)) := by
              apply Finset.sum_congr rfl
              intro t _
              by_cases h : z t = true <;> simp [h]
        _ = (∑ _t ∈ T, A) + ∑ _t ∈ U, B := by
          rw [Finset.sum_add_distrib]
          simp only [T, U, Finset.sum_filter]
        _ = _ := by simp only [Finset.sum_const, nsmul_eq_mul]
    have hA : A = Real.log p⁻¹ / Real.log 2 := by
      dsimp only [A, p, Real.logb]
      rw [inv_div]
    have hB : B = Real.log q⁻¹ / Real.log 2 := by
      dsimp only [B, q, Real.logb]
      rw [inv_div]
    have hT : (J.card : ℝ) * p = (T.card : ℝ) := by
      dsimp only [p]
      rw [mul_comm, div_mul_cancel₀ _ hne]
    have hU : (J.card : ℝ) * q = (U.card : ℝ) := by
      dsimp only [q]
      rw [mul_comm, div_mul_cancel₀ _ hne]
    calc
      _ = ∑ t ∈ J, if z t = true then A else B :=
        Finset.sum_congr rfl hterm
      _ = _ := hsplit
      _ = _ := by
        rw [hp, hA, hB, ← hT, ← hU, hq]
        unfold Real.binEntropy
        ring

/-- Filtering the same sample by the same predicate is independent
of the two decisions used to implement that predicate. -/
private theorem binaryFilter_decidable_eq (I : Finset ℕ) (P : ℕ → Prop)
    (d e : DecidablePred P) :
    @Finset.filter ℕ P d I = @Finset.filter ℕ P e I :=
  @Finset.filter_congr_decidable ℕ I P d e

/-- The literal empirical conditional entropy is the mean of the
Bernoulli entropies of the observed context fibers. -/
theorem conditionalBits_binary_fibers {D : Type*} (z : ℕ → Bool)
    (c : ℕ → D) (N : ℕ) :
    conditionalBits z c N =
      (∑ t ∈ Finset.Icc 1 N,
        Real.binEntropy (empiricalFiberMean (Finset.Icc 1 N)
          (binaryMaskValue z) c (c t)) / Real.log 2) / (N : ℝ) := by
  let I := Finset.Icc 1 N
  let f : ℕ → ℝ := fun t => Real.logb 2
    (((I.filter (fun u => c u = c t)).card : ℝ) /
      (I.filter (fun u => c u = c t ∧ z u = z t)).card)
  let g : D → ℝ := fun d =>
    Real.binEntropy (empiricalFiberMean I (binaryMaskValue z) c d) / Real.log 2
  have hF : conditionalBits z c N = (∑ t ∈ I, f t) / (N : ℝ) := by
    unfold conditionalBits
    apply congrArg (fun u : ℝ => u / (N : ℝ))
    apply Finset.sum_congr rfl
    intro t _
    apply congrArg (Real.logb 2)
    apply congrArg₂ (fun A B : Finset ℕ => (A.card : ℝ) / (B.card : ℝ)) <;>
      exact binaryFilter_decidable_eq _ _ _ _
  suffices hsum : (∑ t ∈ I, f t) = ∑ t ∈ I, g (c t) from
    hF.trans (congrArg (fun u : ℝ => u / (N : ℝ)) hsum)
  have hL : (∑ d ∈ I.image c, ∑ t ∈ I.filter (fun t => c t = d), f t) =
      ∑ t ∈ I, f t :=
    Finset.sum_fiberwise_of_maps_to (s := I) (t := I.image c)
      (fun t ht => Finset.mem_image.mpr ⟨t, ht, rfl⟩) f
  have hR : (∑ d ∈ I.image c, ∑ t ∈ I.filter (fun t => c t = d), g (c t)) =
      ∑ t ∈ I, g (c t) :=
    Finset.sum_fiberwise_of_maps_to (s := I) (t := I.image c)
      (fun t ht => Finset.mem_image.mpr ⟨t, ht, rfl⟩) (fun t => g (c t))
  rw [← hL, ← hR]
  apply Finset.sum_congr rfl
  intro d _
  calc
    _ = ((I.filter (fun t => c t = d)).card : ℝ) * g d :=
      binaryFiber_entropy_sum I z c d
    _ = ∑ _t ∈ I.filter (fun t => c t = d), g d := by
      simp only [Finset.sum_const, nsmul_eq_mul]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro t ht
      rw [(Finset.mem_filter.mp ht).2]

/-- A binary conditional squared error equals the sum of the
Bernoulli variances of the observed context fibers. -/
theorem binaryFiberVariance_sum {D : Type*} (I : Finset ℕ)
    (z : ℕ → Bool) (c : ℕ → D) :
    empiricalFiberSquaredError I (binaryMaskValue z) c =
      ∑ t ∈ I, empiricalFiberMean I (binaryMaskValue z) c (c t) *
        (1 - empiricalFiberMean I (binaryMaskValue z) c (c t)) := by
  let v := binaryMaskValue z
  let m := empiricalFiberMean I v c
  change empiricalFiberSquaredError I v c = ∑ t ∈ I, m (c t) * (1 - m (c t))
  have hzero := empiricalCentered_weighted_sum I v c (fun d => 1 - m d)
  change (∑ t ∈ I, (v t - m (c t)) * (1 - m (c t))) = 0 at hzero
  calc
    _ = ∑ t ∈ I, (v t - m (c t)) * v t :=
      (empiricalCentered_self_correlation I v c).symm
    _ = ∑ t ∈ I, v t * (1 - m (c t)) := by
      apply Finset.sum_congr rfl
      intro t _
      have hv : v t = 0 ∨ v t = 1 := by
        by_cases h : z t = true
        · right
          simp [v, binaryMaskValue, h]
        · left
          simp [v, binaryMaskValue, h]
      rcases hv with hv | hv
      · simp only [hv, mul_zero, zero_mul]
      · simp only [hv, mul_one, one_mul]
    _ = (∑ t ∈ I, (v t - m (c t)) * (1 - m (c t))) +
        ∑ t ∈ I, m (c t) * (1 - m (c t)) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun t _ => by ring)
    _ = _ := by rw [hzero, zero_add]

private theorem binarySample_card (N : ℕ) : (Finset.Icc 1 N).card = N := by
  simp

/-- The finite conditional entropy in bits never exceeds one. -/
theorem conditionalBits_bool_le_one {D : Type*} (z : ℕ → Bool)
    (c : ℕ → D) (N : ℕ) : conditionalBits z c N ≤ 1 := by
  rw [conditionalBits_binary_fibers]
  by_cases hN : N = 0
  · subst N
    simp
  · have hn : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
    apply (div_le_one hn).mpr
    calc
      _ ≤ ∑ _t ∈ Finset.Icc 1 N, (1 : ℝ) := by
        apply Finset.sum_le_sum
        intro t _
        exact (div_le_one (Real.log_pos (by norm_num : (1 : ℝ) < 2))).mpr
          (Real.binEntropy_le_log_two)
      _ = _ := by simp only [Finset.sum_const, nsmul_eq_mul, mul_one, binarySample_card]

/-- The square of the empirical conditional entropy is at most four
times the normalized empirical conditional variance. -/
theorem conditionalBits_sq_le_binaryVariance {D : Type*} (z : ℕ → Bool)
    (c : ℕ → D) (N : ℕ) :
    (conditionalBits z c N)^2 ≤
      4 * (empiricalFiberSquaredError (Finset.Icc 1 N) (binaryMaskValue z) c / (N : ℝ)) := by
  let I := Finset.Icc 1 N
  let p : ℕ → ℝ := fun t => empiricalFiberMean I (binaryMaskValue z) c (c t)
  let V := empiricalFiberSquaredError I (binaryMaskValue z) c
  have hp (t : ℕ) (_ht : t ∈ I) : 0 ≤ p t ∧ p t ≤ 1 :=
    empiricalFiberMean_unit I (binaryMaskValue z) c
      (fun s _ => binaryMaskValue_unit z s) (c t)
  have h := bernoulliEntropyBits_sum_sq_le I p hp
  have hV : V = ∑ t ∈ I, p t * (1 - p t) := binaryFiberVariance_sum I z c
  have hI : I.card = N := binarySample_card N
  rw [← hV, hI] at h
  rw [conditionalBits_binary_fibers]
  change ((∑ t ∈ I, Real.binEntropy (p t) / Real.log 2) / (N : ℝ))^2 ≤
    4 * (V / (N : ℝ))
  by_cases hN : N = 0
  · simp [hN]
  · have hn : (N : ℝ) ≠ 0 := by exact_mod_cast hN
    calc
      _ = (∑ t ∈ I, Real.binEntropy (p t) / Real.log 2)^2 / (N : ℝ)^2 :=
        div_pow _ _ _
      _ ≤ (4 * (N : ℝ) * V) / (N : ℝ)^2 :=
        div_le_div_of_nonneg_right h (sq_nonneg _)
      _ = ((4 * V) * (N : ℝ)) / ((N : ℝ) * (N : ℝ)) := by
        rw [pow_two, show 4 * (N : ℝ) * V = (4 * V) * (N : ℝ) by ring]
      _ = (4 * V) / (N : ℝ) := mul_div_mul_right _ _ hn
      _ = _ := by rw [mul_div_assoc]

/-- The normalized conditional variance for the given past context
uses the same sample interval as the conditional entropy. -/
def binaryPastVariance (z : ℕ → Bool) (C : PastContext) (N : ℕ) : ℝ :=
  empiricalFiberSquaredError (Finset.Icc 1 N) (binaryMaskValue z) (C.observe z N) / (N : ℝ)

/-- Positive affine-past entropy gives the exact quadratic lower
bound on the upper limiting conditional variance of each context. -/
theorem pastEntropy_sq_le_binaryPastVariance (z : ℕ → Bool) (C : PastContext) :
    (pastEntropy z)^2 / 4 ≤ limsup (binaryPastVariance z C) atTop := by
  let H (N : ℕ) := conditionalBits z (C.observe z N) N
  let V := binaryPastVariance z C
  let η := pastEntropy z
  change η^2 / 4 ≤ limsup V atTop
  have hη : 0 ≤ η := boolPastEntropy_nonnegative z
  have hHlow : ∀ N, 0 ≤ H N := fun N => conditionalBits_nonnegative z (C.observe z N) N
  have hHlower : (atTop : Filter ℕ).IsBoundedUnder (· ≥ ·) H :=
    Filter.isBoundedUnder_of ⟨0, hHlow⟩
  have hVlow (N : ℕ) : 0 ≤ V N :=
    div_nonneg (empiricalFiberSquaredError_nonneg _ _ _) (Nat.cast_nonneg _)
  have hVup (N : ℕ) : V N ≤ 1 / 4 := by
    by_cases hN : N = 0
    · subst N
      simp [V, binaryPastVariance]
    · have hn : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
      change empiricalFiberSquaredError (Finset.Icc 1 N) (binaryMaskValue z)
        (C.observe z N) / (N : ℝ) ≤ 1 / 4
      apply (div_le_iff₀ hn).mpr
      have H' : empiricalFiberSquaredError (Finset.Icc 1 N) (binaryMaskValue z)
          (C.observe z N) ≤ ((Finset.Icc 1 N).card : ℝ) / 4 := by
        calc
          _ ≤ ∑ t ∈ Finset.Icc 1 N, (binaryMaskValue z t - (1 / 2 : ℝ)) ^ 2 :=
            empiricalFiberSquaredError_le_predictor (Finset.Icc 1 N)
              (binaryMaskValue z) (C.observe z N) (fun _ => 1 / 2)
          _ = ∑ _t ∈ Finset.Icc 1 N, (1 / 4 : ℝ) := by
            apply Finset.sum_congr rfl
            intro t _
            by_cases ht : z t = true <;> norm_num [binaryMaskValue, ht]
          _ = _ := by
            simp only [Finset.sum_const, nsmul_eq_mul]
            ring
      rw [binarySample_card] at H'
      exact H'.trans_eq (by ring)
  have hVbounded : (atTop : Filter ℕ).IsBoundedUnder (· ≤ ·) V :=
    Filter.isBoundedUnder_of ⟨1 / 4, hVup⟩
  have hVlim : 0 ≤ limsup V atTop :=
    le_limsup_of_frequently_le (Eventually.of_forall hVlow).frequently hVbounded
  have hEntLim (D : PastContext) :
      0 ≤ limsup (fun N => conditionalBits z (D.observe z N) N) atTop :=
    le_limsup_of_frequently_le
      (Eventually.of_forall (fun N => conditionalBits_nonnegative z (D.observe z N) N)).frequently
      (Filter.isBoundedUnder_of ⟨1, fun N => conditionalBits_bool_le_one z (D.observe z N) N⟩)
  have hbdd : BddBelow (Set.range (fun D : PastContext =>
      limsup (fun N => conditionalBits z (D.observe z N) N) atTop)) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨D, rfl⟩
    exact hEntLim D
  have hηH : η ≤ limsup H atTop := ciInf_le hbdd C
  apply le_of_not_gt
  intro hlt
  obtain ⟨r, hr, hr'⟩ := exists_between hlt
  have hrpos : 0 < r := hVlim.trans_lt hr
  let a := Real.sqrt (4 * r)
  have ha : 0 ≤ a := Real.sqrt_nonneg _
  have haSq : a^2 = 4 * r :=
    Real.sq_sqrt (mul_nonneg (by norm_num) hrpos.le)
  have hgap : 4 * r < η^2 := by
    simpa only [mul_comm (4 : ℝ) r] using
      (lt_div_iff₀ (by norm_num : (0 : ℝ) < 4)).mp hr'
  have halt : a < η := by
    apply lt_of_not_ge
    intro hle
    have hs : η^2 ≤ a^2 := by
      simpa only [pow_two] using mul_le_mul hle hle hη ha
    rw [haSq] at hs
    exact (not_le_of_gt hgap) hs
  have hfreq : ∃ᶠ N in atTop, a < H N :=
    frequently_lt_of_lt_limsup hHlower.isCobounded_flip (halt.trans_le hηH)
  have hevent : ∀ᶠ N in atTop, V N < r :=
    eventually_lt_of_limsup_lt hr hVbounded
  obtain ⟨N, hHN, hVN⟩ := (hfreq.and_eventually hevent).exists
  have hpos : 0 < H N := ha.trans_lt hHN
  have hsq : a^2 < (H N)^2 := by
    calc
      _ = a * a := pow_two _
      _ ≤ a * H N := mul_le_mul_of_nonneg_left hHN.le ha
      _ < H N * H N := mul_lt_mul_of_pos_right hHN hpos
      _ = _ := (pow_two _).symm
  have hfinite : (H N)^2 ≤ 4 * V N :=
    conditionalBits_sq_le_binaryVariance z (C.observe z N) N
  have Hbad := hsq.trans_le hfinite
  rw [haSq] at Hbad
  exact (not_lt_of_ge (mul_le_mul_of_nonneg_left hVN.le (by norm_num : (0 : ℝ) ≤ 4))) Hbad

/-- The same quadratic lower bound survives the infimum over all
finite affine-past contexts. -/
theorem pastEntropy_sq_le_binaryVariance_infimum (z : ℕ → Bool) :
    (pastEntropy z)^2 / 4 ≤
      ⨅ C : PastContext, limsup (binaryPastVariance z C) atTop := by
  letI : Nonempty PastContext := ⟨⟨[], 1, by decide, ∅, by simp⟩⟩
  exact le_ciInf (pastEntropy_sq_le_binaryPastVariance z)

end
end Agafonov.Algthermo

#print axioms Agafonov.Algthermo.conditionalBits_binary_fibers
#print axioms Agafonov.Algthermo.binaryFiberVariance_sum
#print axioms Agafonov.Algthermo.conditionalBits_bool_le_one
#print axioms Agafonov.Algthermo.conditionalBits_sq_le_binaryVariance
#print axioms Agafonov.Algthermo.pastEntropy_sq_le_binaryPastVariance
#print axioms Agafonov.Algthermo.pastEntropy_sq_le_binaryVariance_infimum

