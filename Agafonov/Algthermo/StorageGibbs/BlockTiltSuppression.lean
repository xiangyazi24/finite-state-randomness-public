module
public import Agafonov.Algthermo.StorageGibbs.AlignedTilt
public import Agafonov.Algthermo.StorageGibbs.LinearTilt
public import Agafonov.Algthermo.StorageGibbs.SubstochasticCesaro
@[expose] public section

/-!
# Generic suppression from a separating block statistic

A fixed test with uniformly smaller hidden-state expectation than
reference expectation gives the nonmatching-class estimate needed
in *Gibbs-generic likelihood ratios*, §3.
-/

namespace Agafonov.Algthermo.StorageGibbs

open Algthermo Filter MeasureTheory Topology
open scoped BigOperators Matrix

noncomputable section

/-- A bounded block score separating the reference from every initial
hidden state gives exponential decay of the hidden likelihood. -/
theorem separatingScore_genericDecay {b d : ℕ}
    (hb : 0 < b) (μ : Measure (ℕ → Fin b)) [IsProbabilityMeasure μ]
    (hμ : MeasurePreserving (tapeShift 1) μ μ) (x : ℕ → Fin b) (hx : CylinderGeneric μ x)
    (D : ℝ) (hD : 1 ≤ D) (P : List (Fin b) → ℝ) (hPμ : P = cylinderProbability μ)
    (hP : ∀ w, 0 < P w) (hP₁ : ∀ w, P w ≤ 1)
    (hQB : ∀ u v, P u * P v / D ≤ P (u++v))
    (M : Fin b → Matrix (Fin d) (Fin d) ℝ) (hM : ∀ a i j, 0 ≤ M a i j)
    (hRow : ∀ i, (∑ a, ∑ j, M a i j) ≤ 1)
    (L : ℕ) (hL : 0 < L) (F : List (Fin b) → ℝ) (hF : ∀ w : Fin L → Fin b, F (List.ofFn w) ∈ Set.Icc 0 1)
    (m : ℝ) (hm : 0 ≤ m) (hHidden : ∀ i,
      (∑ w : Fin L → Fin b, stateEmissionMass M i (List.ofFn w) * F (List.ofFn w)) ≤ m)
    (hGap : m < ∑ w : Fin L → Fin b, P (List.ofFn w) * F (List.ofFn w)) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
      totalEmission M (prefixList x n) ≤ Real.exp (-c*n) * P (prefixList x n) := by
  let e := ∑ w : Fin L → Fin b, P (List.ofFn w) * F (List.ofFn w)
  have hpSum : (∑ w : Fin L → Fin b, P (List.ofFn w)) = 1 := by
    rw [hPμ, cylinderProbability_sum_of_generic hx]
  have he₁ : e ≤ 1 := by
    have h := Finset.sum_le_sum (s := Finset.univ) (fun w _ =>
      mul_le_mul_of_nonneg_left (hF w).2 (hP (List.ofFn w)).le)
    simpa only [mul_one,hpSum] using h
  let a := (m+e)/2
  have hme : m < e := hGap
  have hma : m < a := by dsimp only [a]; linarith only [hme]
  have hae : a < e := by dsimp only [a]; linarith only [hme]
  have ha : a ∈ Set.Icc (0:ℝ) 1 := ⟨hm.trans hma.le,hae.le.trans he₁⟩
  obtain ⟨t,ht,ht₁,hG⟩ := exists_positive_logLinearTilt (fun w : Fin L → Fin b => P (List.ofFn w))
    (fun w => F (List.ofFn w)) a (fun _ => (hP _).le) hpSum hF ha hae
  let H (w : List (Fin b)) := Real.log (1+t*(F w-a))
  let B := blockTiltMatrix M L H
  let r := 1-t*(a-m)
  have hr : 0 ≤ r := by
    have h₁ : a-m ≤ 1 := by linarith only [ha.2,hm]
    have h₂ := mul_le_mul_of_nonneg_left h₁ ht.le
    dsimp [r]
    linarith only [h₂,ht₁]
  have hr₁ : r < 1 := by
    dsimp [r]
    linarith only [mul_pos ht (sub_pos.mpr hma)]
  have hB₀ (i j : Fin d) : 0 ≤ B i j := by
    simp only [B,blockTiltMatrix,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
    exact Finset.sum_nonneg fun w _ =>
      mul_nonneg (Real.exp_pos _).le (emissionProduct_nonnegative M hM _ _ _)
  have hB (i : Fin d) : (∑ j, B i j) ≤ r := by
    simp only [B, blockTiltMatrix, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum]
    change (∑ w : Fin L → Fin b, Real.exp (H (List.ofFn w)) * stateEmissionMass M i (List.ofFn w)) ≤ r
    simp_rw [mul_comm (Real.exp _)]
    have hE (w : Fin L → Fin b) :
        Real.exp (H (List.ofFn w)) = 1+t*(F (List.ofFn w)-a) :=
      Real.exp_log (hG w).1
    simp_rw [hE]
    apply sum_linearTilt_le _ _ m a t (fun w => Finset.sum_nonneg fun j _ =>
      emissionProduct_nonnegative M hM _ i j)
      (emission_rows_sum_le_one M hM hRow L i) (hHidden i) ht
    have h := mul_le_mul_of_nonneg_left ha.2 ht.le
    linarith only [h,ht₁]
  have hpow (k : ℕ) (i : Fin d) : (∑ j, (B^k) i j) ≤ r^k := by
    induction k generalizing i with
    | zero => simp [Matrix.one_apply]
    | succ k ih =>
        rw [pow_succ,pow_succ r]
        exact matrix_rowSum_mul_le (fun i j => Matrix.pow_apply_nonneg hB₀ _ i j) ih hB hr i
  let z := ∑ u : Fin L → Fin b, P (List.ofFn u)*H (List.ofFn u)
  have hz : 0 < z := (hG (fun _ => ⟨0,hb⟩)).2.2
  have hbR : (0:ℝ) < b := by exact_mod_cast hb
  let ρ := 1 / (2*(b:ℝ))
  have hρ : 0 < ρ := by positivity
  have hsum (k : ℕ) :
      (∑ w : Fin (k*L) → Fin b, totalEmission M (List.ofFn w) *
        Real.exp (alignedScore L H k (List.ofFn w))) ≤ (d:ℝ)*r^k := by
    calc
      _ = ∑ i, ∑ j, (B^k) i j := by
        simp only [totalEmission, emissionMass, one_mul, Finset.sum_mul]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro i _
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro j _
        calc
          _ = (∑ w : Fin (k*L) → Fin b,
              Real.exp (alignedScore L H k (List.ofFn w)) • emissionProduct M (List.ofFn w)) i j := by
            rw [Matrix.sum_apply]
            exact Finset.sum_congr rfl fun w _ => by rw [Matrix.smul_apply, smul_eq_mul, mul_comm]
          _ = _ := congrArg (fun C : Matrix (Fin d) (Fin d) ℝ => C i j) (alignedTilt_sum_pow M L H k)
      _ ≤ ∑ _ : Fin d, r^k := Finset.sum_le_sum fun i _ => hpow k i
      _ = _ := by simp [nsmul_eq_mul]
  have hFexp (w : List (Fin b)) (hw : w.length = L) : Real.exp (H w) ≤ 3/2 := by
    obtain rfl := hw
    have hpos : 0 < 1+t*(F w-a) := by simpa only [List.ofFn_get] using (hG w.get).1
    change Real.exp (Real.log (1+t*(F w-a))) ≤ _
    rw [Real.exp_log hpos]
    simpa only [List.ofFn_get] using (hG w.get).2.1
  have hFloor (k : ℕ) :
      (∑ w : Fin (k*L) → Fin b, ρ^(k*L) * Real.exp (alignedScore L H k (List.ofFn w))) ≤
        (3/4 : ℝ)^k := by
    calc
      _ ≤ ∑ _ : Fin (k*L) → Fin b, ρ^(k*L) * (3/2 : ℝ)^k :=
        Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left
          (alignedTilt_exp_le L H (3/2) (by norm_num) hFexp k _ List.length_ofFn) (pow_nonneg hρ.le _)
      _ = (1/2 : ℝ)^(k*L) * (3/2 : ℝ)^k := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
          nsmul_eq_mul, Nat.cast_pow, ← mul_assoc, ← mul_pow]
        have h : (b:ℝ)*ρ = 1/2 := by dsimp [ρ]; field_simp [hbR.ne']
        rw [h]
      _ ≤ (1/2 : ℝ)^k * (3/2 : ℝ)^k := mul_le_mul_of_nonneg_right
        (pow_le_pow_of_le_one (by norm_num) (by norm_num)
          (Nat.le_mul_of_pos_right k hL)) (by positivity)
      _ = _ := by rw [← mul_pow]; norm_num
  have hlim : Tendsto (fun k : ℕ => (d:ℝ)*r^k+(3/4 : ℝ)^k) atTop (𝓝 0) := by
    simpa only [mul_zero, add_zero] using
      ((tendsto_pow_atTop_nhds_zero_of_lt_one hr hr₁).const_mul (d:ℝ)).add
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 3/4) (by norm_num))
  have hlarge : ∀ᶠ k : ℕ in atTop, Real.log D < (k:ℝ)*z := by
    have hNat : Tendsto (fun k : ℕ => (k:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
    exact ((tendsto_mul_const_atTop_of_pos hz).mpr hNat).eventually_gt_atTop (Real.log D)
  obtain ⟨k,hk,hBound⟩ := ((eventually_ge_atTop (1 : ℕ)).and
    ((hlim.eventually (gt_mem_nhds zero_lt_one)).and hlarge)).exists
  refine genericDecay_of_tilt hx P hPμ D ρ hD hρ hP hP₁ hQB
    (totalEmission M) (totalEmission_nonneg M hM) (totalEmission_append_le M hM)
    (k*L) (Nat.mul_pos (Nat.succ_le_iff.mp hk) hL) (fun w => alignedScore L H k (List.ofFn w)) ?_
  have hU : (∑ w : Fin (k*L) → Fin b, max (totalEmission M (List.ofFn w)) (ρ^(k*L)) *
        Real.exp (alignedScore L H k (List.ofFn w))) ≤ (d:ℝ)*r^k+(3/4 : ℝ)^k := by
    calc
      _ ≤ ∑ w : Fin (k*L) → Fin b, (totalEmission M (List.ofFn w) + ρ^(k*L)) *
          Real.exp (alignedScore L H k (List.ofFn w)) :=
        Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_right
          (max_le (le_add_of_nonneg_right (pow_nonneg hρ.le _))
            (le_add_of_nonneg_left (totalEmission_nonneg M hM _))) (Real.exp_pos _).le
      _ ≤ _ := by simp_rw [add_mul,Finset.sum_add_distrib]; exact add_le_add (hsum k) (hFloor k)
  have hAve : (∑ w : Fin (k*L) → Fin b, P (List.ofFn w) * alignedScore L H k (List.ofFn w)) =
      (k:ℝ)*z := by simpa only [z,hPμ] using alignedScore_expectation μ hμ L H k
  rw [hAve]
  linarith only [hU,hBound.1,hBound.2]

end

end Agafonov.Algthermo.StorageGibbs
