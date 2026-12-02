import Agafonov.FSD.BHVCompressorEntropy
import Agafonov.Kamae1973.SectionFiveEntropyContinuity
import Agafonov.ResetMixtureLaw

/-!
# Grouping equally long aligned blocks

Bourke, Hitchcock and Vinodchandran (2005), Lemma 5.8. On the same
input prefix the law of the individual blocks is the average of the
coordinate laws of a grouped block. Bounding the joint entropy by
cross-entropy against the product of that average gives the grouping
inequality.
-/

namespace Agafonov.FSD.BHV

open Filter Topology
open scoped BigOperators
open Agafonov.Algthermo.Storage (kernelSampleLaw logScore_le_empirical)
open Agafonov.Kamae1973 (finiteLOne IsFiniteProbabilityLaw
  tendsto_finiteLawEntropy_sub_zero_of_lOne)

noncomputable section

private theorem sample_mean {A I : Type*} [Fintype A] (s : Finset I)
    (x : I → A) (f : A → ℝ) :
    (∑ a, kernelSampleLaw s x a * f a) =
      (∑ i ∈ s, f (x i)) / (s.card : ℝ) := by
  classical
  have hs : (∑ a : A, ∑ _i ∈ s.filter (fun i => x i = a), f a) =
      ∑ i ∈ s, f (x i) := Finset.sum_fiberwise' s x f
  unfold kernelSampleLaw
  rw [← hs, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_const, nsmul_eq_mul]
  ring

private theorem sample_nonneg {A I : Type*} (s : Finset I) (x : I → A) (a : A) :
    0 ≤ kernelSampleLaw s x a :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

private theorem sample_support {A I : Type*} (s : Finset I)
    (x : I → A) (a : A) (h : 0 < kernelSampleLaw s x a) :
    ∃ i ∈ s, x i = a := by
  classical
  unfold kernelSampleLaw at h
  have hcard : 0 < (s.filter (fun i => x i = a)).card := by
    by_contra! hn
    have hz : (s.filter (fun i => x i = a)).card = 0 := Nat.eq_zero_of_le_zero hn
    rw [hz, Nat.cast_zero, zero_div] at h
    exact (lt_irrefl _ h)
  obtain ⟨i, hi⟩ := Finset.card_pos.mp hcard
  obtain ⟨hi, he⟩ := Finset.mem_filter.mp hi
  exact ⟨i, hi, he⟩

private theorem sample_pos {A I : Type*} {s : Finset I} (x : I → A)
    {i : I} (hi : i ∈ s) :
    0 < kernelSampleLaw s x (x i) := by
  classical
  unfold kernelSampleLaw
  exact div_pos (Nat.cast_pos.mpr (Finset.card_pos.mpr
      ⟨i, Finset.mem_filter.mpr ⟨hi, rfl⟩⟩))
    (Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨i, hi⟩))

private theorem sample_total (S : Sequence) (l n : ℕ) :
    (∑ u, kernelSampleLaw (Finset.range (n + 1)) (observedBlock S l) u) = 1 := by
  let P := empiricalBlockLaw (fun i => encodeBit (S i)) l n
  simp_rw [← empirical_probability_eq_kernel]
  rw [(blockWordEquiv 2 l).symm.sum_comp]
  exact P.sum_eq_one

private theorem group_coordinate (S : Sequence) (k l j : ℕ) (i : Fin k) :
    resetMicroblock (observedBlock S (k * l) j) i =
      observedBlock S l (j * k + i) := by
  funext t
  change encodeBit (S (j * (k * l) + (t.val + l * i.val))) =
    encodeBit (S ((j * k + i.val) * l + t.val))
  congr 2
  ring

private theorem sum_range_grouped (f : ℕ → ℝ) (m k : ℕ) :
    (∑ i ∈ Finset.range (m * k), f i) =
      ∑ j ∈ Finset.range m, ∑ i : Fin k, f (j * k + i) := by
  have h (j : ℕ) :
      (∑ i : Fin k, f (j * k + i)) = ∑ i ∈ Finset.range k, f (j * k + i) :=
    Fin.sum_univ_eq_sum_range (fun i => f (j * k + i)) k
  simp_rw [h]
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.succ_mul, Finset.sum_range_add, ih, Finset.sum_range_succ]

/-- Replacing k consecutive l-blocks by one block cannot increase the
entropy per input letter on the same aligned prefix (Lemma 5.8). -/
theorem blockEntropyGrouping_holds : blockEntropyGroupingStatement := by
  intro S k l n hk hl
  let m := n + 1
  let n' := k * m - 1
  have hm : 0 < m := Nat.succ_pos n
  have hm' : n' + 1 = m * k := by
    dsimp only [n']
    rw [Nat.sub_add_cancel (Nat.mul_pos hk hm), Nat.mul_comm]
  let p := kernelSampleLaw (Finset.range m) (observedBlock S (k * l))
  let q := kernelSampleLaw (Finset.range (n' + 1)) (observedBlock S l)
  let Q := empiricalBlockLaw (fun i => encodeBit (S i)) l n'
  let v (u : Fin (k * l) → Fin 2) := ∏ i : Fin k, q (resetMicroblock u i)
  have hq (j : ℕ) (hj : j ∈ Finset.range m) (i : Fin k) :
      0 < q (resetMicroblock (observedBlock S (k * l) j) i) := by
    rw [group_coordinate]
    apply sample_pos
    rw [Finset.mem_range, hm']
    have hh := Nat.mul_le_mul_right k (Nat.succ_le_of_lt (Finset.mem_range.mp hj))
    rw [Nat.succ_mul] at hh
    have hi := i.isLt
    omega
  have hvsum : ∑ u, v u = 1 := by
    change (∑ u : Fin (k * l) → Fin 2, ∏ i : Fin k,
      kernelSampleLaw (Finset.range (n' + 1)) (observedBlock S l) (resetMicroblock u i)) = 1
    simp_rw [← empirical_probability_eq_kernel]
    exact reset_product_sum Q
  have hcross := logScore_le_empirical p v (sample_nonneg _ _)
    (fun u => Finset.prod_nonneg (fun i _ => sample_nonneg _ _ _))
    (sample_total S (k * l) n) hvsum.le (fun u hu => by
      obtain ⟨j, hj, rfl⟩ := sample_support _ _ u hu
      exact Finset.prod_pos (fun i _ => hq j hj i))
  have hmean : (∑ u, p u * Real.log (v u)) = (k : ℝ) * (∑ u, q u * Real.log (q u)) := by
    rw [show (∑ u, p u * Real.log (v u)) =
        (∑ j ∈ Finset.range m, Real.log (v (observedBlock S (k * l) j))) / (m : ℝ) by
      simpa only [Finset.card_range] using sample_mean (Finset.range m)
        (observedBlock S (k * l)) (fun u => Real.log (v u))]
    have hlog :
        (∑ j ∈ Finset.range m, Real.log (v (observedBlock S (k * l) j))) =
          ∑ j ∈ Finset.range m, ∑ i : Fin k,
            Real.log (q (observedBlock S l (j * k + i))) := by
      apply Finset.sum_congr rfl
      intro j hj
      dsimp only [v]
      rw [Real.log_prod (fun i _ => (hq j hj i).ne')]
      simp only [group_coordinate]
    rw [hlog, ← sum_range_grouped (fun j => Real.log (q (observedBlock S l j))) m k]
    have hsam := sample_mean (Finset.range (n' + 1)) (observedBlock S l) (fun u => Real.log (q u))
    simp only [Finset.card_range] at hsam
    change (∑ u, q u * Real.log (q u)) =
      (∑ j ∈ Finset.range (n' + 1), Real.log (q (observedBlock S l j))) /
        ((n' + 1 : ℕ) : ℝ) at hsam
    rw [hsam, hm', Nat.cast_mul]
    have hkR : (0 : ℝ) < k := Nat.cast_pos.mpr hk
    have hmR : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    field_simp
  rw [hmean] at hcross
  have hE :
      (empiricalBlockLaw (fun i => encodeBit (S i)) (k * l) n).entropyBits ≤
        (k : ℝ) * (empiricalBlockLaw (fun i => encodeBit (S i)) l n').entropyBits := by
    rw [entropy_eq_kernel, entropy_eq_kernel]
    change (-(∑ u, p u * Real.log (p u))) / Real.log 2 ≤
      (k : ℝ) * (-(∑ u, q u * Real.log (q u)) / Real.log 2)
    rw [← mul_div_assoc, ← neg_mul_eq_mul_neg]
    exact div_le_div_of_nonneg_right (neg_le_neg hcross) (Real.log_nonneg (by norm_num))
  change (empiricalBlockLaw _ (k * l) n).entropyBits / ((k * l : ℕ) : ℝ) ≤
    (empiricalBlockLaw _ l n').entropyBits / (l : ℝ)
  rw [Nat.cast_mul]
  have hkR : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hlR : (0 : ℝ) < l := Nat.cast_pos.mpr hl
  exact (div_le_iff₀ (mul_pos hkR hlR)).mpr (hE.trans_eq (by field_simp))

private theorem count_extension_le {b : ℕ} (x : ℕ → Fin b) (w : List (Fin b))
    (l m t : ℕ) :
    stepBlockCount x w l 0 m ≤ stepBlockCount x w l 0 (m + t) ∧
      stepBlockCount x w l 0 (m + t) ≤ stepBlockCount x w l 0 m + t := by
  induction t with
  | zero => simp only [Nat.add_zero, le_refl, and_self]
  | succ t ih =>
    rw [← Nat.add_assoc, stepBlockCount_succ]
    have h : blockIndicator x w (0 + (m + t) * l) ≤ 1 := by
      unfold blockIndicator
      split <;> omega
    omega

private theorem aligned_probability_difference (S : Sequence) (l m n : ℕ)
    (hmn : m ≤ n) (i : Fin (Fintype.card (Fin l → Fin 2))) :
    |(empiricalBlockLaw (fun j => encodeBit (S j)) l n).prob i -
      (empiricalBlockLaw (fun j => encodeBit (S j)) l m).prob i| ≤
      ((n - m : ℕ) : ℝ) / ((n : ℝ) + 1) := by
  let w := List.ofFn (blockWordEquiv 2 l i)
  let x := fun j => encodeBit (S j)
  let P := empiricalBlockLaw x l n
  let Q := empiricalBlockLaw x l m
  let u := stepBlockCount x w l 0 (n + 1)
  let v := stepBlockCount x w l 0 (m + 1)
  let t := n - m
  have hn : 0 < (n : ℝ) + 1 := by positivity
  have hm : 0 < (m : ℝ) + 1 := by positivity
  have ht : m + 1 + t = n + 1 := by dsimp [t]; omega
  have htc : (m : ℝ) + 1 + t = (n : ℝ) + 1 := by exact_mod_cast ht
  have hb := count_extension_le x w l (m + 1) t
  rw [ht] at hb
  have h₁ : (v : ℝ) ≤ u := by exact_mod_cast hb.1
  have h₂ : (u : ℝ) ≤ (v : ℝ) + t := by exact_mod_cast hb.2
  change |P.prob i - Q.prob i| ≤ (t : ℝ) / ((n : ℝ) + 1)
  have hQ : Q.prob i = (v : ℝ) / ((m : ℝ) + 1) := rfl
  have he : P.prob i - Q.prob i =
      ((u : ℝ) - v - (t : ℝ) * Q.prob i) / ((n : ℝ) + 1) := by
    change (u : ℝ) / ((n : ℝ) + 1) - Q.prob i = _
    have hv : ((m : ℝ) + 1) * Q.prob i = v := by rw [hQ, mul_div_cancel₀ _ hm.ne']
    apply (eq_div_iff hn.ne').mpr
    calc
      _ = (u : ℝ) - (((m : ℝ) + 1) * Q.prob i + (t : ℝ) * Q.prob i) := by
        rw [← htc]
        field_simp
      _ = _ := by rw [hv]; ring
  rw [he, abs_div, abs_of_pos hn]
  apply div_le_div_of_nonneg_right _ hn.le
  have hlo := mul_nonneg (Nat.cast_nonneg (α := ℝ) t) (Q.nonneg i)
  have hhi := mul_le_mul_of_nonneg_left (Q.prob_le_one i) (Nat.cast_nonneg (α := ℝ) t)
  rw [mul_one] at hhi
  exact abs_le.mpr ⟨by linarith only [h₁, hhi], by linarith only [h₂, hlo]⟩

private theorem entropyBits_eq_entropy {b : ℕ} (P : LetterDistribution b) :
    P.entropyBits = finiteLawEntropy P.prob / Real.log 2 := by
  simp only [LetterDistribution.entropyBits, finiteLawEntropy, Real.negMulLog,
    neg_mul, Finset.sum_neg_distrib]

/-- The complete-block entropy sample retains both limiting rates when its
number of blocks is restricted to positive multiples of k (Lemma 5.8). -/
theorem aligned_entropy_limits (S : Sequence) (l : ℕ) {k : ℕ} (hk : 0 < k) :
    let f (n : ℕ) := (empiricalBlockLaw (fun j => encodeBit (S j)) l n).entropyBits
    liminf (fun n => f (k * (n + 1) - 1)) atTop = liminf f atTop ∧
      limsup (fun n => f (k * (n + 1) - 1)) atTop = limsup f atTop := by
  let a (n : ℕ) := k * (n + 1) - 1
  let b (n : ℕ) := (n + 1) / k - 1
  let P := empiricalBlockLaw (fun j => encodeBit (S j)) l
  let f (n : ℕ) := (P n).entropyBits
  change liminf (f ∘ a) atTop = liminf f atTop ∧ limsup (f ∘ a) atTop = limsup f atTop
  have ha : Tendsto a atTop atTop := by
    simpa only [a, Function.comp_def, Nat.mul_comm k] using
      (tendsto_sub_atTop_nat 1).comp (aligned_horizons_tendsto hk)
  have hd : Tendsto (fun n : ℕ => n / k) atTop atTop := le_of_eq (map_div_atTop_eq_nat k hk)
  have hb : Tendsto b atTop atTop :=
    (tendsto_sub_atTop_nat 1).comp (hd.comp (tendsto_add_atTop_nat 1))
  have hgap : ∀ᶠ n : ℕ in atTop, a (b n) ≤ n ∧ n - a (b n) ≤ k := by
    filter_upwards [eventually_ge_atTop k] with n hn
    have hh : 0 < (n + 1) / k := (Nat.le_div_iff_mul_le hk).mpr (by omega)
    have hprod : 0 < k * ((n + 1) / k) := Nat.mul_pos hk hh
    have ha' : a (b n) + 1 = k * ((n + 1) / k) := by
      simp only [a, b, Nat.sub_add_cancel hh, Nat.sub_add_cancel hprod]
    have h := Nat.mod_add_div (n + 1) k
    have h' := Nat.mod_lt (n + 1) hk
    omega
  have hL : Tendsto (fun n => finiteLOne (P n).prob (P (a (b n))).prob) atTop (𝓝 0) := by
    have hmajor := (tendsto_const_div_atTop_nhds_zero_nat
        ((Fintype.card (Fin l → Fin 2) : ℝ) * k)).comp (tendsto_add_atTop_nat 1)
    apply squeeze_zero' (Eventually.of_forall (fun n => Agafonov.Kamae1973.finiteLOne_nonneg _ _))
      _ hmajor
    filter_upwards [hgap] with n hn
    unfold finiteLOne
    change (∑ i, |(P n).prob i - (P (a (b n))).prob i|) ≤ _
    calc
      _ ≤ ∑ _i : Fin (Fintype.card (Fin l → Fin 2)), (k : ℝ) / ((n : ℝ) + 1) := by
        apply Finset.sum_le_sum
        intro i _
        exact (aligned_probability_difference S l (a (b n)) n hn.1 i).trans
          (div_le_div_of_nonneg_right (by exact_mod_cast hn.2) (by positivity))
      _ = _ := by
        simp only [Function.comp_def, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, Nat.cast_add, Nat.cast_one, mul_div_assoc]
  have hP (n : ℕ) : IsFiniteProbabilityLaw (P n).prob := ⟨(P n).nonneg, (P n).sum_eq_one⟩
  have hRaw := tendsto_finiteLawEntropy_sub_zero_of_lOne
    (Eventually.of_forall hP) (Eventually.of_forall (fun n => hP (a (b n)))) hL
  have hrate : Tendsto (fun n => f n - f (a (b n))) atTop (𝓝 0) := by
    simpa only [f, entropyBits_eq_entropy, sub_div, zero_div] using
      hRaw.div_const (Real.log 2)
  have he : Tendsto (fun n => |f n - f (a (b n))|) atTop (𝓝 0) := by
    simpa only [abs_zero] using hrate.abs
  apply liminf_limsup_eq_of_aligned ha hb he _
    ⟨0, fun n => (empirical_entropy_bounds S l n).1⟩
    ⟨l, fun n => (empirical_entropy_bounds S l n).2⟩
  apply Eventually.of_forall
  intro n
  have hlo := neg_abs_le (f n - f (a (b n)))
  have hhi := le_abs_self (f n - f (a (b n)))
  exact ⟨by linarith only [hlo], by linarith only [hhi]⟩

/-- For both lower and upper rates, passing to a positive multiple of a
block length can only decrease the entropy rate (Lemma 5.8). -/
theorem blockEntropyMultiples_holds : blockEntropyMultiplesStatement := by
  intro S k l hk hl
  let f (n : ℕ) := (empiricalBlockLaw (fun j => encodeBit (S j)) (k * l) n).entropyBits
  let g (n : ℕ) := (empiricalBlockLaw (fun j => encodeBit (S j)) l n).entropyBits
  let a (n : ℕ) := k * (n + 1) - 1
  have hkR : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hlR : (0 : ℝ) < l := Nat.cast_pos.mpr hl
  have hf (n : ℕ) : f n ≤ (k : ℝ) * g (a n) + 0 := by
    have h := blockEntropyGrouping_holds S k l n hk hl
    change f n / ((k * l : ℕ) : ℝ) ≤ g (a n) / (l : ℝ) at h
    rw [Nat.cast_mul] at h
    have h' := (div_le_iff₀ (mul_pos hkR hlR)).mp h
    rw [← mul_assoc, mul_comm (g (a n) / (l : ℝ)) (k : ℝ), mul_assoc, div_mul_cancel₀ _ hlR.ne'] at h'
    simpa only [add_zero] using h'
  obtain ⟨hli, hls⟩ := limits_le_affine (f := f) (g := g ∘ a) hkR
    ⟨0, (k * l : ℕ), empirical_entropy_bounds S (k * l)⟩
    ⟨0, l, fun n => empirical_entropy_bounds S l (a n)⟩
    (Eventually.of_forall hf)
  obtain ⟨hgi, hgs⟩ := aligned_entropy_limits S l hk
  change liminf (g ∘ a) atTop = liminf g atTop at hgi
  change limsup (g ∘ a) atTop = limsup g atTop at hgs
  rw [hgi, add_zero] at hli
  rw [hgs, add_zero] at hls
  constructor
  · change liminf f atTop / ((k * l : ℕ) : ℝ) ≤ liminf g atTop / (l : ℝ)
    rw [Nat.cast_mul]
    apply (div_le_iff₀ (mul_pos hkR hlR)).mpr
    rw [← mul_assoc, mul_comm (liminf g atTop / (l : ℝ)) (k : ℝ), mul_assoc,
      div_mul_cancel₀ _ hlR.ne']
    exact hli
  · change limsup f atTop / ((k * l : ℕ) : ℝ) ≤ limsup g atTop / (l : ℝ)
    rw [Nat.cast_mul]
    apply (div_le_iff₀ (mul_pos hkR hlR)).mpr
    rw [← mul_assoc, mul_comm (limsup g atTop / (l : ℝ)) (k : ℝ), mul_assoc,
      div_mul_cancel₀ _ hlR.ne']
    exact hls

#print axioms blockEntropyGrouping_holds
#print axioms aligned_entropy_limits
#print axioms blockEntropyMultiples_holds

end
end Agafonov.FSD.BHV
