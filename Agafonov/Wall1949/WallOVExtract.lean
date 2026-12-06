module
public import Agafonov.Wall1949.WallOVSquare
public import Mathlib.Data.Nat.Pairing
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Order.Filter.Finite
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Tactic.Choose
@[expose] public section

/-!
# Common sample points for Wall's class V

Probabilities supported on a common compact set with convergent linear second moments suffice to
find one point on a compact set where countably many centered averages vanish.
Only finitely many square constraints are used before choosing each probability.
No limit measure is constructed.
-/

open Filter MeasureTheory Topology
open scoped BigOperators

namespace Agafonov.Wall1949

noncomputable section

private def avg (X : ℕ → ℝ → ℂ) (N : ℕ) (y : ℝ) : ℂ :=
  (∑ j ∈ Finset.range N, X (j + 1) y) / (N : ℂ)

private def energy (X : ℕ → ℝ → ℂ) (N : ℕ) (y : ℝ) : ℝ :=
  ‖∑ j ∈ Finset.range N, X (j + 1) y‖ ^ 2

private theorem energy_integrable (K : Set ℝ) (hK : IsCompact K)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : μ K = 1)
    (X : ℕ → ℝ → ℂ) (hX : ∀ j, Continuous (X j))
    (M : ℝ) (hM : ∀ j y, y ∈ K → ‖X j y‖ ≤ M) (N : ℕ) :
    Integrable (energy X N) μ := by
  have hc : Continuous (energy X N) := by
    unfold energy
    fun_prop
  have hfull : ∀ᵐ y ∂μ, y ∈ K := by
    have hcompl : μ Kᶜ = 0 := by rw [measure_compl hK.isClosed.measurableSet (by simp), hμ]; simp
    exact ae_iff.mpr hcompl
  refine Integrable.mono' (μ := μ) (integrable_const (((N : ℝ) * |M|) ^ 2))
    hc.aestronglyMeasurable ?_
  filter_upwards [hfull] with y hy
  have hs : ‖∑ j ∈ Finset.range N, X (j + 1) y‖ ≤ (N : ℝ) * |M| := by
    calc
      _ ≤ ∑ j ∈ Finset.range N, ‖X (j + 1) y‖ := norm_sum_le _ _
      _ ≤ ∑ _j ∈ Finset.range N, |M| :=
        Finset.sum_le_sum fun j _ => (hM (j + 1) y hy).trans (le_abs_self M)
      _ = (N : ℝ) * |M| := by simp
  unfold energy
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (norm_nonneg _) hs 2

private theorem square_bad_bound (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (X : ℕ → ℝ → ℂ) (s : ℕ) (ε B : ℝ) (hs : 0 < s) (hε : 0 < ε)
    (hi : Integrable (energy X (s ^ 2)) μ)
    (hB : ∫ y, energy X (s ^ 2) y ∂μ ≤ B * (s : ℝ) ^ 2) :
    μ.real {y | ε < ‖avg X (s ^ 2) y‖} ≤ B / (ε ^ 2 * (s : ℝ) ^ 2) := by
  let N := s ^ 2
  have hN : (0 : ℝ) < N := by
    dsimp [N]
    exact_mod_cast (pow_pos hs 2)
  let E : Set ℝ := {y | (ε * (N : ℝ)) ^ 2 ≤ energy X N y}
  have hsub : {y | ε < ‖avg X N y‖} ⊆ E := by
    intro y hy
    change ε < ‖avg X N y‖ at hy
    rw [avg, norm_div, Complex.norm_natCast] at hy
    exact pow_le_pow_left₀ (mul_nonneg hε.le hN.le)
      ((lt_div_iff₀ hN).mp hy).le 2
  have hm := mul_meas_ge_le_integral_of_nonneg
    (μ := μ) (Eventually.of_forall (fun y => show 0 ≤ energy X N y from sq_nonneg _))
    hi ((ε * (N : ℝ)) ^ 2)
  change (ε * (N : ℝ)) ^ 2 * μ.real E ≤ _ at hm
  have hp : 0 < (ε * (N : ℝ)) ^ 2 := by positivity
  have hc : (N : ℝ) = (s : ℝ) ^ 2 := by simp [N]
  change μ.real {y | ε < ‖avg X N y‖} ≤ _
  calc
    _ ≤ μ.real E := measureReal_mono hsub
    _ ≤ (B * (s : ℝ) ^ 2) / ((ε * (N : ℝ)) ^ 2) := by
      apply (le_div_iff₀ hp).2
      rw [mul_comm (μ.real E)]
      exact hm.trans hB
    _ = B / (ε ^ 2 * (s : ℝ) ^ 2) := by
      rw [hc]
      have hs' : (0 : ℝ) < s := by exact_mod_cast hs
      field_simp [ne_of_gt hs', ne_of_gt hε]

private theorem sum_differences (f : ℕ → ℝ) (Q : ℕ) :
    (∑ k ∈ Finset.range Q, (f k - f (k + 1))) = f 0 - f Q := by
  induction Q with
  | zero => simp
  | succ Q ih =>
      rw [Finset.sum_range_succ, ih]
      ring

private noncomputable def weight (i : ℕ) : ℝ :=
  1 / (2 * ((i : ℝ) + 1) * ((i : ℝ) + 2))

private theorem weight_pos (i : ℕ) : 0 < weight i := by
  unfold weight
  positivity

private theorem weight_sum (I : ℕ) :
    (∑ i ∈ Finset.range I, weight i) ≤ 1 / 2 := by
  have h (i : ℕ) : weight i =
      1 / (2 * ((i : ℝ) + 1)) - 1 / (2 * (((i + 1 : ℕ) : ℝ) + 1)) := by
    unfold weight
    push_cast
    have h₁ : (i : ℝ) + 1 ≠ 0 := ne_of_gt (by positivity)
    have h₂ : (i : ℝ) + 1 + 1 ≠ 0 := ne_of_gt (by positivity)
    have h₃ : (i : ℝ) + 2 ≠ 0 := ne_of_gt (by positivity)
    field_simp [h₁, h₂, h₃]
    ring
  simp_rw [h]
  rw [sum_differences]
  push_cast
  have hz : (0 : ℝ) ≤ 1 / (2 * ((I : ℝ) + 1)) := by positivity
  linarith

private noncomputable def cap (L k : ℕ) : ℝ := (L : ℝ) / (max L k : ℕ)

private theorem cap_drop (L k : ℕ) : 0 ≤ cap L k - cap L (k + 1) := by
  unfold cap
  by_cases h : max L k = 0
  · have hL : L = 0 := Nat.eq_zero_of_le_zero (h ▸ le_max_left L k)
    simp [hL]
  · have hm : 0 < max L k := Nat.pos_of_ne_zero h
    have hp : (0 : ℝ) < (max L k : ℕ) := by exact_mod_cast hm
    have hq : ((max L k : ℕ) : ℝ) ≤ (max L (k + 1) : ℕ) := by
      exact_mod_cast (max_le_max (le_refl L) (Nat.le_succ k))
    exact sub_nonneg.mpr (div_le_div_of_nonneg_left (Nat.cast_nonneg _) hp hq)

private theorem cap_bound (L k : ℕ) (hL : 0 < L) (hk : L ≤ k)
    (ε B a : ℝ) (hε : 0 < ε) (ha : 0 < a)
    (hcut : 2 * B / (ε ^ 2 * a) ≤ (L : ℝ)) :
    B / (ε ^ 2 * (k : ℝ) ^ 2) ≤ a * (cap L k - cap L (k + 1)) := by
  have hkR : (0 : ℝ) < k := by exact_mod_cast (hL.trans_le hk)
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr (ne_of_gt (hL.trans_le hk)))
  have hk2 : 0 < (k : ℝ) + 1 := by positivity
  have hεa : 0 < ε ^ 2 * a := by positivity
  have hBC : B / ε ^ 2 ≤ a * (L : ℝ) / 2 := by
    have hc := (div_le_iff₀ hεa).mp hcut
    apply (div_le_iff₀ (by positivity : 0 < ε ^ 2)).2
    calc
      B ≤ ((L : ℝ) * (ε ^ 2 * a)) / 2 := by linarith only [hc]
      _ = _ := by ring
  have hc : cap L k - cap L (k + 1) = (L : ℝ) / ((k : ℝ) * ((k : ℝ) + 1)) := by
    unfold cap
    rw [max_eq_right hk, max_eq_right (hk.trans (Nat.le_succ k))]
    push_cast
    field_simp [ne_of_gt hkR, ne_of_gt hk2]
    ring
  have hd : (k : ℝ) * ((k : ℝ) + 1) ≤ 2 * (k : ℝ) ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_left hk1 hkR.le]
  calc
    _ = (B / ε ^ 2) / (k : ℝ) ^ 2 := by rw [div_div]
    _ ≤ (a * (L : ℝ) / 2) / (k : ℝ) ^ 2 :=
      div_le_div_of_nonneg_right hBC (sq_nonneg _)
    _ = (a * (L : ℝ)) / (2 * (k : ℝ) ^ 2) := by rw [div_div]
    _ ≤ (a * (L : ℝ)) / ((k : ℝ) * ((k : ℝ) + 1)) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hd
    _ = _ := by rw [hc, mul_div_assoc]

private theorem finite_rectangle (s : Finset (ℕ × ℕ)) :
    ∃ P Q : ℕ, ∀ j ∈ s, j.1 < P ∧ j.2 < Q := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, 0, by simp⟩
  | insert ij s hs ih =>
      obtain ⟨P, Q, h⟩ := ih
      refine ⟨max (ij.1 + 1) P, max (ij.2 + 1) Q, ?_⟩
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact ⟨(Nat.lt_succ_self _).trans_le (le_max_left _ _),
          (Nat.lt_succ_self _).trans_le (le_max_left _ _)⟩
      · exact ⟨(h j hj).1.trans_le (le_max_right _ _),
          (h j hj).2.trans_le (le_max_right _ _)⟩

/-- One sample in the common compact support makes every centered average
vanish, provided each limiting unnormalized second moment is linearly bounded. -/
theorem exists_common_centered_sample
    (K : Set ℝ) (hK : IsCompact K) (ν : ℕ → ProbabilityMeasure ℝ)
    (hν : ∀ k, (ν k : Measure ℝ) K = 1)
    (X : ℕ → ℕ → ℝ → ℂ) (m : ℕ → ℕ → ℂ)
    (hX : ∀ i j, Continuous (X i j))
    (hbound : ∀ i, ∃ M : ℝ, ∀ j y, y ∈ K → ‖X i j y - m i j‖ ≤ M)
    (M2 : ℕ → ℕ → ℝ)
    (hM2 : ∀ i, ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, M2 i N ≤ C * N)
    (hlim : ∀ i N, Tendsto (fun k =>
      ∫ y, ‖∑ j ∈ Finset.range N, (X i (j + 1) y - m i (j + 1))‖ ^ 2
        ∂(ν k : Measure ℝ)) atTop (nhds (M2 i N))) :
    ∃ y ∈ K, ∀ i, Tendsto (fun N : ℕ =>
      (∑ j ∈ Finset.range N, (X i (j + 1) y - m i (j + 1))) / (N : ℂ))
      atTop (nhds 0) := by
  classical
  choose M hM using hbound
  choose C hC hCN using hM2
  let Y i j y := X i j y - m i j
  have hY i j : Continuous (Y i j) := (hX i j).sub continuous_const
  let ε (p : ℕ) : ℝ := 1 / (((Nat.unpair p).2 : ℝ) + 1)
  have hpε p : 0 < ε p := by dsimp [ε]; positivity
  let B (p : ℕ) : ℝ := C (Nat.unpair p).1 + 1
  have largest (p : ℕ) :
      ∃ L : ℕ, 0 < L ∧ 2 * B p / (ε p ^ 2 * weight p) ≤ (L : ℝ) := by
    obtain ⟨L, hp⟩ := exists_nat_gt (max (0 : ℝ) (2 * B p / (ε p ^ 2 * weight p)))
    have hL : (0 : ℝ) < L := (le_max_left _ _).trans_lt hp
    exact ⟨L, by exact_mod_cast hL, ((le_max_right _ _).trans_lt hp).le⟩
  choose L hpL hpCut using largest
  let T (j : ℕ × ℕ) : Set ℝ :=
    if L j.1 ≤ j.2 then {y | ‖avg (Y (Nat.unpair j.1).1) (j.2 ^ 2) y‖ ≤ ε j.1}
    else Set.univ
  let bad (p s : ℕ) : Set ℝ := (T (p, s))ᶜ
  have hclosed (j : ℕ × ℕ) : IsClosed (T j) := by
    unfold T
    split_ifs
    · apply isClosed_le _ continuous_const
      unfold avg
      fun_prop
    · exact isClosed_univ
  have hfinite (s : Finset (ℕ × ℕ)) : (K ∩ ⋂ j ∈ s, T j).Nonempty := by
    obtain ⟨P, Q, hrect⟩ := finite_rectangle s
    have hmom (p k : ℕ) : ∀ᶠ t in atTop,
        ∫ y, energy (Y (Nat.unpair p).1) (k ^ 2) y ∂(ν t : Measure ℝ) ≤
          B p * (k : ℝ) ^ 2 := by
      by_cases hk : k = 0
      · subst k
        exact Eventually.of_forall fun t => by simp [energy]
      · have hkR : (0 : ℝ) < k := by exact_mod_cast (Nat.pos_of_ne_zero hk)
        have hcoeff : (0 : ℝ) < (k : ℝ) ^ 2 := by positivity
        have hCk := hCN (Nat.unpair p).1 (k ^ 2)
        push_cast at hCk
        have hlt : M2 (Nat.unpair p).1 (k ^ 2) < B p * (k : ℝ) ^ 2 := by
          dsimp [B]
          linarith only [hCk, hcoeff, show
            (C (Nat.unpair p).1 + 1) * (k : ℝ) ^ 2 =
              C (Nat.unpair p).1 * (k : ℝ) ^ 2 + (k : ℝ) ^ 2 by ring]
        filter_upwards [(hlim _ _).eventually (gt_mem_nhds hlt)] with t ht
        exact le_of_lt ht
    have hboth : ∀ᶠ t in atTop, ∀ p ∈ Finset.range P, ∀ k ∈ Finset.range Q,
        ∫ y, energy (Y (Nat.unpair p).1) (k ^ 2) y ∂(ν t : Measure ℝ) ≤
          B p * (k : ℝ) ^ 2 :=
      (eventually_all_finset _).2 fun p _ =>
        (eventually_all_finset _).2 fun k _ => hmom p k
    obtain ⟨t, ht⟩ := hboth.exists
    let μ : Measure ℝ := ν t
    let : IsProbabilityMeasure μ := by dsimp [μ]; infer_instance
    have hbad p (hp : p ∈ Finset.range P) k (hk : k ∈ Finset.range Q) :
        μ.real (bad p k) ≤ weight p * (cap (L p) k - cap (L p) (k + 1)) := by
      by_cases hcut : L p ≤ k
      · have hi := energy_integrable K hK μ (hν t) _ (hY (Nat.unpair p).1)
          _ (hM (Nat.unpair p).1) (k ^ 2)
        have hmk := square_bad_bound μ _ k (ε p) (B p) ((hpL p).trans_le hcut)
          (hpε p) hi (ht p hp k hk)
        have hbc := cap_bound (L p) k (hpL p) hcut (ε p) (B p) (weight p)
          (hpε p) (weight_pos p) (hpCut p)
        simpa [bad, T, hcut, Set.compl_ofPred, not_le] using hmk.trans hbc
      · have hh : 0 ≤ weight p * (cap (L p) k - cap (L p) (k + 1)) :=
          mul_nonneg (weight_pos p).le (cap_drop (L p) k)
        simpa [bad, T, hcut] using hh
    let badRow (p : ℕ) := ⋃ k ∈ Finset.range Q, bad p k
    let U := ⋃ p ∈ Finset.range P, badRow p
    have hrow p (hp : p ∈ Finset.range P) : μ.real (badRow p) ≤ weight p := by
      calc
        _ ≤ ∑ k ∈ Finset.range Q, μ.real (bad p k) :=
          measureReal_biUnion_finset_le _ _
        _ ≤ ∑ k ∈ Finset.range Q, weight p * (cap (L p) k - cap (L p) (k + 1)) :=
          Finset.sum_le_sum (hbad p hp)
        _ = weight p * (cap (L p) 0 - cap (L p) Q) := by
          rw [← Finset.mul_sum, sum_differences]
        _ ≤ weight p := by
          have h0 : cap (L p) 0 = 1 := by
            have hn : (L p : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt (hpL p))
            simp [cap, hn]
          have hn : 0 ≤ cap (L p) Q := by unfold cap; positivity
          rw [h0]
          simpa only [mul_one] using
            mul_le_mul_of_nonneg_left (sub_le_self 1 hn) (weight_pos p).le
    have hU : μ.real U ≤ 1 / 2 := calc
      _ ≤ ∑ p ∈ Finset.range P, μ.real (badRow p) := measureReal_biUnion_finset_le _ _
      _ ≤ ∑ p ∈ Finset.range P, weight p := Finset.sum_le_sum hrow
      _ ≤ _ := weight_sum P
    have hnot : ¬ K ⊆ U := by
      intro hsub
      have hKS : μ.real K = 1 := by simp [measureReal_def, μ, hν t]
      have hb := (measureReal_mono (μ := μ) hsub (measure_ne_top μ U)).trans hU
      rw [hKS] at hb
      linarith
    have hex : ∃ y, y ∈ K ∧ y ∉ U := by
      by_contra h
      apply hnot
      intro y hy
      by_contra hyU
      exact h ⟨y, hy, hyU⟩
    obtain ⟨y, hy, hyU⟩ := hex
    refine ⟨y, hy, Set.mem_iInter.2 fun j => Set.mem_iInter.2 fun hj => ?_⟩
    by_contra hyj
    obtain ⟨hp, hk⟩ := hrect j hj
    have hybad : y ∈ bad j.1 j.2 := by simpa [bad] using hyj
    apply hyU
    exact Set.mem_iUnion.2 ⟨j.1, Set.mem_iUnion.2 ⟨Finset.mem_range.mpr hp,
      Set.mem_iUnion.2 ⟨j.2, Set.mem_iUnion.2 ⟨Finset.mem_range.mpr hk, hybad⟩⟩⟩⟩
  obtain ⟨y, hy, hyT⟩ := hK.inter_iInter_nonempty T hclosed hfinite
  refine ⟨y, hy, fun i => ?_⟩
  have hSq : Tendsto (fun k : ℕ => avg (Y i) (k ^ 2) y) atTop (nhds 0) := by
    apply Metric.tendsto_atTop.2
    intro δ hδ
    obtain ⟨r, hr⟩ := exists_nat_gt (1 / δ)
    let p := Nat.pair i r
    have hp : Nat.unpair p = (i, r) := Nat.unpair_pair _ _
    have hr' : 1 / δ < (r : ℝ) + 1 := by linarith
    have hε' : ε p < δ := by
      simp only [ε, hp]
      have hrpos : 0 < (r : ℝ) + 1 := by positivity
      exact (div_lt_iff₀ hrpos).2 (by
        have := (div_lt_iff₀ hδ).1 hr'
        simpa [mul_comm] using this)
    refine ⟨L p, fun k hk => ?_⟩
    have ht := Set.mem_iInter.mp hyT (p, k)
    have hw : ‖avg (Y i) (k ^ 2) y‖ ≤ ε p := by
      simpa [T, hk, hp] using ht
    rw [dist_zero_right]
    exact hw.trans_lt hε'
  apply tendsto_average_of_square (fun j => Y i j y) (M i) (fun j => hM i j y hy)
  simpa only [avg, Nat.cast_pow] using hSq

end

end Agafonov.Wall1949
