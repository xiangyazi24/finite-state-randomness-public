module
public import Agafonov.Algthermo.SelectedWindowNormality
public import Agafonov.Algthermo.NullKernelProgressions
public import Agafonov.Algthermo.PairProfileObservations
public import Agafonov.Algthermo.Affine.PastCoordinates
public import Agafonov.Kamae1973.SelectorCounts
@[expose] public section

/-!
# Counting clocks for physical rank patches

The validity test in KR §3.2 checks membership of each candidate target
and the exact difference of its counting clock from the scaled anchor
count. Counting-clock increments come from the mask symbols read between
successive affine addresses.
-/

namespace Agafonov.Algthermo.Affine

open Agafonov.Algthermo Filter Topology
open scoped BigOperators

/-- With a selected anchor and an unclipped rank query, the desired physical
address is characterized by range membership and an exact counting difference. -/
theorem rankCell_address_iff_count {e : ℕ → ℕ} (he : StrictMono e)
    (a : AffineForm) {t n m : ℕ} (ht : e t = n)
    (ha : (a.cell t : ℤ) = integerAddress a t) :
    m = e (a.cell t) ↔ Kamae1973.rangeIndicator e m = true ∧
      (Kamae1973.rangeOneCount e m : ℤ) -
        (a.slope : ℤ) * (Kamae1973.rangeOneCount e n : ℤ) = a.offset := by
  rw [← ht, Kamae1973.rangeIndicator_count_below he]
  constructor
  · intro hm
    subst m
    rw [Kamae1973.rangeIndicator_count_below he, ha, integerAddress]
    exact ⟨(Kamae1973.rangeIndicator_eq_true_iff e _).mpr ⟨a.cell t, rfl⟩, by omega⟩
  · rintro ⟨hm, hcount⟩
    obtain ⟨j, rfl⟩ := (Kamae1973.rangeIndicator_eq_true_iff e _).mp hm
    rw [Kamae1973.rangeIndicator_count_below he] at hcount
    unfold integerAddress at ha
    have hj : j = a.cell t := by omega
    exact congrArg e hj

/-- At a physical parameter, compare a target's selected count to the
scaled anchor count and the required output-rank offset. -/
noncomputable def rankCountClock (e : ℕ → ℕ) (anchor target query : AffineForm)
    (n : ℕ) : ℤ :=
  (Kamae1973.rangeOneCount e (target.cell n) : ℤ) -
    (query.slope : ℤ) * (Kamae1973.rangeOneCount e (anchor.cell n) : ℤ) - query.offset

/-- The physical candidate for a fixed query is correct precisely when it is
selected and the associated clock vanishes at its selected anchor. -/
theorem rankCountClock_valid_iff {e : ℕ → ℕ} (he : StrictMono e)
    (anchor target query : AffineForm) {t n : ℕ} (ht : e t = anchor.cell n)
    (hq : (query.cell t : ℤ) = integerAddress query t) :
    target.cell n = e (query.cell t) ↔
      Kamae1973.rangeIndicator e (target.cell n) = true ∧
        rankCountClock e anchor target query n = 0 := by
  rw [rankCell_address_iff_count he query ht hq]
  unfold rankCountClock
  exact and_congr_right (fun _ => sub_eq_zero.symm)

private theorem rankPatch_rangeOneCount_mono (e : ℕ → ℕ) :
    Monotone (Kamae1973.rangeOneCount e) := by
  intro m n hmn
  unfold Kamae1973.rangeOneCount
  apply Finset.card_le_card
  intro j hj
  obtain ⟨hjm, hsel⟩ := Finset.mem_filter.mp hj
  exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
    ((Finset.mem_range.mp hjm).trans_le hmn), hsel⟩

private theorem rankPatch_rangeOneCount_succ (e : ℕ → ℕ) (m : ℕ) :
    Kamae1973.rangeOneCount e (m + 1) =
      Kamae1973.rangeOneCount e m +
        (if Kamae1973.rangeIndicator e m = true then 1 else 0) := by
  classical
  unfold Kamae1973.rangeOneCount
  rw [Finset.range_add_one]
  by_cases h : Kamae1973.rangeIndicator e m = true <;> simp [Finset.filter_insert, h]

private theorem rankPatch_rangeOneCount_sum (e : ℕ → ℕ) (m d : ℕ) :
    (Kamae1973.rangeOneCount e (m + d) : ℤ) - (Kamae1973.rangeOneCount e m : ℤ) =
      ∑ j ∈ Finset.range d, if Kamae1973.rangeIndicator e (m + j) = true then 1 else 0 := by
  induction d with
  | zero => simp
  | succ d ih =>
      rw [Finset.sum_range_succ, show m + (d + 1) = (m + d) + 1 by omega,
        rankPatch_rangeOneCount_succ]
      by_cases h : Kamae1973.rangeIndicator e (m + d) = true <;>
        simp [h] at * <;> omega

private theorem integerAddress_succ_of_rankPatch (a : AffineForm) (n : ℕ) :
    integerAddress a (n + 1) = integerAddress a n + (a.slope : ℤ) := by
  unfold integerAddress
  push_cast
  ring

private theorem rankPatch_cell_step_bounds (a : AffineForm) (n : ℕ) :
    a.cell n ≤ a.cell (n + 1) ∧ a.cell (n + 1) ≤ a.cell n + a.slope := by
  have hp : (0 : ℤ) < a.slope := by exact_mod_cast a.positive
  change (integerAddress a n).toNat ≤ (integerAddress a (n + 1)).toNat ∧
    (integerAddress a (n + 1)).toNat ≤ (integerAddress a n).toNat + a.slope
  rw [integerAddress_succ_of_rankPatch]
  omega

private theorem rankPatch_count_step_bounds (e : ℕ → ℕ) (a : AffineForm) (n : ℕ) :
    0 ≤ (Kamae1973.rangeOneCount e (a.cell (n + 1)) : ℤ) -
      (Kamae1973.rangeOneCount e (a.cell n) : ℤ) ∧
    (Kamae1973.rangeOneCount e (a.cell (n + 1)) : ℤ) -
      (Kamae1973.rangeOneCount e (a.cell n) : ℤ) ≤ (a.slope : ℤ) := by
  obtain ⟨hl, hu⟩ := rankPatch_cell_step_bounds a n
  have hl' := rankPatch_rangeOneCount_mono e hl
  have hu' := rankPatch_rangeOneCount_mono e hu
  have hi := Kamae1973.rangeOneCount_interval_le e (a.cell n) a.slope
  omega

/-- The rank-count clock has a uniform step bound, including the initial
parameters where affine addresses can be clipped. -/
theorem abs_rankCountClock_step_le (e : ℕ → ℕ) (anchor target query : AffineForm) (n : ℕ) :
    |rankCountClock e anchor target query (n + 1) - rankCountClock e anchor target query n| ≤
      ((target.slope + query.slope * anchor.slope : ℕ) : ℤ) := by
  let A := (Kamae1973.rangeOneCount e (anchor.cell (n + 1)) : ℤ) -
    (Kamae1973.rangeOneCount e (anchor.cell n) : ℤ)
  let T := (Kamae1973.rangeOneCount e (target.cell (n + 1)) : ℤ) -
    (Kamae1973.rangeOneCount e (target.cell n) : ℤ)
  have hA : 0 ≤ A ∧ A ≤ (anchor.slope : ℤ) := rankPatch_count_step_bounds e anchor n
  have hT : 0 ≤ T ∧ T ≤ (target.slope : ℤ) := rankPatch_count_step_bounds e target n
  have hLo := mul_nonneg (Int.natCast_nonneg query.slope) hA.1
  have hHi := mul_le_mul_of_nonneg_left hA.2 (Int.natCast_nonneg query.slope)
  have hprod := mul_nonneg (Int.natCast_nonneg query.slope) (Int.natCast_nonneg anchor.slope)
  have heq : rankCountClock e anchor target query (n + 1) -
      rankCountClock e anchor target query n = T - (query.slope : ℤ) * A := by
    dsimp only [rankCountClock, A, T]
    ring
  rw [heq, Nat.cast_add, Nat.cast_mul]
  exact abs_le.mpr ⟨by linarith only [hT.1, hHi, Int.natCast_nonneg target.slope],
    by linarith only [hT.2, hLo, hprod]⟩

/-- Add a physical offset while preserving the slope of an affine form. -/
def rankPatch_offsetForm (a : AffineForm) (j : ℕ) : AffineForm :=
  ⟨a.slope, a.positive, a.offset + (j : ℤ)⟩

private theorem rankPatch_offsetForm_cell_of_cast (a : AffineForm) (j n : ℕ)
    (h : (a.cell n : ℤ) = integerAddress a n) :
    (rankPatch_offsetForm a j).cell n = a.cell n + j := by
  have haddr : integerAddress (rankPatch_offsetForm a j) n =
      integerAddress a n + (j : ℤ) := by
    simp only [rankPatch_offsetForm, integerAddress, add_assoc]
  change (integerAddress (rankPatch_offsetForm a j) n).toNat = a.cell n + j
  rw [haddr, ← h, ← Nat.cast_add, Int.toNat_natCast]

private theorem eventually_rangeOneCount_affine_step (e : ℕ → ℕ) (a : AffineForm) :
    ∀ᶠ n : ℕ in atTop,
      (Kamae1973.rangeOneCount e (a.cell (n + 1)) : ℤ) -
        (Kamae1973.rangeOneCount e (a.cell n) : ℤ) =
        ∑ j : Fin a.slope, if Kamae1973.rangeIndicator e
          ((rankPatch_offsetForm a j.val).cell n) = true then 1 else 0 := by
  obtain ⟨K, hK⟩ := eventually_atTop.mp (eventually_cell_cast a)
  filter_upwards [eventually_ge_atTop K] with n hn
  have ha := hK n hn
  have hb := hK (n + 1) (hn.trans (Nat.le_succ n))
  have hcell : a.cell (n + 1) = a.cell n + a.slope := by
    rw [integerAddress_succ_of_rankPatch, ← ha] at hb
    exact_mod_cast hb
  rw [hcell, rankPatch_rangeOneCount_sum]
  rw [← Fin.sum_univ_eq_sum_range
    (fun j => if Kamae1973.rangeIndicator e (a.cell n + j) = true then (1 : ℤ) else 0)]
  apply Finset.sum_congr rfl
  intro j _
  rw [rankPatch_offsetForm_cell_of_cast a j.val n ha]

/-- The increments are eventually a fixed function of finitely many affine
mask coordinates. The two groups of coordinates read the target and anchor
intervals traversed in one parameter step. -/
theorem eventually_rankCountClock_step_mask (e : ℕ → ℕ)
    (anchor target query : AffineForm) :
    ∃ k : ℕ, ∃ g : Fin k → AffineForm, ∃ H : (Fin k → Bool) → ℤ,
      ∀ᶠ n in atTop,
        rankCountClock e anchor target query (n + 1) -
          rankCountClock e anchor target query n =
          H (fun i => Kamae1973.rangeIndicator e ((g i).cell n)) := by
  classical
  let I := Fin target.slope ⊕ Fin anchor.slope
  let f : I → AffineForm := Sum.elim
    (fun j => rankPatch_offsetForm target j.val) (fun j => rankPatch_offsetForm anchor j.val)
  let H₀ (m : I → Bool) : ℤ :=
    (∑ j : Fin target.slope, if m (Sum.inl j) = true then 1 else 0) -
      (query.slope : ℤ) * ∑ j : Fin anchor.slope, if m (Sum.inr j) = true then 1 else 0
  let b := Fintype.equivFin I
  refine ⟨Fintype.card I, f ∘ b.symm, fun m => H₀ (m ∘ b), ?_⟩
  filter_upwards [eventually_rangeOneCount_affine_step e anchor,
    eventually_rangeOneCount_affine_step e target] with n hA hT
  have hvals : (fun i : I => Kamae1973.rangeIndicator e
      (((f ∘ b.symm) (b i)).cell n)) =
      (fun i => Kamae1973.rangeIndicator e ((f i).cell n)) := by
    funext i
    simp only [Function.comp_apply, Equiv.symm_apply_apply]
  change rankCountClock e anchor target query (n + 1) -
    rankCountClock e anchor target query n = H₀ (fun i => Kamae1973.rangeIndicator e
      (((f ∘ b.symm) (b i)).cell n))
  rw [hvals]
  change rankCountClock e anchor target query (n + 1) -
    rankCountClock e anchor target query n =
      (∑ j : Fin target.slope,
        if Kamae1973.rangeIndicator e ((rankPatch_offsetForm target j.val).cell n) = true
        then (1 : ℤ) else 0) -
      (query.slope : ℤ) * ∑ j : Fin anchor.slope,
        if Kamae1973.rangeIndicator e ((rankPatch_offsetForm anchor j.val).cell n) = true
        then (1 : ℤ) else 0
  rw [← hA, ← hT]
  unfold rankCountClock
  ring

/-- Insert a parameter statistic on its anchor residue in physical time. -/
noncomputable def rankPatchResidueLift (D r : ℕ) (f : ℕ → ℝ) (n : ℕ) : ℝ :=
  if n % D = r then f (n / D) else 0

/-- Lifting a bounded statistic to one physical residue preserves its
vanishing mean. -/
theorem rankPatchResidueLift_tendsto {D r : ℕ} (hD : 0 < D)
    {f : ℕ → ℝ} {C : ℝ} (hbound : ∀ n, |f n| ≤ C)
    (h : Tendsto (scalarCesaro f) atTop (𝓝 0)) :
    Tendsto (scalarCesaro (rankPatchResidueLift D r f)) atTop (𝓝 0) := by
  have hC : 0 ≤ C := (abs_nonneg (f 0)).trans (hbound 0)
  have hLift (n : ℕ) : |rankPatchResidueLift D r f n| ≤ C := by
    by_cases hn : n % D = r
    · simpa only [rankPatchResidueLift, ite_eq_left hn] using hbound (n / D)
    · simpa only [rankPatchResidueLift, ite_eq_right hn, abs_zero] using hC
  refine scalarCesaro_of_phases _ C hLift D hD ?_
  intro s hs
  have hform :
      (fun t => rankPatchResidueLift D r f (t * D + s)) =
        (fun t => if s = r then f t else 0) := by
    funext t
    unfold rankPatchResidueLift
    have hmod : (t * D + s) % D = s := by
      rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hs]
    have hdiv : (t * D + s) / D = t := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hD, Nat.div_eq_of_lt hs, zero_add]
    rw [hmod, hdiv]
  rw [hform]
  by_cases hsr : s = r
  · simpa only [ite_eq_left hsr] using h
  · have hzero : scalarCesaro (fun _ => (0 : ℝ)) = fun _ => 0 := by
      funext N
      simp only [scalarCesaro, Finset.sum_const_zero, zero_div]
    simp only [ite_eq_right hsr, hzero]
    exact tendsto_const_nhds

/-- The first valid patch in an ordered finite family. -/
def firstValidRankPatch {P : Type*} [LinearOrder P] (S : Finset P)
    (valid : P → Prop) (p : P) : Prop :=
  p ∈ S ∧ valid p ∧ ∀ q ∈ S, q < p → ¬ valid q

/-- Summing only the first valid patch reproduces the common statistic
of all valid descriptions and gives zero when none exists. -/
theorem sum_firstValidRankPatch_eq {P : Type*} [LinearOrder P] (S : Finset P)
    (valid : P → Prop) [DecidablePred valid]
    [DecidablePred (firstValidRankPatch S valid)] [Decidable (∃ p ∈ S, valid p)]
    (f : P → ℝ) (z : ℝ) (hf : ∀ p ∈ S, valid p → f p = z) :
    (∑ p ∈ S, if firstValidRankPatch S valid p then f p else 0) =
      if ∃ p ∈ S, valid p then z else 0 := by
  classical
  by_cases hcover : ∃ p ∈ S, valid p
  · let T := S.filter valid
    have hT : T.Nonempty := by
      obtain ⟨p, hp, hv⟩ := hcover
      exact ⟨p, Finset.mem_filter.mpr ⟨hp, hv⟩⟩
    let p := T.min' hT
    have hp : p ∈ T := Finset.min'_mem T hT
    have hfirst : firstValidRankPatch S valid p := by
      refine ⟨(Finset.mem_filter.mp hp).1, (Finset.mem_filter.mp hp).2, ?_⟩
      intro q hq hqp hvalid
      exact hqp.not_ge (Finset.min'_le T q (Finset.mem_filter.mpr ⟨hq, hvalid⟩))
    have huniq (q : P) (hq : firstValidRankPatch S valid q) : q = p := by
      apply le_antisymm
      · exact le_of_not_gt fun hlt => (hq.2.2 p hfirst.1 hlt) hfirst.2.1
      · exact Finset.min'_le T q (Finset.mem_filter.mpr ⟨hq.1, hq.2.1⟩)
    rw [ite_eq_left hcover, Finset.sum_eq_single p, ite_eq_left hfirst]
    · exact hf p hfirst.1 hfirst.2.1
    · intro q _ hq
      exact ite_eq_right (fun ht => hq (huniq q ht))
    · exact fun hpnot => (hpnot hfirst.1).elim
  · rw [ite_eq_right hcover]
    exact Finset.sum_eq_zero fun p _ =>
      ite_eq_right fun hp => hcover ⟨p, hp.1, hp.2.1⟩

/-- Sum finitely many physical patch discrepancies and transfer from
physical cutoffs to the corresponding rank cutoffs. -/
theorem covered_rankPatch_tendsto {e : ℕ → ℕ} (he : StrictMono e)
    (hg : Kamae1973.HasLinearGrowth e) {P : Type*} (S : Finset P)
    (f : P → ℕ → ℝ) (z : ℕ → ℝ) (good : ℕ → Prop) [DecidablePred good]
    (hsmall : ∀ p ∈ S, Tendsto (scalarCesaro (f p)) atTop (𝓝 0))
    (hzero : ∀ n, Kamae1973.rangeIndicator e n ≠ true → ∑ p ∈ S, f p n = 0)
    (hterm : ∀ᶠ t in atTop, (∑ p ∈ S, f p (e t)) = if good t then z t else 0) :
    Tendsto (scalarCesaro fun t => if good t then z t else 0) atTop (𝓝 0) := by
  classical
  let g (n : ℕ) := ∑ p ∈ S, f p n
  let G (N : ℕ) := ∑ n ∈ Finset.range N, g n
  have hG : Tendsto (fun N => G N / (N : ℝ)) atTop (𝓝 0) := by
    have h := tendsto_finsetSum S hsmall
    have hsum (N : ℕ) : (∑ p ∈ S, scalarCesaro (f p) N) = G N / (N : ℝ) := by
      unfold scalarCesaro G g
      rw [← Finset.sum_div, Finset.sum_comm]
    simpa only [hsum, Finset.sum_const_zero] using h
  have heq (N : ℕ) : G (e N) = ∑ t ∈ Finset.range N, g (e t) := by
    calc
      _ = ∑ n ∈ (Finset.range (e N)).filter
          (fun n => Kamae1973.rangeIndicator e n = true), g n := by
        unfold G
        rw [Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro n _
        by_cases hn : Kamae1973.rangeIndicator e n = true
        · rw [ite_eq_left hn]
        · rw [ite_eq_right hn]
          exact hzero n hn
      _ = ∑ t ∈ Finset.range N, g (e t) := by
        rw [selectedRange_filter he N]
        exact Finset.sum_image (fun _ _ _ _ h => he.injective h)
  have h : Tendsto (scalarCesaro fun t => g (e t)) atTop (𝓝 0) := by
    change Tendsto (fun N : ℕ => (∑ t ∈ Finset.range N, g (e t)) / (N : ℝ)) atTop (𝓝 0)
    simpa only [heq] using selectedCutoff_tendsto he hg G hG
  exact scalarCesaro_eventually_congr h hterm

/-- The omitted ranks contribute at most the uniform test bound times
their rank frequency. -/
theorem scalarCesaro_rankPatch_error_le (z : ℕ → ℝ) (good : ℕ → Prop) [DecidablePred good]
    {C : ℝ} (hbound : ∀ n, |z n| ≤ C) (N : ℕ) :
    |scalarCesaro z N - scalarCesaro (fun t => if good t then z t else 0) N| ≤
      C * frequency (fun t => ¬ good t) N := by
  classical
  unfold scalarCesaro
  have hNabs : |(N : ℝ)| = (N : ℝ) := abs_of_nonneg (Nat.cast_nonneg N)
  rw [← sub_div, ← Finset.sum_sub_distrib, abs_div, hNabs,
    event_frequency_eq_sum, ← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg N)
  calc
    _ ≤ ∑ t ∈ Finset.range N, |z t - if good t then z t else 0| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ t ∈ Finset.range N,
        C * @ite ℝ (¬ good t) (Classical.propDecidable _) 1 0 := by
      apply Finset.sum_le_sum
      intro t _
      by_cases ht : good t
      · simp [ht]
      · simpa [ht] using hbound t
    _ = _ := by rw [Finset.mul_sum]

/-- If patch families leave arbitrarily small omitted rank frequency and
their covered means vanish, the full rank discrepancy has vanishing mean. -/
theorem scalarCesaro_tendsto_of_rankPatch_approximations (z : ℕ → ℝ)
    {C : ℝ} (hC : 0 < C) (hbound : ∀ n, |z n| ≤ C)
    (h : ∀ δ : ℝ, 0 < δ → ∃ good : ℕ → Prop, ∃ hdec : DecidablePred good,
      Tendsto (scalarCesaro fun t => @ite ℝ (good t) (hdec t) (z t) 0) atTop (𝓝 0) ∧
        ∀ᶠ N in atTop, frequency (fun t => ¬ good t) N < δ) :
    Tendsto (scalarCesaro z) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hhalf : 0 < ε / 2 := by linarith only [hε]
  obtain ⟨good, hdec, hlim, hmiss⟩ := h (ε / 2 / C) (div_pos hhalf hC)
  let := hdec
  let short := scalarCesaro (fun t => if good t then z t else 0)
  have hshort : ∀ᶠ N in atTop, |short N| < ε / 2 := by
    simpa only [Real.dist_eq, sub_zero] using Metric.tendsto_nhds.mp hlim _ hhalf
  filter_upwards [hshort, hmiss] with N hshortN hmissN
  have herr : |scalarCesaro z N - short N| ≤ C * frequency (fun t => ¬ good t) N :=
    scalarCesaro_rankPatch_error_le z good hbound N
  have hpenalty : C * frequency (fun t => ¬ good t) N < ε / 2 := by
    simpa only [mul_comm C] using (lt_div_iff₀ hC).mp hmissN
  rw [Real.dist_eq, sub_zero]
  have hsum : |scalarCesaro z N| ≤ |scalarCesaro z N - short N| + |short N| := by
    simpa only [sub_zero] using abs_sub_le (scalarCesaro z N) (short N) 0
  linarith only [hsum, herr, hshortN, hpenalty]

end Agafonov.Algthermo.Affine
