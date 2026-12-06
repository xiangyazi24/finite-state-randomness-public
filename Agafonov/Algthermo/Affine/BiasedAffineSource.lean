module
public import Agafonov.Algthermo.MaskKernelCorrelation
public import Agafonov.Algthermo.SortedSlopeGroups
public import Agafonov.Algthermo.UniformProjection
public import Agafonov.Algthermo.Affine.AffineSampling
public import Agafonov.Algthermo.Affine.LetterLaws
public import Agafonov.Algthermo.Affine.PastCoordinates
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Tactic.Ring
@[expose] public section

/-!
# Independent sources with affine moment cancellation

The affine bias construction of note 35, Theorem II, uses one law at each
physical address. Finite affine pattern expectations are products of letter
masses outside a finite set of parameters. The same probability-one event
controls the centered count of a distinguished letter on the mask.
-/

namespace Agafonov.Algthermo.Affine

open Agafonov.Algthermo MeasureTheory Filter Topology
open scoped BigOperators

noncomputable section

/-- A pattern with eventually distinct labels and convergent mean frequencies
has those frequencies almost surely, provided each query role has bounded fibers. -/
private theorem ae_affine_pattern_frequency {b : ℕ} {I : Type} [Fintype I]
    (P : ℕ → LetterDistribution b) (q : I → ℕ → ℕ) (v : I → Fin b)
    (hfiber : ∀ a, ∃ C : ℕ,
      ∀ N u, ((Finset.range N).filter (fun t => q a t = u)).card ≤ C)
    (hdistinct : ∀ᶠ t in atTop, Function.Injective fun a => q a t)
    (hmean : Tendsto (scalarCesaro (fun t => ∏ a, (P (q a t)).prob (v a)))
      atTop (𝓝 (((b : ℝ) ^ Fintype.card I)⁻¹))) :
    ∀ᵐ ω ∂(Measure.infinitePi fun t => Kamae1973.letterMeasure (P t)),
      Tendsto (frequency fun t => (fun a => ω (q a t)) = v)
        atTop (𝓝 (((b : ℝ) ^ Fintype.card I)⁻¹)) := by
  classical
  let ν (t : ℕ) := Kamae1973.letterMeasure (P t)
  let (t : ℕ) : IsProbabilityMeasure (ν t) := Kamae1973.letterMeasure_isProbabilityMeasure _
  let F (_t : ℕ) (x : I → Fin b) : ℝ := if ∀ a, x a = v a then 1 else 0
  let p (t : ℕ) := ∫ ω, F t (fun a => ω (q a t)) ∂(Measure.infinitePi ν)
  have hp : Tendsto (scalarCesaro p) atTop (𝓝 (((b : ℝ) ^ Fintype.card I)⁻¹)) := by
    apply scalarCesaro_eventually_congr hmean
    filter_upwards [hdistinct] with t ht
    exact (integral_letterPattern P (⟨fun a => q a t, ht⟩ : I ↪ ℕ) v).symm
  have hF (t : ℕ) (x : I → Fin b) : F t x ∈ Set.Icc (0 : ℝ) 1 := by
    unfold F
    split <;> simp
  filter_upwards [ae_centered_query_average_tendsto ν q hfiber F hF] with ω hω
  have hcentered : Tendsto
      (scalarCesaro fun t => F t (fun a => ω (q a t)) - p t) atTop (𝓝 0) := hω
  have hsum : (frequency fun t => (fun a => ω (q a t)) = v) =
      fun N => scalarCesaro (fun t => F t (fun a => ω (q a t)) - p t) N +
        scalarCesaro p N := by
    funext N
    unfold frequency scalarCesaro
    rw [Finset.sum_sub_distrib]
    have hs : (∑ t ∈ Finset.range N, F t (fun a => ω (q a t))) =
        (((Finset.range N).filter fun t => ∀ a, ω (q a t) = v a).card : ℝ) := by
      simp only [F, Finset.sum_boole]
    rw [hs]
    have hfilter :
        ((Finset.range N).filter fun t => ∀ a, ω (q a t) = v a) =
          @Finset.filter ℕ (fun t => (fun a => ω (q a t)) = v) (Classical.decPred _)
            (Finset.range N) := by
      ext t
      simp only [Finset.mem_filter, funext_iff]
    rw [hfilter]
    ring
  rw [hsum]
  simpa only [zero_add] using hcentered.add hp

/-- Coordinate laws give an almost-sure joint-normal source when the affine
pattern means are uniform and the relabeling has bounded query fibers and
eventually distinct labels on every fixed family of distinct forms. -/
theorem ae_jointAll_of_affine_letter_marginals {b : ℕ}
    (P : ℕ → LetterDistribution b) (label : ℕ → ℕ)
    (hfiber : ∀ f : AffineForm, ∃ C : ℕ,
      ∀ N u, ((Finset.range N).filter (fun t => label (f.cell t) = u)).card ≤ C)
    (hdistinct : ∀ {f g : AffineForm}, f ≠ g →
      ∀ᶠ t in atTop, label (f.cell t) ≠ label (g.cell t))
    (hmean : ∀ {I : Type} [Fintype I] (f : I → AffineForm),
      Function.Injective f → ∀ v : I → Fin b,
      Tendsto (scalarCesaro fun t => ∏ i, (P (label ((f i).cell t))).prob (v i))
        atTop (𝓝 (((b : ℝ) ^ Fintype.card I)⁻¹))) :
    ∀ᵐ ω ∂(Measure.infinitePi fun t => Kamae1973.letterMeasure (P t)),
      JointAll (ω ∘ label) := by
  classical
  have htests :
      ∀ᵐ ω ∂(Measure.infinitePi fun t => Kamae1973.letterMeasure (P t)),
        ∀ (r : ℕ) (s : Fin r → ℕ) (c : Fin r → ℤ) (W : Fin r → List (Fin b)),
          (∀ i, 0 < s i) → StrictMono s →
          Tendsto (frequency fun t => ∀ i, ∃ n : ℕ,
            (n : ℤ) = s i * (t : ℤ) + c i ∧
              prefixList (fun j => (ω ∘ label) (n + j)) (W i).length = W i)
            atTop (𝓝 (((b : ℝ) ^ (∑ i, (W i).length))⁻¹)) := by
    rw [ae_all_iff]
    intro r
    rw [ae_all_iff]
    intro s
    rw [ae_all_iff]
    intro c
    rw [ae_all_iff]
    intro W
    by_cases hp : ∀ i, 0 < s i
    · by_cases hs : StrictMono s
      · let I := Σ i : Fin r, Fin (W i).length
        let f (i : I) : AffineForm := ⟨s i.1, hp i.1, c i.1 + (i.2.val : ℤ)⟩
        let v (i : I) := (W i.1).get i.2
        have hfinj : Function.Injective f := by
          rintro ⟨i, j⟩ ⟨i', j'⟩ h
          have hi : i = i' := hs.injective (congrArg AffineForm.slope h)
          subst i'
          have hj : (j.val : ℤ) = j'.val := add_left_cancel (congrArg AffineForm.offset h)
          have hj' : j = j' := Fin.ext (by exact_mod_cast hj)
          subst j'
          rfl
        have hd : ∀ᶠ t in atTop, Function.Injective fun a => label ((f a).cell t) := by
          have h : ∀ᶠ t in atTop, ∀ i j : I,
              i ≠ j → label ((f i).cell t) ≠ label ((f j).cell t) := by
            apply eventually_all.mpr
            intro i
            apply eventually_all.mpr
            intro j
            by_cases hij : i = j
            · exact Eventually.of_forall fun _ hne => (hne hij).elim
            · exact (hdistinct (fun h => hij (hfinj h))).mono fun _ h _ => h
          exact h.mono fun _ ht i j hEq => Classical.byContradiction fun hn => ht i j hn hEq
        have hae := ae_affine_pattern_frequency P (fun a t => label ((f a).cell t)) v
          (fun a => hfiber (f a)) hd (hmean f hfinj v)
        filter_upwards [hae] with ω hω
        intro _ _
        have hcard : Fintype.card I = ∑ i, (W i).length := by
          simp only [I, Fintype.card_sigma, Fintype.card_fin]
        rw [← hcard]
        apply event_frequency_limit_of_eventually_iff _ _ ?_ hω
        filter_upwards [eventually_nonnegative_slope_bases s c hp] with t ht
        have H := grouped_word_event s c (fun i => (W i).length) (ω ∘ label) t v ht
        have hcell (j : I) :
            (f j).cell t = ((s j.1 : ℤ) * (t : ℤ) + c j.1).toNat + j.2.val :=
          rectangle_cell_add (s j.1) (c j.1) t j.2.val (ht j.1)
        simpa only [v, List.ofFn_get, prefixList, Function.comp_apply, hcell, Fin.val_cast] using H.symm
      · exact ae_of_all _ fun _ _ h => (hs h).elim
    · exact ae_of_all _ fun _ h _ => (hp h).elim
  exact htests.mono fun ω hω h _ r _ _ s hp hs c W _ => hω r s c W hp hs

/-- The letter laws biased by a bounded affine null kernel have asymptotically
uniform expected frequencies on every finite family of distinct affine forms. -/
private theorem biased_affine_pattern_mean {b : ℕ} (hb : 2 ≤ b) (d : Fin b)
    {w : ℕ → ℝ} (hw : NullKernel none w) (hunit : ∀ t, |w t| ≤ 1)
    {I : Type} [Fintype I] (f : I → AffineForm) (hf : Function.Injective f)
    (v : I → Fin b) :
    Tendsto (scalarCesaro fun t =>
      ∏ i, (biasedLetterDistribution hb d (w ((f i).cell t)) (hunit _)).prob (v i))
      atTop (𝓝 (((b : ℝ) ^ Fintype.card I)⁻¹)) := by
  have hl := nullKernel_mean_affine_bias_product hw f hf (by simp)
    (fun i => letterContrast d (v i))
  let c := ((b : ℝ) ^ Fintype.card I)⁻¹
  have heq : (scalarCesaro fun t =>
      ∏ i, (biasedLetterDistribution hb d (w ((f i).cell t)) (hunit _)).prob (v i)) =
      fun N => c * scalarCesaro (fun t =>
        ∏ i, (1 + letterContrast d (v i) * w ((f i).cell t))) N := by
    funext N
    unfold scalarCesaro
    rw [← mul_div_assoc, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro t _
    simp only [biasedLetterDistribution_prob, div_eq_mul_inv, Finset.prod_mul_distrib,
      Finset.prod_const, Finset.card_univ, inv_pow, c]
    rw [mul_comm]
    congr 1
    apply Finset.prod_congr rfl
    intro i _
    rw [mul_comm (w ((f i).cell t))]
  rw [heq]
  simpa only [mul_one, c] using hl.const_mul c

/-- Under the biased independent product, the discrepancy between the masked
letter count and its prescribed mean has Cesàro limit zero almost surely. -/
private theorem ae_centered_biased_mask {b : ℕ} (hb : 2 ≤ b) (d : Fin b)
    (w : ℕ → ℝ) (hunit : ∀ t, |w t| ≤ 1) (mask : ℕ → Bool) :
    ∀ᵐ ω ∂(Measure.infinitePi fun t =>
        Kamae1973.letterMeasure (biasedLetterDistribution hb d (w t) (hunit t))),
      Tendsto (scalarCesaro fun t =>
        if mask t then (if ω t = d then 1 else 0) - (1 + w t) / (b : ℝ) else 0)
        atTop (𝓝 0) := by
  classical
  let P (t : ℕ) := biasedLetterDistribution hb d (w t) (hunit t)
  let ν (t : ℕ) := Kamae1973.letterMeasure (P t)
  let (t : ℕ) : IsProbabilityMeasure (ν t) := Kamae1973.letterMeasure_isProbabilityMeasure _
  let q (_ : Fin 1) (t : ℕ) := t
  let F (t : ℕ) (x : Fin 1 → Fin b) : ℝ :=
    if mask t then (if x 0 = d then 1 else 0) else 0
  have hfiber (a : Fin 1) : ∃ C : ℕ, ∀ N u,
      ((Finset.range N).filter (fun t => q a t = u)).card ≤ C := by
    refine ⟨1, fun N u => Finset.card_le_one_iff.mpr ?_⟩
    intro x y hx hy
    exact (Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm
  have hF (t : ℕ) (x : Fin 1 → Fin b) : F t x ∈ Set.Icc (0 : ℝ) 1 := by
    by_cases hm : mask t = true <;> by_cases hx : x 0 = d <;> simp [F, hm, hx]
  have hcenter (ω : ℕ → Fin b) (t : ℕ) :
      F t (fun a => ω (q a t)) -
        (∫ x, F t (fun a => x (q a t)) ∂(Measure.infinitePi ν)) =
        if mask t then (if ω t = d then 1 else 0) - (1 + w t) / (b : ℝ) else 0 := by
    by_cases hm : mask t = true
    · let e : Fin 1 ↪ ℕ := ⟨fun _ => t, fun _ _ _ => Subsingleton.elim _ _⟩
      have h : (∫ x : ℕ → Fin b, (if x t = d then (1 : ℝ) else 0) ∂(Measure.infinitePi ν)) =
          (1 + w t) / (b : ℝ) := by
        calc
          _ = ∫ x : ℕ → Fin b, (@ite ℝ (∀ a, x (e a) = d)
              Fintype.decidableForallFintype 1 0) ∂(Measure.infinitePi ν) := by
            apply integral_congr_ae
            filter_upwards with x
            by_cases hx : x t = d
            · have ha : ∀ a, x (e a) = d := fun _ => hx
              rw [ite_eq_left hx, ite_eq_left ha]
            · have ha : ¬ ∀ a, x (e a) = d := fun h => hx (h 0)
              rw [ite_eq_right hx, ite_eq_right ha]
          _ = ∏ i, (P (e i)).prob d := integral_letterPattern P e (fun _ => d)
          _ = _ := by
            rw [Fin.prod_univ_one]
            change (biasedLetterDistribution hb d (w t) (hunit t)).prob d = _
            simp [biasedLetterDistribution_prob]
      simpa only [F, hm, ite_true, q] using
        congrArg (fun z => (if ω t = d then (1 : ℝ) else 0) - z) h
    · simp [F, hm]
  filter_upwards [ae_centered_query_average_tendsto ν q hfiber F hF] with ω hω
  change Tendsto (fun N =>
    (∑ t ∈ Finset.range N,
      if mask t then (if ω t = d then 1 else 0) - (1 + w t) / (b : ℝ) else 0) /
      (N : ℝ)) atTop (𝓝 0)
  simpa only [hcenter] using hω

/-- Once the affine address is unclipped it is strictly increasing, so only
the bounded initial segment can add repeated visits to a given address. -/
private theorem affineCell_bounded_fibers (f : AffineForm) : ∃ C : ℕ, ∀ N u,
    ((Finset.range N).filter (fun t => f.cell t = u)).card ≤ C := by
  obtain ⟨B, hB⟩ := eventually_atTop.mp (eventually_cell_cast f)
  refine ⟨B + 1, fun N u => ?_⟩
  let S := (Finset.range N).filter (fun t => f.cell t = u)
  have hlo : (S.filter (· < B)).card ≤ B := by
    calc
      _ ≤ (Finset.range B).card := Finset.card_le_card fun t ht =>
        Finset.mem_range.mpr (Finset.mem_filter.mp ht).2
      _ = B := Finset.card_range B
  have hhi : (S.filter fun t => ¬ t < B).card ≤ 1 := by
    apply Finset.card_le_one_iff.mpr
    intro t t' ht ht'
    have htB := le_of_not_gt (Finset.mem_filter.mp ht).2
    have ht'B := le_of_not_gt (Finset.mem_filter.mp ht').2
    have heq : f.cell t = f.cell t' := ((Finset.mem_filter.mp
      (Finset.mem_filter.mp ht).1).2).trans ((Finset.mem_filter.mp
      (Finset.mem_filter.mp ht').1).2).symm
    have heq' := congrArg (fun n : ℕ => (n : ℤ)) heq
    change (f.cell t : ℤ) = (f.cell t' : ℤ) at heq'
    rw [hB t htB, hB t' ht'B] at heq'
    unfold integerAddress at heq'
    have hs : (f.slope : ℤ) ≠ 0 := by exact_mod_cast f.positive.ne'
    exact_mod_cast (Int.mul_eq_mul_left_iff hs).mp (add_right_cancel heq')
  change S.card ≤ B + 1
  rw [← Finset.card_filter_add_card_filter_not (s := S) (· < B)]
  exact add_le_add hlo hhi

/-- Distinct integer affine forms give distinct unclipped addresses at all
sufficiently large parameters. -/
private theorem eventually_distinct_affineCell {f g : AffineForm} (h : f ≠ g) :
    ∀ᶠ t in atTop, f.cell t ≠ g.cell t := by
  have hne : f.slope ≠ g.slope ∨ f.offset ≠ g.offset := by
    by_contra! he
    exact h (affineForm_pair_injective (Prod.ext he.1 he.2))
  have H : (f.slope < g.slope ∨ f.slope = g.slope ∧ f.offset < g.offset) ∨
      (g.slope < f.slope ∨ g.slope = f.slope ∧ g.offset < f.offset) := by omega
  rcases H with H | H
  · filter_upwards [eventually_integerAddress_lt H, eventually_cell_cast f,
      eventually_cell_cast g] with t hlt hf hg
    intro he
    exact hlt.ne (hf.symm.trans ((congrArg (fun n : ℕ => (n : ℤ)) he).trans hg))
  · filter_upwards [eventually_integerAddress_lt H, eventually_cell_cast f,
      eventually_cell_cast g] with t hlt hf hg
    intro he
    exact hlt.ne (hg.symm.trans ((congrArg (fun n : ℕ => (n : ℤ)) he.symm).trans hf))

/-- A bounded affine null kernel can be used as the letter bias of a jointly
normal source while tracking its masked letter mean at every cutoff. -/
theorem exists_jointAll_centered_letter_bias {b : ℕ} (hb : 2 ≤ b) (d : Fin b)
    {w : ℕ → ℝ} (hw : NullKernel none w) (hunit : ∀ t, |w t| ≤ 1)
    (mask : ℕ → Bool) :
    ∃ x : ℕ → Fin b, JointAll x ∧
      Tendsto (scalarCesaro fun t =>
        if mask t then (if x t = d then 1 else 0) - (1 + w t) / (b : ℝ) else 0)
        atTop (𝓝 0) := by
  let P (t : ℕ) := biasedLetterDistribution hb d (w t) (hunit t)
  have hnormal := ae_jointAll_of_affine_letter_marginals P id affineCell_bounded_fibers
    (fun h => eventually_distinct_affineCell h) (biased_affine_pattern_mean hb d hw hunit)
  let μ := Measure.infinitePi (fun t => Kamae1973.letterMeasure (P t))
  let : (ae μ).NeBot := ae_neBot.2 (IsProbabilityMeasure.ne_zero _)
  have hboth : ∀ᵐ ω ∂μ, JointAll ω ∧
      Tendsto (scalarCesaro fun t =>
        if mask t then (if ω t = d then 1 else 0) - (1 + w t) / (b : ℝ) else 0)
        atTop (𝓝 0) := by
    filter_upwards [hnormal, ae_centered_biased_mask hb d w hunit mask] with ω hn hc
    exact ⟨hn, hc⟩
  exact hboth.exists

end

end Agafonov.Algthermo.Affine
