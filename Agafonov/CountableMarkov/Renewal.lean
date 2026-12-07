module
public import Mathlib.Data.Nat.Nth
public import Mathlib.Probability.StrongLaw
@[expose] public section

/-!
# Renewal lemmas for the ergodic theorem

Two facts that the countable-state ergodic theorem (HLMS Theorem A.2, Norris Theorem
1.10.2) needs, independent of Markov chains.

* `Nat.tendsto_count_div`: if the `r`-th element `nth p r` of a set of naturals satisfies
  `r / nth p r → c`, then the counting function satisfies `count p n / n → c`. This turns the
  growth of the visit times into the frequency of visits.
* `ae_tendsto_sum_div_atTop`: the strong law of large numbers for nonnegative variables of
  infinite mean, `(Y₀ + ⋯ + Y_{n-1}) / n → ∞` almost surely, by truncation.
-/

namespace Agafonov.Markov

open Filter Topology MeasureTheory ProbabilityTheory Finset
open scoped ENNReal

section Counting

variable {p : ℕ → Prop} [DecidablePred p]

/-- A set with finitely many elements has frequency `0`. -/
theorem Nat.tendsto_count_div_of_finite (hp : (Set.ofPred p).Finite) :
    Tendsto (fun n : ℕ => (Nat.count p n : ℝ) / n) atTop (𝓝 0) := by
  obtain ⟨C, hC⟩ : ∃ C : ℕ, ∀ n, Nat.count p n ≤ C := by
    refine ⟨hp.toFinset.card, fun n => ?_⟩
    rw [Nat.count_eq_card_filter_range]
    exact Finset.card_le_card fun x hx => by
      rw [Finset.mem_filter] at hx
      simpa [Set.mem_ofPred_eq] using hx.2
  have hC' : Tendsto (fun n : ℕ => (C : ℝ) / n) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat (C : ℝ)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hC' (fun n => ?_)
    (fun n => ?_)
  · positivity
  · exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (hC n)) (by positivity)

/-- The counting function of an infinite set tends to infinity. -/
theorem Nat.tendsto_count_atTop (hp : (Set.ofPred p).Infinite) :
    Tendsto (Nat.count p) atTop atTop := by
  refine tendsto_atTop_atTop.2 fun b => ⟨Nat.nth p b + 1, fun a ha => ?_⟩
  exact ((Nat.lt_nth_iff_count_lt hp).2 (by omega)).le

/-- From the growth of the `r`-th element to the frequency: if `r / nth p r → c`, then
`count p n / n → c`. -/
theorem Nat.tendsto_count_div (hp : (Set.ofPred p).Infinite) {c : ℝ}
    (h : Tendsto (fun r : ℕ => (r : ℝ) / Nat.nth p r) atTop (𝓝 c)) :
    Tendsto (fun n : ℕ => (Nat.count p n : ℝ) / n) atTop (𝓝 c) := by
  have hcount := Nat.tendsto_count_atTop hp
  -- lower bound `R / nth p R`, with `R = count p n`
  have hlow : Tendsto (fun n : ℕ => (Nat.count p n : ℝ) / Nat.nth p (Nat.count p n)) atTop
      (𝓝 c) := h.comp hcount
  -- upper bound `R / nth p (R - 1)`
  have hU : Tendsto (fun r : ℕ => ((r + 1 : ℕ) : ℝ) / Nat.nth p r) atTop (𝓝 c) := by
    have h1 : Tendsto (fun r : ℕ => ((r + 1 : ℕ) : ℝ) / r) atTop (𝓝 1) := by
      have : Tendsto (fun r : ℕ => 1 + 1 / (r : ℝ)) atTop (𝓝 (1 + 0)) :=
        tendsto_const_nhds.add tendsto_one_div_atTop_nhds_zero_nat
      rw [add_zero] at this
      refine this.congr' (eventually_atTop.2 ⟨1, fun r hr => ?_⟩)
      have : (r : ℝ) ≠ 0 := by exact_mod_cast (show r ≠ 0 by omega)
      push_cast
      field_simp
    have := h1.mul h
    rw [one_mul] at this
    refine this.congr' (eventually_atTop.2 ⟨1, fun r hr => ?_⟩)
    have : (r : ℝ) ≠ 0 := by exact_mod_cast (show r ≠ 0 by omega)
    field_simp
  have hU' : Tendsto (fun r : ℕ => (r : ℝ) / Nat.nth p (r - 1)) atTop (𝓝 c) := by
    rw [← tendsto_add_atTop_iff_nat 1]
    refine hU.congr fun r => ?_
    rw [Nat.add_sub_cancel]
  have hup := hU'.comp hcount
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hup ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with n hn
    rcases Nat.eq_zero_or_pos (Nat.count p n) with h0 | h0
    · simp [h0]
    refine div_le_div_of_nonneg_left (by positivity) (by exact_mod_cast hn) ?_
    exact_mod_cast Nat.le_nth_count hp n
  · filter_upwards [hcount.eventually (eventually_ge_atTop 2)] with n hn
    have hlt : Nat.nth p (Nat.count p n - 1) < n := Nat.nth_lt_of_lt_count (by omega)
    have hpos : 0 < Nat.nth p (Nat.count p n - 1) := by
      have := Nat.le_nth (p := p) (n := Nat.count p n - 1) (fun hf => absurd hf hp)
      omega
    refine div_le_div_of_nonneg_left (by positivity) (by exact_mod_cast hpos) ?_
    exact_mod_cast hlt.le

end Counting

section InfiniteMean

variable {Ω : Type*} {m : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- The strong law for nonnegative variables of infinite mean: the averages tend to `∞`
almost surely. -/
theorem ae_tendsto_sum_div_atTop (Y : ℕ → Ω → ℝ) (hnonneg : ∀ k ω, 0 ≤ Y k ω)
    (hindep : Pairwise fun i j => IndepFun (Y i) (Y j) μ)
    (hident : ∀ i, IdentDistrib (Y i) (Y 0) μ μ)
    (htop : ∫⁻ ω, ENNReal.ofReal (Y 0 ω) ∂μ = ∞) :
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ => (∑ i ∈ range n, Y i ω) / n) atTop atTop := by
  set g : ℕ → ℝ → ℝ := fun M y => min y M with hg
  have hgm : ∀ M, Measurable (g M) := fun M => measurable_id.min measurable_const
  have hY0 : AEMeasurable (Y 0) μ := (hident 0).aemeasurable_fst
  -- truncated laws of large numbers
  have hslln : ∀ M : ℕ, ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ => (∑ i ∈ range n, g M (Y i ω)) / n)
      atTop (𝓝 μ[fun ω => g M (Y 0 ω)]) := by
    intro M
    refine strong_law_ae_real (fun i ω => g M (Y i ω)) ?_ ?_ ?_
    · refine Integrable.of_bound (C := M) ((hgm M).comp_aemeasurable hY0).aestronglyMeasurable
        (Eventually.of_forall fun ω => ?_)
      simp only [hg, Real.norm_eq_abs]
      rw [abs_of_nonneg (le_min (hnonneg 0 ω) (Nat.cast_nonneg M))]
      exact min_le_right _ _
    · exact fun i j hij => (hindep hij).comp (hgm M) (hgm M)
    · exact fun i => (hident i).comp (hgm M)
  -- the truncated means are unbounded
  have hmean : ∀ b : ℝ, ∃ M : ℕ, b < μ[fun ω => g M (Y 0 ω)] := by
    intro b
    have hsup : ⨆ M : ℕ, ∫⁻ ω, ENNReal.ofReal (g M (Y 0 ω)) ∂μ = ∞ := by
      have hmono := lintegral_iSup' (μ := μ) (f := fun M ω => ENNReal.ofReal (g M (Y 0 ω)))
        (fun M => ((hgm M).comp_aemeasurable hY0).ennreal_ofReal)
        (Eventually.of_forall fun ω M N hMN => ENNReal.ofReal_le_ofReal
          (min_le_min_left _ (by exact_mod_cast hMN)))
      rw [← hmono]
      convert htop using 2
      funext ω
      refine le_antisymm (iSup_le fun M => ENNReal.ofReal_le_ofReal (min_le_left _ _)) ?_
      obtain ⟨M, hM⟩ := exists_nat_ge (Y 0 ω)
      exact le_iSup_of_le M (by rw [hg]; dsimp only; rw [min_eq_left hM])
    obtain ⟨M, hM⟩ := (lt_iSup_iff).1 (hsup ▸ ENNReal.ofReal_lt_top (r := b))
    refine ⟨M, ?_⟩
    have hle : ∫⁻ ω, ENNReal.ofReal (g M (Y 0 ω)) ∂μ ≠ ∞ := by
      refine ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := M) |>.lt_top.ne |> fun h =>
        (ENNReal.mul_ne_top h (measure_ne_top μ Set.univ))) ?_
      calc ∫⁻ ω, ENNReal.ofReal (g M (Y 0 ω)) ∂μ ≤ ∫⁻ _, ENNReal.ofReal M ∂μ :=
            lintegral_mono fun ω => ENNReal.ofReal_le_ofReal (min_le_right _ _)
        _ = ENNReal.ofReal M * μ Set.univ := lintegral_const _
    rw [integral_eq_lintegral_of_nonneg_ae
      (Eventually.of_forall fun ω => le_min (hnonneg 0 ω) (Nat.cast_nonneg M))
      ((hgm M).comp_aemeasurable hY0).aestronglyMeasurable]
    rcases le_or_gt b 0 with hb | hb
    · have h0 : 0 < ∫⁻ ω, ENNReal.ofReal (g M (Y 0 ω)) ∂μ := by
        simpa [ENNReal.ofReal_of_nonpos hb] using hM
      exact hb.trans_lt (ENNReal.toReal_pos h0.ne' hle)
    · exact (ENNReal.ofReal_lt_iff_lt_toReal hb.le hle).1 hM
  have hall : ∀ᵐ ω ∂μ, ∀ M : ℕ, Tendsto (fun n : ℕ => (∑ i ∈ range n, g M (Y i ω)) / n)
      atTop (𝓝 μ[fun ω => g M (Y 0 ω)]) := ae_all_iff.2 hslln
  filter_upwards [hall] with ω hω
  refine tendsto_atTop.2 fun b => ?_
  obtain ⟨M, hM⟩ := hmean b
  filter_upwards [(hω M).eventually (lt_mem_nhds hM)] with n hn
  refine hn.le.trans (div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ => ?_)
    (Nat.cast_nonneg n))
  exact min_le_left _ _

end InfiniteMean

end Agafonov.Markov
