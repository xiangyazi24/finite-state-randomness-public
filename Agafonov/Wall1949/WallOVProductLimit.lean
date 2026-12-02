import Agafonov.Wall1949.WallOVNonresonance

/-!
# Fourier limits of Wall's finite products

In the Riesz product argument for Wall's Class V, grouping terms by the
largest nonzero index gives an absolutely convergent Fourier series. Choosing
the first active index far enough out bounds the masses away from zero.
-/

noncomputable section
namespace Agafonov.Wall1949

open MeasureTheory Filter Set
open scoped BigOperators ENNReal Topology

private theorem mem_patterns {J0 N : ℕ} {σ : Fin (N+1) → Digit} :
    σ ∈ patterns J0 N ↔ ∀ j : Fin (N+1), j.val < J0 → isZero (σ j) := by
  classical
  simp [patterns]
private noncomputable def zeroLastPatterns (J0 N : ℕ) :
    Finset (Fin (N+2) → Digit) := by
  classical
  exact (patterns J0 (N+1)).filter
    (fun σ : Fin (N+2) → Digit => isZero (σ (Fin.last (N+1))))
private theorem zero_last_sum (β t : ℝ) (J0 N : ℕ) :
    (∑ σ ∈ zeroLastPatterns J0 N, digitProbe β t σ) =
      rawChar β J0 N t := by
  classical
  unfold zeroLastPatterns rawChar
  refine (Finset.sum_bij' (fun τ _ => Fin.init τ) (fun σ _ => Fin.snoc σ 1) ?_ ?_ ?_ ?_ ?_)
  · intro τ h
    exact mem_patterns.mpr (fun j hj => (mem_patterns.mp (Finset.mem_filter.mp h).1) j.castSucc hj)
  · intro σ h
    apply Finset.mem_filter.mpr
    refine ⟨mem_patterns.mpr ?_, by simp [isZero]⟩
    intro j hj
    refine Fin.lastCases ?_ (fun k => ?_) j hj
    · intro _
      simp [isZero]
    · intro hk
      simpa only [Fin.snoc_castSucc] using (mem_patterns.mp h) k hk
  · intro τ h
    rw [← (isZero_iff_eq _).mp (Finset.mem_filter.mp h).2, Fin.snoc_init_self]
  · intro σ _
    simp
  · intro τ h
    have hlast : τ (Fin.last (N+1)) = 1 := (isZero_iff_eq _).mp (Finset.mem_filter.mp h).2
    have hw : (patternWeight τ : ℂ) = (patternWeight (Fin.init τ) : ℂ) := by
      apply congrArg Complex.ofReal
      unfold patternWeight
      apply congrArg (fun n : ℕ => (1/4 : ℝ)^n)
      rw [Finset.card_filter, Fin.sum_univ_castSucc, Finset.card_filter]
      simp [Fin.init, hlast, isZero]
      rfl
    have hf : patternFreq β τ = patternFreq β (Fin.init τ) := by
      unfold patternFreq
      rw [Fin.sum_univ_castSucc]
      norm_num [hlast, digitInt, Fin.init]
    rw [digitProbe, digitProbe, hw, hf]
private theorem rawChar_eq_top_sum (β t : ℝ) (J0 N : ℕ) :
    rawChar β J0 N t = baseHat t + ∑ J ∈ Finset.range (N+1), topBlock β J0 J t := by
  classical
  induction N with
  | zero =>
    have hz : (patterns J0 0).filter (fun σ => isZero (σ (Fin.last 0))) =
        {fun _ : Fin 1 => (1 : Digit)} := by
      ext σ
      simp only [Finset.mem_filter, Finset.mem_singleton, mem_patterns, isZero_iff_eq]
      constructor
      · intro h
        funext j
        have hj : j = Fin.last 0 := Fin.ext (by omega)
        rw [hj]
        exact h.2
      · intro h
        subst σ
        simp
    have h := Finset.sum_filter_add_sum_filter_not (patterns J0 0)
      (fun σ => isZero (σ (Fin.last 0))) (digitProbe β t)
    rw [hz, Finset.sum_singleton] at h
    have hd : digitProbe β t (fun _ : Fin 1 => (1 : Digit)) = baseHat t := by
      norm_num [digitProbe, patternWeight, patternFreq, isZero, digitInt]
    rw [hd] at h
    simpa [rawChar, topBlock, topPatterns] using h.symm
  | succ N ih =>
    have h := (Finset.sum_filter_add_sum_filter_not (patterns J0 (N+1))
      (fun σ => isZero (σ (Fin.last (N+1)))) (digitProbe β t)).symm
    change rawChar β J0 (N+1) t =
      (∑ σ ∈ zeroLastPatterns J0 N, digitProbe β t σ) +
        topBlock β J0 (N+1) t at h
    rw [zero_last_sum, ih] at h
    rw [Finset.sum_range_succ _ (N+1)]
    simpa only [add_assoc] using h
private theorem shellMass_nonneg (β : ℝ) (J0 J : ℕ) (t : ℝ) :
    0 ≤ shellMass β J0 J t := Finset.sum_nonneg (fun _ _ => norm_nonneg _)
private theorem shellMass_of_lt (β : ℝ) {J0 J : ℕ} (h : J < J0) (t : ℝ) :
    shellMass β J0 J t = 0 := by
  classical
  have he : topPatterns J0 J = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro σ hs
    have hh := (Finset.mem_filter.mp hs)
    exact hh.2 ((Finset.mem_filter.mp hh.1).2 (Fin.last J) h)
  simp [shellMass, he]
/-- A nonnegative eventual geometric majorant controls every absolute
top block, including the finitely many low degrees. -/
private theorem summable_shellMass_of_geometric {β t C r : ℝ} {J0 : ℕ}
    (hr₀ : 0 ≤ r) (hr₁ : r < 1)
    (h : ∀ᶠ J : ℕ in atTop, shellMass β J0 J t ≤ C * r^J) :
    Summable (fun J : ℕ => shellMass β J0 J t) := by
  have hg : Summable (fun J : ℕ => C * r^J) :=
    (summable_geometric_of_lt_one hr₀ hr₁).mul_left C
  have hcof : ∀ᶠ J : ℕ in Filter.cofinite,
      shellMass β J0 J t ≤ C * r^J := by
    rw [Nat.cofinite_eq_atTop]
    exact h
  apply hg.of_norm_bounded_eventually
  filter_upwards [hcof] with J hJ
  simpa [Real.norm_eq_abs, abs_of_nonneg (shellMass_nonneg β J0 J t)] using hJ
/-- The top-prefix identity transfers absolute summability to the
Fourier limit. Only the scalar probe is being passed to the limit. -/
private theorem rawChar_tendsto_of_top_sum {β t : ℝ} {J0 : ℕ}
    (habs : Summable (fun J : ℕ => shellMass β J0 J t))
    (hp : ∀ N : ℕ, rawChar β J0 N t =
      baseHat t + ∑ J ∈ Finset.range (N+1), topBlock β J0 J t) :
    Tendsto (fun N : ℕ => rawChar β J0 N t) atTop
      (𝓝 (baseHat t + ∑' J : ℕ, topBlock β J0 J t)) := by
  have hb : Summable (fun J : ℕ => topBlock β J0 J t) :=
    habs.of_norm_bounded (fun J => norm_sum_le _ _)
  have hshift : Tendsto (fun N : ℕ => N+1) atTop atTop :=
    tendsto_atTop_mono (fun N => Nat.le_succ N) tendsto_id
  simpa only [hp, Function.comp_def] using
    (tendsto_const_nhds.add (hb.hasSum.tendsto_sum_nat.comp hshift) :
      Tendsto _ atTop (𝓝 (baseHat t + ∑' J : ℕ, topBlock β J0 J t)))
/-- A geometric bound on absolute mass at zero permits one cutoff
for all finite horizons and also bounds the limiting real mass. -/
private theorem exists_mass_cutoff_of_top_sum {β C r : ℝ}
    (hC : 0 ≤ C) (hr₀ : 0 ≤ r) (hr₁ : r < 1)
    (hgeo : ∀ J0 J : ℕ, J0 ≤ J → shellMass β J0 J 0 ≤ C * r^J)
    (hp : ∀ J0 N : ℕ, rawChar β J0 N 0 =
      baseHat 0 + ∑ J ∈ Finset.range (N+1), topBlock β J0 J 0) :
    ∃ J0 : ℕ, (∀ N : ℕ, ‖rawChar β J0 N 0 - 1‖ ≤ (1/2 : ℝ)) ∧
      ∃ Z : ℝ, (1/2 : ℝ) ≤ Z ∧ Z ≤ 3/2 ∧
        Tendsto (fun N : ℕ => (rawChar β J0 N 0).re) atTop (𝓝 Z) := by
  have hsmall : Tendsto (fun J : ℕ => C * r^J / (1-r)) atTop (𝓝 0) := by
    simpa only [mul_zero, zero_div] using
      ((tendsto_pow_atTop_nhds_zero_of_lt_one hr₀ hr₁).const_mul C).div_const (1-r)
  obtain ⟨J0,hcut⟩ := (eventually_atTop.mp
    (hsmall.eventually_lt_const (by norm_num : (0:ℝ) < 1/2)))
  have htail (N : ℕ) :
      (∑ J ∈ Finset.range (N+1), shellMass β J0 J 0) ≤ C*r^J0 / (1-r) := by
    by_cases hn : J0 ≤ N+1
    · let q : ℕ := N+1-J0
      have hq : N+1 = J0+q := by dsimp [q]; omega
      rw [hq, Finset.sum_range_add]
      have hz : (∑ J ∈ Finset.range J0, shellMass β J0 J 0) = 0 :=
        Finset.sum_eq_zero (fun J hJ => shellMass_of_lt β (Finset.mem_range.mp hJ) 0)
      rw [hz, zero_add]
      let g : ℕ → ℝ := fun j : ℕ => (C*r^J0)*r^j
      have hg : Summable g := (summable_geometric_of_lt_one hr₀ hr₁).mul_left _
      calc
        _ ≤ ∑ j ∈ Finset.range q, g j := by
          apply Finset.sum_le_sum
          intro j _
          have hh := hgeo J0 (J0+j) (by omega)
          simpa [g, pow_add, mul_assoc] using hh
        _ ≤ ∑' j : ℕ, g j :=
          hg.sum_le_tsum _ (fun j _ => by dsimp [g]; positivity)
        _ = C*r^J0 / (1-r) := by
          dsimp [g]
          rw [tsum_mul_left, tsum_geometric_of_lt_one hr₀ hr₁, div_eq_mul_inv]
    · have hz : (∑ J ∈ Finset.range (N+1), shellMass β J0 J 0) = 0 :=
        Finset.sum_eq_zero (fun J hJ => shellMass_of_lt β (by
          have := Finset.mem_range.mp hJ
          omega) 0)
      rw [hz]
      positivity
  have hhalf (N : ℕ) : ‖rawChar β J0 N 0 - 1‖ ≤ (1/2 : ℝ) := by
    rw [hp J0 N, baseHat_zero, add_sub_cancel_left]
    calc
      _ ≤ ∑ J ∈ Finset.range (N+1), ‖topBlock β J0 J 0‖ := norm_sum_le _ _
      _ ≤ ∑ J ∈ Finset.range (N+1), shellMass β J0 J 0 :=
        Finset.sum_le_sum (fun _ _ => norm_sum_le _ _)
      _ ≤ _ := (htail N).trans (hcut J0 le_rfl).le
  have habs : Summable (fun J : ℕ => shellMass β J0 J 0) :=
    summable_shellMass_of_geometric hr₀ hr₁ (eventually_atTop.mpr ⟨J0,hgeo J0⟩)
  have hlim := Complex.continuous_re.continuousAt.tendsto.comp
    (rawChar_tendsto_of_top_sum habs (hp J0))
  let Z : ℝ := (baseHat 0 + ∑' J : ℕ, topBlock β J0 J 0).re
  have hlimZ : Tendsto (fun N : ℕ => (rawChar β J0 N 0).re) atTop (𝓝 Z) := by
    exact hlim
  have hreal (N : ℕ) : |(rawChar β J0 N 0).re - 1| ≤ (1/2 : ℝ) := by
    have hh := Complex.abs_re_le_norm (rawChar β J0 N 0 - 1)
    simp only [Complex.sub_re, Complex.one_re] at hh
    exact hh.trans (hhalf N)
  have hbelow : (1/2 : ℝ) ≤ Z := ge_of_tendsto hlimZ
    (Filter.Eventually.of_forall (fun N => by linarith [(abs_le.mp (hreal N)).1]))
  have habove : Z ≤ (3/2 : ℝ) := le_of_tendsto' hlimZ
    (fun N => by linarith [(abs_le.mp (hreal N)).2])
  exact ⟨J0,hhalf,Z,hbelow,habove,hlim⟩
/-- The normalized finite probabilities give the scalar Fourier limits
in the Riesz product construction for Wall's Class V, part B. -/
theorem exists_finite_product_limit (β : ℝ) (hβ : β ∈ G) :
    ∃ J0 : ℕ, ∃ W : FourierWitness β, ProductExpansion β J0 W := by
  obtain ⟨B, hB, hdec⟩ := baseHat_decay
  have hb := hβ.1.le
  let r := (3/2 : ℝ)/β
  have hr : 0 ≤ r := by dsimp [r]; positivity
  have hr' : r < 1 := (div_lt_one (by linarith : 0 < β)).2 (by linarith)
  obtain ⟨J0, hfinite, Z, hZ, hZ', hmass⟩ := exists_mass_cutoff_of_top_sum
    (β := β) (C := 3*B) (r := r) (by positivity) hr hr'
    (fun i J _ => shellMass_le_of_small_frequency hb i J hB hdec
      (by rw [abs_zero]; positivity))
    (fun i N => rawChar_eq_top_sum β 0 i N)
  have hlower (N : ℕ) : (1/2 : ℝ) ≤ (rawChar β J0 N 0).re := by
    have hh := Complex.abs_re_le_norm (rawChar β J0 N 0 - 1)
    simp only [Complex.sub_re, Complex.one_re] at hh
    linarith [(abs_le.mp (hh.trans (hfinite N))).1]
  have habs (t : ℝ) : Summable (fun J : ℕ => shellMass β J0 J t) := by
    apply summable_shellMass_of_geometric (C := 3*B) (r := r) hr hr'
    have he := tendsto_atTop.1 (tendsto_pow_atTop_atTop_of_one_lt (show 1 < β by linarith))
      (4 * |t|)
    filter_upwards [he] with J hJ
    exact shellMass_le_of_small_frequency hb J0 J hB hdec (by linarith)
  exact ⟨J0, productExpansion_of_limits β J0 (productProb β J0)
    (productProb_supported β J0) Z hZ hZ' hlower hmass
    (productProb_char_normalization β J0) habs
    (fun t => rawChar_tendsto_of_top_sum (habs t) (rawChar_eq_top_sum β t J0))⟩

end Agafonov.Wall1949

#print axioms Agafonov.Wall1949.exists_finite_product_limit
