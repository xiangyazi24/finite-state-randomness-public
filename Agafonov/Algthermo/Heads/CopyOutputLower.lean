module
public import Agafonov.Algthermo.Heads.AdaptiveFamily
public import Agafonov.Algthermo.Heads.WindowCapitalLaw
public import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
@[expose] public section

/-!
# Adaptive dimension from the fair even ranks of a copy stream

For the output of Theorem E in *Selection-based multi-head Kamae–Weiss*
(§3.7), every word of length `2*n` determines the first `n` fair even
ranks. The resulting cylinder mass bound and the finite capital sum
give a geometric bound for excessive adaptive capital.
-/

namespace Agafonov.Algthermo.Heads

open Filter MeasureTheory Multihead
open scoped BigOperators ENNReal Classical

noncomputable section

private theorem evenPrefix_capital_sum {q k n : ℕ} (G : AdaptiveMultiheadGambler (Fin 2) (Fin q) k) :
    (∑ w : Fin n → Fin 2, G.finiteNormalizedCapital (List.ofFn w)) = (2 : ℝ)^n := by
  have h (w : Fin n → Fin 2) :
      G.finiteNormalizedCapital (List.ofFn w) =
        (blockTrace G [] G.start (fun _ => 0) (List.ofFn w)).factors.prod := rfl
  simpa only [h] using blockTrace_uniform_sum G [] G.start (fun _ => 0) n

private theorem evenPrefix_bad_mass {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (x : Ω → ℕ → Fin 2)
    (hcyl : ∀ n (w : Fin (2*n) → Fin 2),
      μ {ω | (fun i => x ω i.val) = w} ≤ ((2 : ℝ≥0∞)⁻¹)^n)
    {q k : ℕ} (G : AdaptiveMultiheadGambler (Fin 2) (Fin q) k)
    (r : ℝ) (hr : 0 < r) (n : ℕ) :
    μ {ω | (2*r)^n ≤ G.finiteNormalizedCapital (prefixList (x ω) (2*n))} ≤
      ENNReal.ofReal ((r⁻¹)^n) := by
  let C (w : Fin (2*n) → Fin 2) := G.finiteNormalizedCapital (List.ofFn w)
  let B := Finset.univ.filter (fun w => (2*r)^n ≤ C w)
  let W (ω : Ω) (i : Fin (2*n)) := x ω i.val
  have hsum : (B.card : ℝ) * (2*r)^n ≤ (2 : ℝ)^(2*n) := by
    calc
      _ = ∑ _w ∈ B, (2*r)^n := by simp [nsmul_eq_mul]
      _ ≤ ∑ w ∈ B, C w := Finset.sum_le_sum (fun _ hw => (Finset.mem_filter.mp hw).2)
      _ ≤ ∑ w, C w := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun w _ _ => G.finiteNormalizedCapital_nonneg _)
      _ = _ := evenPrefix_capital_sum G
  have hreal : (B.card : ℝ) * ((2 : ℝ)⁻¹)^n ≤ (r⁻¹)^n := by
    have hp : (0 : ℝ) < (2*r)^n := by positivity
    apply (le_of_mul_le_mul_right ?_ hp)
    calc
      _ = (B.card : ℝ) * (2*r)^n * ((2 : ℝ)⁻¹)^n := by ring
      _ ≤ (2 : ℝ)^(2*n) * ((2 : ℝ)⁻¹)^n := by gcongr
      _ = (r⁻¹)^n * (2*r)^n := by
        rw [pow_mul, ← mul_pow, ← mul_pow]
        congr 1
        field_simp [hr.ne']
  have hmass := ENNReal.ofReal_le_ofReal hreal
  rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast,
    ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_inv_of_pos (by norm_num),
    ENNReal.ofReal_ofNat] at hmass
  have he : {ω | (2*r)^n ≤ G.finiteNormalizedCapital (prefixList (x ω) (2*n))} =
      ⋃ w ∈ B, {ω | W ω = w} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
    constructor
    · intro h
      exact ⟨W ω, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩, rfl⟩
    · rintro ⟨w, hw, rfl⟩
      exact (Finset.mem_filter.mp hw).2
  rw [he]
  calc
    _ ≤ ∑ w ∈ B, μ {ω | W ω = w} := measure_biUnion_finset_le _ _
    _ ≤ ∑ _w ∈ B, ((2 : ℝ≥0∞)⁻¹)^n := Finset.sum_le_sum (fun w _ => hcyl n w)
    _ = (B.card : ℝ≥0∞) * ((2 : ℝ≥0∞)⁻¹)^n := by simp [nsmul_eq_mul]
    _ ≤ _ := hmass

/-- A cylinder bound of `2^(-n)` on words of length `2*n` gives an
almost-sure eventual normalized capital bound of `(2*r)^n`, for
every fixed machine and every `r > 1`. -/
theorem ae_evenPrefix_capital_bound {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (x : Ω → ℕ → Fin 2)
    (hcyl : ∀ n (w : Fin (2*n) → Fin 2),
      μ {ω | (fun i => x ω i.val) = w} ≤ ((2 : ℝ≥0∞)⁻¹)^n)
    {q k : ℕ} (G : AdaptiveMultiheadGambler (Fin 2) (Fin q) k)
    (r : ℝ) (hr : 1 < r) :
    ∀ᵐ ω ∂μ, ∀ᶠ n : ℕ in atTop,
      G.finiteNormalizedCapital (prefixList (x ω) (2*n)) < (2*r)^n := by
  let E (n : ℕ) : Set Ω := {ω | (2*r)^n ≤ G.finiteNormalizedCapital (prefixList (x ω) (2*n))}
  have hr₀ : 0 < r := zero_lt_one.trans hr
  have hinv : ‖r⁻¹‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr₀)]
    rw [inv_eq_one_div]
    exact (div_lt_iff₀ hr₀).2 (by simpa using hr)
  have hs := summable_geometric_of_norm_lt_one hinv
  have hsum : (∑' n, μ (E n)) ≠ ∞ :=
    ne_top_of_le_ne_top hs.tsum_ofReal_ne_top
      (tsum_le_tsum (evenPrefix_bad_mass μ x hcyl G r hr₀))
  simpa only [E, Set.mem_ofPred_eq, not_le] using ae_eventually_notMem (μ := μ) hsum

private theorem binaryGale_succ_le {q k : ℕ} (G : AdaptiveMultiheadGambler (Fin 2) (Fin q) k)
    (x : ℕ → Fin 2) (c s : ℝ) (hc : 0 ≤ c) (n : ℕ) :
    G.gale c s (prefixList x (n+1)) ≤ (2 : ℝ)^s * G.gale c s (prefixList x n) := by
  have hfac : G.factor (G.betState x n) (x n) ≤ 2 := by
    have h := Finset.single_le_sum (f := fun a => G.factor (G.betState x n) a)
      (fun a _ => G.factor_nonneg _ a) (Finset.mem_univ (x n))
    simpa only [G.sum_factor, Fintype.card_fin, Nat.cast_ofNat] using h
  simp only [AdaptiveMultiheadGambler.gale, AdaptiveMultiheadGambler.finiteCapital,
    Fintype.card_fin, Nat.cast_ofNat, prefix_length, Nat.cast_succ]
  rw [AdaptiveMultiheadGambler.prefixList_snoc', G.finiteNormalizedCapital_snoc,
    G.finiteBetState_prefix]
  have hr : (2 : ℝ)^((s-1)*((n : ℝ)+1)) * 2 =
      (2 : ℝ)^s * (2 : ℝ)^((s-1)*(n : ℝ)) := by
    calc
      _ = (2 : ℝ)^((s-1)*((n : ℝ)+1)) * (2 : ℝ)^(1 : ℝ) := by simp only [Real.rpow_one]
      _ = (2 : ℝ)^((s-1)*((n : ℝ)+1)+1) := (Real.rpow_add (by norm_num) _ _).symm
      _ = (2 : ℝ)^(s+(s-1)*(n : ℝ)) := by congr 1; ring
      _ = _ := Real.rpow_add (by norm_num) _ _
  calc
    _ ≤ (2 : ℝ)^((s-1)*((n : ℝ)+1)) *
        (c * (G.finiteNormalizedCapital (prefixList x n) * 2)) := by
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hfac (G.finiteNormalizedCapital_nonneg _)) hc) (by positivity)
    _ = _ := by
      rw [show (2 : ℝ)^((s-1)*((n : ℝ)+1)) * (c *
          (G.finiteNormalizedCapital (prefixList x n) * 2)) =
          ((2 : ℝ)^((s-1)*((n : ℝ)+1)) * 2) *
            (c * G.finiteNormalizedCapital (prefixList x n)) by ring, hr]
      ring

private theorem evenPrefix_gale_bound {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (x : Ω → ℕ → Fin 2)
    (hcyl : ∀ n (w : Fin (2*n) → Fin 2),
      μ {ω | (fun i => x ω i.val) = w} ≤ ((2 : ℝ≥0∞)⁻¹)^n)
    {q k : ℕ} (G : AdaptiveMultiheadGambler (Fin 2) (Fin q) k)
    (s : ℚ) (hs : (s : ℝ) < 1/2) :
    ∀ᵐ ω ∂μ, ∀ᶠ n : ℕ in atTop, G.gale 1 (s : ℝ) (prefixList (x ω) (2*n)) ≤ 1 := by
  let r := (2 : ℝ)^(1-2*(s : ℝ))
  have hr : 1 < r := Real.one_lt_rpow (by norm_num) (by linarith)
  filter_upwards [ae_evenPrefix_capital_bound μ x hcyl G r hr] with ω hω
  filter_upwards [hω] with n hn
  simp only [AdaptiveMultiheadGambler.gale, AdaptiveMultiheadGambler.finiteCapital,
    Fintype.card_fin, Nat.cast_ofNat, one_mul, prefix_length, Nat.cast_mul]
  refine (mul_le_mul_of_nonneg_left hn.le (by positivity)).trans ?_
  have htwo : 2*r = (2 : ℝ)^(2-2*(s : ℝ)) := by
    dsimp only [r]
    calc
      _ = (2 : ℝ)^(1 : ℝ) * (2 : ℝ)^(1-2*(s : ℝ)) := by rw [Real.rpow_one]
      _ = _ := by rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; congr 1; ring
  rw [htwo, ← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2),
    ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
  rw [show ((s : ℝ)-1)*(2*(n : ℝ))+(2-2*(s : ℝ))*(n : ℝ) = 0 by ring, Real.rpow_zero]

/-- If every output prefix of length `2*n` has probability at most
`2^(-n)`, almost every output has adaptive dimension at least one half
at every finite positive head count. -/
theorem ae_adim_ge_half_of_evenPrefix_mass {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (x : Ω → ℕ → Fin 2)
    (hcyl : ∀ n (w : Fin (2*n) → Fin 2),
      μ {ω | (fun i => x ω i.val) = w} ≤ ((2 : ℝ≥0∞)⁻¹)^n) :
    ∀ᵐ ω ∂μ, ∀ h : ℕ, 0 < h → (1/2 : ℝ) ≤ adim h {x ω} := by
  have hfull : ∀ᵐ ω ∂μ, ∀ k q (G : AdaptiveMultiheadGambler (Fin 2) (Fin q) k)
      (s : ℚ), (s : ℝ) < 1/2 →
      ∀ᶠ n : ℕ in atTop, G.gale 1 (s : ℝ) (prefixList (x ω) (2*n)) ≤ 1 := by
    apply ae_all_iff.mpr
    intro k
    apply ae_all_iff.mpr
    intro q
    let := adaptiveGambler_countable q k
    apply ae_all_iff.mpr
    intro G
    apply ae_all_iff.mpr
    intro s
    by_cases hs : (s : ℝ) < 1/2
    · filter_upwards [evenPrefix_gale_bound μ x hcyl G s hs] with ω hω
      exact fun _ => hω
    · exact ae_of_all μ (fun _ h => (hs h).elim)
  filter_upwards [hfull] with ω hω
  intro h hh
  apply le_csInf ⟨2, adaptiveParameters_above_one (by decide) hh _ (by norm_num)⟩
  intro t ht
  by_contra! htt
  obtain ⟨s, hts, hs⟩ := exists_rat_btwn htt
  obtain ⟨_, _, q, _, G, c, hc, hwin⟩ := ht
  obtain ⟨K,hK⟩ := eventually_atTop.mp (hω (h-1) q G s hs)
  have hb (n : ℕ) (hn : 2*K ≤ n) : G.gale 1 (s : ℝ) (prefixList (x ω) n) ≤ 2 := by
    have hk : K ≤ n/2 := by omega
    have he := hK (n/2) hk
    have hmod : n = 2*(n/2) ∨ n = 2*(n/2)+1 := by omega
    rcases hmod with hn' | hn'
    · rw [hn']
      exact he.trans (by norm_num)
    · calc
        _ ≤ (2 : ℝ)^(s : ℝ) * G.gale 1 (s : ℝ) (prefixList (x ω) (2*(n/2))) := by
          simpa only [← hn'] using binaryGale_succ_le G (x ω) 1 (s : ℝ) (by norm_num) (2*(n/2))
        _ ≤ (2 : ℝ)^(s : ℝ) * 1 := mul_le_mul_of_nonneg_left he (by positivity)
        _ ≤ 2 := by
          rw [mul_one]
          calc
            _ ≤ (2 : ℝ)^(1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
            _ = _ := Real.rpow_one _
  let V (n : ℕ) := G.gale 1 (s : ℝ) (prefixList (x ω) n)
  have hv (n : ℕ) : V n ≤ 2 + ∑ i ∈ Finset.range (2*K), V i := by
    have hpos (i : ℕ) : 0 ≤ V i := G.gale_nonneg zero_le_one _ _
    by_cases hn : 2*K ≤ n
    · exact (hb n hn).trans (le_add_of_nonneg_right (Finset.sum_nonneg (fun i _ => hpos i)))
    · exact (Finset.single_le_sum (fun i _ => hpos i) (Finset.mem_range.mpr (by omega))).trans
        (le_add_of_nonneg_left (by norm_num))
  obtain ⟨n, hn⟩ := hwin (x ω) (Set.mem_singleton _) (c*(2 + ∑ i ∈ Finset.range (2*K), V i)+1)
  have hcV : G.gale c (s : ℝ) (prefixList (x ω) n) = c * V n := by
    dsimp [V, AdaptiveMultiheadGambler.gale, AdaptiveMultiheadGambler.finiteCapital]
    ring
  have hle := (gale_mono G hc hts.le (prefixList (x ω) n)).trans
    (hcV.le.trans (mul_le_mul_of_nonneg_left (hv n) hc))
  linarith

end
end Agafonov.Algthermo.Heads
