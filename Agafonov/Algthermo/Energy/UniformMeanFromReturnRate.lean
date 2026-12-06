module
public import Agafonov.Algthermo.Energy.ReturnRateUniformMean
public import Mathlib.Algebra.Order.Floor.Semiring
@[expose] public section

/-!
# Uniform mean from a typical return rate

This proves the identification of the maximal rate in the active-class lemma following Lemma Rates.

Typical tuples may be supplied only along a positive affine stride. One
rounds the letter horizon down with denominator `μ+2ε` and up with
denominator `μ-2ε`, with the rounding measured in entire strides. The
finite-horizon comparisons then squeeze the deterministic uniform mean.
-/

namespace Agafonov.Algthermo.Energy

open Agafonov.Algthermo Filter Topology
open scoped BigOperators

/-- At any tolerance the high-probability families can be taken along
one positive affine sequence of return counts. -/
def ReturnRateTypicalAffine {b : ℕ} (A : List (Fin b) → ℝ)
    (v : List (Fin b)) (μ θ : ℝ) : Prop :=
  ∀ ε > (0 : ℝ), ∃ a c : ℕ, 0 < a ∧ ∀ δ > (0 : ℝ), ∀ᶠ m : ℕ in atTop,
    ∃ T : Finset (Fin (a * m + c) → {y : List (Fin b) // FirstReturnWord v y}),
      1 - δ ≤ (∑ Y ∈ T, ∏ i, firstReturnWeight (Y i)) ∧
      ∀ Y ∈ T,
        ((a * m + c : ℕ) : ℝ) * (μ - ε) ≤ ((returnTupleCylinderWord Y).length : ℝ) ∧
        ((returnTupleCylinderWord Y).length : ℝ) ≤ ((a * m + c : ℕ) : ℝ) * (μ + ε) ∧
        ((a * m + c : ℕ) : ℝ) * (θ - ε) ≤ A (returnTupleCylinderWord Y) ∧
        A (returnTupleCylinderWord Y) ≤ ((a * m + c : ℕ) : ℝ) * (θ + ε)

private noncomputable def uniformRateRound (d : ℝ) (a c N : ℕ) : ℕ :=
  ⌊((N : ℝ) / d - (c : ℝ)) / (a : ℝ)⌋₊

private theorem uniformRateRound_bounds (d : ℝ) (hd : 0 < d)
    (a c : ℕ) (ha : 0 < a) :
    ∀ᶠ N : ℕ in atTop,
      ((a * uniformRateRound d a c N + c : ℕ) : ℝ) ≤ (N : ℝ) / d ∧
      (N : ℝ) / d < ((a * (uniformRateRound d a c N + 1) + c : ℕ) : ℝ) := by
  have haR : (0 : ℝ) < a := Nat.cast_pos.mpr ha
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop ((c : ℝ) * d)] with N hN
  have hx : 0 ≤ (N : ℝ) / d - c := sub_nonneg.mpr ((le_div_iff₀ hd).2 hN)
  have hl := (le_div_iff₀ haR).1 (Nat.floor_le (div_nonneg hx haR.le))
  have hh := (div_lt_iff₀ haR).1 (Nat.lt_floor_add_one (((N : ℝ) / d - c) / a))
  simp only [uniformRateRound, Nat.cast_add, Nat.cast_mul, Nat.cast_one]
  constructor
  · linarith only [hl]
  · linarith only [hh]

private theorem uniformRateRound_tendsto (d : ℝ) (hd : 0 < d)
    (a c : ℕ) (ha : 0 < a) (j : ℕ) :
    Tendsto (fun N => uniformRateRound d a c N + j) atTop atTop := by
  have haR : (0 : ℝ) < a := Nat.cast_pos.mpr ha
  have hm : Tendsto (uniformRateRound d a c) atTop atTop := by
    apply tendsto_atTop.2
    intro m
    filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop
      (((m : ℝ) * a + c) * d)] with N hN
    have he := (le_div_iff₀ hd).2 hN
    have hf : (m : ℝ) ≤ ((N : ℝ) / d - c) / a :=
      (le_div_iff₀ haR).2 (by linarith only [he])
    exact (Nat.le_floor_iff ((Nat.cast_nonneg m).trans hf)).2 hf
  exact tendsto_atTop_mono (fun N => Nat.le_add_right _ _) hm

private theorem uniformRate_const_div_nat (K : ℝ) :
    Tendsto (fun N : ℕ => K / (N : ℝ)) atTop (𝓝 0) := by
  have h := tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  simpa only [Function.comp_apply, div_eq_mul_inv, mul_zero] using h.const_mul K

private theorem uniformRateRound_ratio (d : ℝ) (hd : 0 < d) (a c : ℕ) (ha : 0 < a)
    (j : ℕ) :
    Tendsto (fun N : ℕ => (((a * (uniformRateRound d a c N + j) + c : ℕ) : ℝ) / (N : ℝ)))
      atTop (𝓝 d⁻¹) := by
  have hlow : Tendsto (fun N : ℕ => d⁻¹ - (a : ℝ) / N) atTop (𝓝 d⁻¹) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub (uniformRate_const_div_nat (a : ℝ))
  have hhigh : Tendsto (fun N : ℕ => d⁻¹ + ((a * j : ℕ) : ℝ) / N) atTop (𝓝 d⁻¹) := by
    simpa only [add_zero] using tendsto_const_nhds.add (uniformRate_const_div_nat ((a * j : ℕ) : ℝ))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hhigh
  · filter_upwards [uniformRateRound_bounds d hd a c ha, eventually_ge_atTop (1 : ℕ)] with N hf hN
    have hN' : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.succ_le_iff.mp hN)
    have hh := hf.2
    have hl : (N : ℝ) / d - (a : ℝ) ≤ ((a * uniformRateRound d a c N + c : ℕ) : ℝ) := by
      rw [Nat.mul_add, Nat.mul_one, Nat.cast_add, Nat.cast_add] at hh
      rw [Nat.cast_add]
      linarith only [hh]
    have hj : ((a * uniformRateRound d a c N + c : ℕ) : ℝ) ≤
        ((a * (uniformRateRound d a c N + j) + c : ℕ) : ℝ) := by
      exact_mod_cast Nat.add_le_add_right
        (Nat.mul_le_mul_left a (Nat.le_add_right (uniformRateRound d a c N) j)) c
    calc
      _ = ((N : ℝ) / d - a) / N := by field_simp [hN'.ne', hd.ne']
      _ ≤ _ := div_le_div_of_nonneg_right (hl.trans hj) hN'.le
  · filter_upwards [uniformRateRound_bounds d hd a c ha, eventually_ge_atTop (1 : ℕ)] with N hf hN
    have hN' : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.succ_le_iff.mp hN)
    have hupper : ((a * (uniformRateRound d a c N + j) + c : ℕ) : ℝ) ≤
        (N : ℝ) / d + ((a * j : ℕ) : ℝ) := by
      rw [Nat.mul_add, Nat.cast_add, Nat.cast_add]
      have h := hf.1
      rw [Nat.cast_add] at h
      linarith only [h]
    calc
      _ ≤ ((N : ℝ) / d + ((a * j : ℕ) : ℝ)) / N := div_le_div_of_nonneg_right hupper hN'.le
      _ = _ := by field_simp [hN'.ne', hd.ne']

private theorem uniformRate_tuple_mass_mem {b n : ℕ} (hb : 2 ≤ b) {v : List (Fin b)} (hv : v ≠ [])
    (T : Finset (Fin n → {y : List (Fin b) // FirstReturnWord v y})) :
    0 ≤ (∑ Y ∈ T, ∏ i, firstReturnWeight (Y i)) ∧
      (∑ Y ∈ T, ∏ i, firstReturnWeight (Y i)) ≤ 1 := by
  let P : PlantingLaw {y : List (Fin b) // FirstReturnWord v y} (fun _ => 0) :=
    ⟨firstReturnWeight, firstReturnWeight_nonneg, firstReturnWeight_hasSum hb hv, by simp⟩
  have hq := (plantingIIDTupleLaw P (fun _ => le_rfl) n).total
  have h0 (Y : Fin n → {y : List (Fin b) // FirstReturnWord v y}) :
      0 ≤ ∏ i, firstReturnWeight (Y i) := Finset.prod_nonneg fun i _ => firstReturnWeight_nonneg (Y i)
  exact ⟨Finset.sum_nonneg fun Y _ => h0 Y,
    (hq.summable.sum_le_tsum T (fun Y _ => h0 Y)).trans_eq hq.tsum_eq⟩

private theorem uniformRate_squeeze_error {a B C M r δ γ : ℝ}
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hδ : 1 - a ≤ δ) (hB : 0 ≤ B) (hγ : 0 ≤ γ)
    (hC : C ≤ r + γ) (hM : M ≤ a * C + (1 - a) * B) :
    M ≤ r + γ + δ * (B + |r|) := by
  have h1 := mul_le_mul_of_nonneg_left hC ha0
  have h2 := mul_le_mul_of_nonneg_right ha1 hγ
  have h3 := mul_le_mul_of_nonneg_left
    (add_le_add_left (neg_le_abs r) B) (sub_nonneg.mpr ha1)
  have h4 := mul_le_mul_of_nonneg_right hδ (add_nonneg hB (abs_nonneg r))
  nlinarith only [h1, h2, h3, h4, hM]

/-- A typical rate along a positive affine sequence of return counts
determines the limit of the deterministic uniform means. -/
theorem uniformEnergy_tendsto_of_typicalReturnRate {b : ℕ} (hb : 2 ≤ b)
    {v : List (Fin b)} (hv : v ≠ []) (A : List (Fin b) → ℝ) (B μ θ : ℝ)
    (hB0 : 0 ≤ B) (hμ : 0 < μ)
    (hsub : ∀ u z, A (u ++ z) ≤ A u + A z) (hB : ∀ u, |A u| ≤ B * u.length)
    (htyp : ReturnRateTypicalAffine A v μ θ) :
    Tendsto (uniformEnergyAtLength A) atTop (𝓝 (θ / μ)) := by
  let r := θ / μ
  let U : ℝ → ℝ := fun e => B + (θ + e - B * (μ - e)) / (μ + 2 * e)
  let L : ℝ → ℝ := fun e => B + (θ - e - B * (μ + e)) / (μ - 2 * e)
  have hU0 : U 0 = r := by dsimp [U, r]; field_simp [hμ.ne']; ring
  have hL0 : L 0 = r := by dsimp [L, r]; field_simp [hμ.ne']; ring
  have hID : ContinuousAt (fun x : ℝ => x) 0 := continuousAt_id
  have hU : Tendsto U (𝓝 0) (𝓝 r) := by
    have h : ContinuousAt U 0 := by
      unfold U
      apply continuousAt_const.add
      apply ContinuousAt.div
      · exact (continuousAt_const.add hID).sub (continuousAt_const.mul (continuousAt_const.sub hID))
      · exact continuousAt_const.add (continuousAt_const.mul hID)
      · simpa only [mul_zero, add_zero] using hμ.ne'
    change Tendsto U (𝓝 0) (𝓝 (U 0)) at h
    rwa [hU0] at h
  have hL : Tendsto L (𝓝 0) (𝓝 r) := by
    have h : ContinuousAt L 0 := by
      unfold L
      apply continuousAt_const.add
      apply ContinuousAt.div
      · exact (continuousAt_const.sub hID).sub (continuousAt_const.mul (continuousAt_const.add hID))
      · exact continuousAt_const.sub (continuousAt_const.mul hID)
      · simpa only [mul_zero, sub_zero] using hμ.ne'
    change Tendsto L (𝓝 0) (𝓝 (L 0)) at h
    rwa [hL0] at h
  apply Metric.tendsto_nhds.mpr
  intro η hη
  have hUp := (tendsto_order.1 hU).2 (r + η / 4) (by linarith)
  have hLo := (tendsto_order.1 hL).1 (r - η / 4) (by linarith)
  obtain ⟨s, hs, hball⟩ := Metric.eventually_nhds_iff.mp (hUp.and hLo)
  let ε := min (s / 2) (μ / 4)
  have hε : 0 < ε := lt_min (by positivity) (by positivity)
  have hεμ : 2 * ε < μ := by
    have he : ε ≤ μ / 4 := min_le_right _ _
    linarith
  have hdist : dist ε 0 < s := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hε]
    have he : ε ≤ s / 2 := min_le_left _ _
    linarith
  obtain ⟨hUε, hLε⟩ := hball hdist
  let δ := η / (4 * (B + |r| + 1))
  have hdDen : 0 < B + |r| + 1 := by positivity
  have hδ : 0 < δ := div_pos hη (mul_pos (by norm_num) hdDen)
  have hδerr : δ * (B + |r|) ≤ η / 4 := by
    calc
      _ ≤ δ * (B + |r| + 1) := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) hδ.le
      _ = _ := by dsimp only [δ]; field_simp [hdDen.ne']
  obtain ⟨a, c, ha, hfamily⟩ := htyp ε hε
  let dU := μ + 2 * ε
  let dL := μ - 2 * ε
  have hdU : 0 < dU := by dsimp only [dU]; positivity
  have hdL : 0 < dL := sub_pos.mpr hεμ
  let mU : ℕ → ℕ := uniformRateRound dU a c
  let mL : ℕ → ℕ := fun N => uniformRateRound dL a c N + 1
  let CU : ℕ → ℝ := fun N =>
    B + (((a * mU N + c : ℕ) : ℝ) / N) * (θ + ε - B * (μ - ε))
  let CL : ℕ → ℝ := fun N =>
    B + (((a * mL N + c : ℕ) : ℝ) / N) * (θ - ε - B * (μ + ε))
  have hmU : Tendsto mU atTop atTop := by
    simpa only [mU, Nat.add_zero] using uniformRateRound_tendsto dU hdU a c ha 0
  have hmL : Tendsto mL atTop atTop := uniformRateRound_tendsto dL hdL a c ha 1
  have hCU : Tendsto CU atTop (𝓝 (U ε)) := by
    have hh := (tendsto_const_nhds (x := B)).add
      ((uniformRateRound_ratio dU hdU a c ha 0).mul_const (θ + ε - B * (μ - ε)))
    simpa only [CU, mU, dU, U, Nat.add_zero, div_eq_mul_inv, mul_comm] using hh
  have hCL : Tendsto CL atTop (𝓝 (L ε)) := by
    have hh := (tendsto_const_nhds (x := B)).add
      ((uniformRateRound_ratio dL hdL a c ha 1).mul_const (θ - ε - B * (μ + ε)))
    simpa only [CL, mL, dL, L, div_eq_mul_inv, mul_comm] using hh
  have hCUev := (tendsto_order.1 hCU).2 (r + η / 2) (by linarith only [hUε, hη])
  have hCLev := (tendsto_order.1 hCL).1 (r - η / 2) (by linarith only [hLε, hη])
  have hupper : ∀ᶠ N : ℕ in atTop, uniformEnergyAtLength A N < r + η := by
    filter_upwards [hmU.eventually (hfamily δ hδ), uniformRateRound_bounds dU hdU a c ha, hCUev,
      eventually_ge_atTop (1 : ℕ)] with N hF hround hC hN
    have hNpos : 0 < N := Nat.succ_le_iff.mp hN
    have hNR : (0 : ℝ) < N := Nat.cast_pos.mpr hNpos
    let n := a * mU N + c
    obtain ⟨T, hmass, hgood⟩ := hF
    have hl : (n : ℝ) * (μ + ε) ≤ (N : ℝ) := by
      have h1 : (n : ℝ) * dU ≤ N := (le_div_iff₀ hdU).1 hround.1
      have h2 : μ + ε ≤ dU := by dsimp only [dU]; linarith only [hε]
      exact (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)).trans h1
    have hshort (Y : _) (hY : Y ∈ T) : (returnTupleCylinderWord Y).length ≤ N := by
      exact_mod_cast ((hgood Y hY).2.1.trans hl)
    have huv := returnRate_uniformEnergy_le_of_short (show 0 < b by omega) hNpos A B
      ((n : ℝ) * (μ - ε)) ((n : ℝ) * (θ + ε)) hsub hB0 hB T hshort
      (fun Y hY => (hgood Y hY).1) (fun Y hY => (hgood Y hY).2.2.2)
    have hCe :
        ((n : ℝ) * (θ + ε) + B * ((N : ℝ) - (n : ℝ) * (μ - ε))) / N = CU N := by
      dsimp only [CU, n]
      field_simp [hNR.ne']
      ring
    simp only [hCe] at huv
    have hmass01 := uniformRate_tuple_mass_mem hb hv T
    have hx := uniformRate_squeeze_error hmass01.1 hmass01.2
      (show 1 - (∑ Y ∈ T, ∏ i, firstReturnWeight (Y i)) ≤ δ by linarith only [hmass])
      hB0 (show 0 ≤ η / 2 by positivity) hC.le huv
    exact hx.trans_lt (by linarith only [hδerr, hη])
  have hlower : ∀ᶠ N : ℕ in atTop, r - η < uniformEnergyAtLength A N := by
    filter_upwards [hmL.eventually (hfamily δ hδ), uniformRateRound_bounds dL hdL a c ha, hCLev,
      eventually_ge_atTop (1 : ℕ)] with N hF hround hC hN
    have hNpos : 0 < N := Nat.succ_le_iff.mp hN
    have hNR : (0 : ℝ) < N := Nat.cast_pos.mpr hNpos
    let n := a * mL N + c
    obtain ⟨T, hmass, hgood⟩ := hF
    let H := max N (T.sup fun Y => (returnTupleCylinderWord Y).length)
    have hH (Y : _) (hY : Y ∈ T) : (returnTupleCylinderWord Y).length ≤ H :=
      (Finset.le_sup (f := fun Y => (returnTupleCylinderWord Y).length) hY).trans (le_max_right _ _)
    have hl : (N : ℝ) ≤ (n : ℝ) * (μ - ε) := by
      have h1 : (N : ℝ) < (n : ℝ) * dL := (div_lt_iff₀ hdL).1 hround.2
      have h2 : dL ≤ μ - ε := by dsimp only [dL]; linarith only [hε]
      exact h1.le.trans (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _))
    have hlong (Y : _) (hY : Y ∈ T) : N ≤ (returnTupleCylinderWord Y).length := by
      exact_mod_cast (hl.trans (hgood Y hY).1)
    have hlv := returnRate_le_uniformEnergy_of_long (show 0 < b by omega) hNpos (show N ≤ H from le_max_left N _)
      A B ((n : ℝ) * (μ + ε)) ((n : ℝ) * (θ - ε)) hsub hB0 hB T hH hlong
      (fun Y hY => (hgood Y hY).2.1) (fun Y hY => (hgood Y hY).2.2.1)
    have hCe :
        ((n : ℝ) * (θ - ε) - B * ((n : ℝ) * (μ + ε) - (N : ℝ))) / N = CL N := by
      dsimp only [CL, n]
      field_simp [hNR.ne']
      ring
    simp only [hCe] at hlv
    let mass := ∑ Y ∈ T, ∏ i, firstReturnWeight (Y i)
    have hmass01 := uniformRate_tuple_mass_mem hb hv T
    have hnegM : -uniformEnergyAtLength A N ≤ mass * (-CL N) + (1 - mass) * B := by
      dsimp only [mass]
      nlinarith only [hlv]
    have hnegC : -CL N ≤ -r + η / 2 := by linarith only [hC]
    have hx := uniformRate_squeeze_error hmass01.1 hmass01.2
      (show 1 - mass ≤ δ by dsimp only [mass]; linarith only [hmass])
      hB0 (show 0 ≤ η / 2 by positivity) hnegC hnegM
    rw [abs_neg] at hx
    linarith only [hx, hδerr, hη]
  filter_upwards [hlower, hupper] with N hlo hhi
  rw [Real.dist_eq]
  change |uniformEnergyAtLength A N - r| < η
  rw [abs_lt]
  constructor <;> linarith only [hlo, hhi]

/-- The frozen uniform mean is the typical energy per return divided by the
typical number of letters per return. -/
theorem uniformMeanEnergy_eq_of_typicalReturnRate {b : ℕ} (hb : 2 ≤ b)
    {v : List (Fin b)} (hv : v ≠ []) (A : List (Fin b) → ℝ) (B μ θ : ℝ)
    (hB0 : 0 ≤ B) (hμ : 0 < μ)
    (hsub : ∀ u z, A (u ++ z) ≤ A u + A z) (hB : ∀ u, |A u| ≤ B * u.length)
    (htyp : ReturnRateTypicalAffine A v μ θ) :
    uniformMeanEnergy A = θ / μ :=
  (uniformEnergy_tendsto_of_typicalReturnRate hb hv A B μ θ hB0 hμ hsub hB htyp).limsup_eq


end Agafonov.Algthermo.Energy
