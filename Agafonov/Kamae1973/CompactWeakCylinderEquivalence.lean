import Agafonov.Kamae1973.CompactProductMarginal
import Agafonov.Kamae1973.CompactPrefixApproximation
import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
import Mathlib.Tactic.Linarith

/-!
# Equivalence of finite-window and weak-orbit normality

Finite-window tests determine weak convergence of the empirical orbit
measures because continuous observables on the compact sequence space are
uniformly approximated by continuous finite-prefix observables.

Kamae (1973), Section 1, pp. 121–124.
-/

namespace Agafonov.Kamae1973

open Filter Topology MeasureTheory
open scoped BigOperators

private theorem abs_average_sub_le
    (f g : ℕ → ℝ) (ε : ℝ)
    (hfg : ∀ i, |f i - g i| ≤ ε)
    (N : ℕ) (hN : 0 < N) :
    |(∑ i ∈ Finset.range N, f i) / (N : ℝ) -
      (∑ i ∈ Finset.range N, g i) / (N : ℝ)| ≤ ε := by
  have hNreal : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
  have hsumUpper :
      (∑ i ∈ Finset.range N, f i) -
        (∑ i ∈ Finset.range N, g i) ≤ (N : ℝ) * ε := by
    rw [← Finset.sum_sub_distrib]
    calc
      ∑ i ∈ Finset.range N, (f i - g i) ≤
          ∑ i ∈ Finset.range N, ε :=
        Finset.sum_le_sum fun i hi => (abs_le.mp (hfg i)).2
      _ = (N : ℝ) * ε := by simp
  have hsumLower :
      -((N : ℝ) * ε) ≤
        (∑ i ∈ Finset.range N, f i) -
          (∑ i ∈ Finset.range N, g i) := by
    rw [← Finset.sum_sub_distrib]
    calc
      -((N : ℝ) * ε) =
          ∑ i ∈ Finset.range N, (-ε) := by simp
      _ ≤ ∑ i ∈ Finset.range N, (f i - g i) :=
        Finset.sum_le_sum fun i hi => (abs_le.mp (hfg i)).1
  have hlow :
      -ε ≤
        ((∑ i ∈ Finset.range N, f i) -
          (∑ i ∈ Finset.range N, g i)) / (N : ℝ) := by
    apply (le_div_iff₀ hNreal).2
    nlinarith [hsumLower]
  have hupp :
      ((∑ i ∈ Finset.range N, f i) -
        (∑ i ∈ Finset.range N, g i)) / (N : ℝ) ≤ ε := by
    apply (div_le_iff₀ hNreal).2
    nlinarith [hsumUpper]
  rw [← sub_div]
  exact abs_le.mpr ⟨hlow, hupp⟩

private theorem integral_abs_sub_le
    {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ]
    {f g : α → ℝ}
    (hf : Integrable f μ) (hg : Integrable g μ)
    (ε : ℝ) (hfg : ∀ x, |f x - g x| ≤ ε) :
    |(∫ x, f x ∂μ) - ∫ x, g x ∂μ| ≤ ε := by
  have hsub : Integrable (fun x => f x - g x) μ := hf.sub hg
  have hupper :
      (∫ x, f x ∂μ) - ∫ x, g x ∂μ ≤ ε := by
    rw [← integral_sub hf hg]
    calc
      ∫ x, (f x - g x) ∂μ ≤ ∫ x, (ε : ℝ) ∂μ :=
        integral_mono_ae hsub (integrable_const ε)
          (ae_of_all μ fun x => (abs_le.mp (hfg x)).2)
      _ = ε := by
        simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
  have hlower :
      -ε ≤ (∫ x, f x ∂μ) - ∫ x, g x ∂μ := by
    rw [← integral_sub hf hg]
    calc
      -ε = ∫ x, (-ε : ℝ) ∂μ := by
        simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
      _ ≤ ∫ x, (f x - g x) ∂μ :=
        integral_mono_ae (integrable_const (-ε)) hsub
          (ae_of_all μ fun x => (abs_le.mp (hfg x)).1)
  exact abs_le.mpr ⟨hlower, hupper⟩

private theorem continuous_integrable_of_compact
    {α : Type*} [TopologicalSpace α] [CompactSpace α]
    [MeasurableSpace α] [OpensMeasurableSpace α]
    (μ : Measure α) [IsFiniteMeasure μ]
    (f : α → ℝ) (hf : Continuous f) :
    Integrable f μ :=
  BoundedContinuousFunction.integrable μ
    (BoundedContinuousFunction.mkOfCompact ⟨f, hf⟩)

private theorem compactNormal_of_weak
    {X : Type*} [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X]
    (P : Measure X) [IsProbabilityMeasure P] (ξ : ℕ → X)
    (hweak : IsCompactWeakNormal P ξ) :
    IsCompactNormal P ξ := by
  intro r F hF
  have hprefix :
      Continuous (fun ω : ℕ → X => fun j : Fin r => ω j.val) := by
    exact continuous_pi fun j => continuous_apply j.val
  have htest :
      Continuous (fun ω : ℕ → X => F (fun j : Fin r => ω j.val)) :=
    hF.comp hprefix
  have hlim := hweak
    (fun ω : ℕ → X => F (fun j : Fin r => ω j.val)) htest
  rw [← integral_infinitePi_prefix P r F hF]
  exact hlim

private theorem compactWeakNormal_of_normal
    {X : Type*} [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X]
    (P : Measure X) [IsProbabilityMeasure P] (ξ : ℕ → X)
    (hnormal : IsCompactNormal P ξ) :
    IsCompactWeakNormal P ξ := by
  intro F hF
  refine Metric.tendsto_atTop.mpr ?_
  intro ε hε
  let δ : ℝ := ε / 3
  have hδ : 0 < δ := by
    dsimp [δ]
    linarith
  obtain ⟨r, G, hG, happrox⟩ :=
    exists_prefix_approx_unrestricted F hF δ hδ
  let H : (ℕ → X) → ℝ :=
    fun ω => G (fun j : Fin r => ω j.val)
  have hprefix :
      Continuous (fun ω : ℕ → X => fun j : Fin r => ω j.val) := by
    exact continuous_pi fun j => continuous_apply j.val
  have hH : Continuous H := by
    dsimp [H]
    exact hG.comp hprefix
  let μ : Measure (ℕ → X) :=
    Measure.infinitePi (fun _ : ℕ => P)
  letI : IsProbabilityMeasure μ := by
    dsimp [μ]
    infer_instance
  let L : ℝ := ∫ ω : ℕ → X, F ω ∂μ
  let M : ℝ := ∫ ω : ℕ → X, H ω ∂μ
  let A : ℕ → ℝ := fun N =>
    (∑ i ∈ Finset.range N, F (compactShift ξ i)) / (N : ℝ)
  let B : ℕ → ℝ := fun N =>
    (∑ i ∈ Finset.range N, H (compactShift ξ i)) / (N : ℝ)
  have hFint : Integrable F μ :=
    continuous_integrable_of_compact μ F hF
  have hHint : Integrable H μ :=
    continuous_integrable_of_compact μ H hH
  have hpoint (ω : ℕ → X) : |F ω - H ω| ≤ δ := by
    simpa [H] using happrox ω
  have hI : |L - M| ≤ δ := by
    dsimp [L, M]
    exact integral_abs_sub_le μ hFint hHint δ hpoint
  have hfinite := hnormal r G hG
  rw [← integral_infinitePi_prefix P r G hG] at hfinite
  have hB : Tendsto B atTop (𝓝 M) := by
    exact hfinite
  have hAclose (N : ℕ) (hN : 0 < N) : |A N - B N| ≤ δ := by
    dsimp [A, B]
    exact abs_average_sub_le
      (fun i => F (compactShift ξ i))
      (fun i => H (compactShift ξ i))
      δ
      (fun i => hpoint (compactShift ξ i))
      N hN
  obtain ⟨N₀, hN₀⟩ := (Metric.tendsto_atTop.mp hB) δ hδ
  refine ⟨max 1 N₀, ?_⟩
  intro N hN
  have hNge : N₀ ≤ N :=
    le_trans (le_max_right 1 N₀) hN
  have hNpos : 0 < N :=
    lt_of_lt_of_le (by decide : 0 < 1) (le_trans (le_max_left 1 N₀) hN)
  have hABdist : dist (A N) (B N) ≤ δ := by
    simpa only [Real.dist_eq] using hAclose N hNpos
  have hBMdist : dist (B N) M < δ := hN₀ N hNge
  have hI' : |M - L| ≤ δ := by
    simpa only [abs_sub_comm] using hI
  have hMLdist : dist M L ≤ δ := by
    simpa only [Real.dist_eq] using hI'
  have hfinal : dist (A N) L < ε := by
    calc
      dist (A N) L ≤ dist (A N) (B N) + dist (B N) L :=
        dist_triangle _ _ _
      _ ≤ δ + (dist (B N) M + dist M L) :=
        add_le_add hABdist (dist_triangle _ _ _)
      _ < ε := by
        dsimp [δ] at hBMdist hMLdist ⊢
        linarith
  simpa [A, L, μ] using hfinal

/-- The finite-window and weak-orbit formulations of Bernoulli normality agree.
Kamae (1973), Section 1, pp. 121–124. -/
theorem isCompactNormal_iff_weak
    {X : Type*} [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X]
    (P : Measure X) [IsProbabilityMeasure P] (ξ : ℕ → X) :
    IsCompactNormal P ξ ↔ IsCompactWeakNormal P ξ := by
  constructor
  · intro hnormal
    exact compactWeakNormal_of_normal P ξ hnormal
  · intro hweak
    exact compactNormal_of_weak P ξ hweak

end Agafonov.Kamae1973

#print axioms Agafonov.Kamae1973.isCompactNormal_iff_weak
