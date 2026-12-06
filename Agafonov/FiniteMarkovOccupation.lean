module
public import Agafonov.FiniteMarkovMartingale
public import Agafonov.FinitePoisson
public import Agafonov.FiniteStationary
public import Agafonov.AlmostSureConcentration
public import Mathlib.MeasureTheory.Integral.Bochner.Set
@[expose] public section

/-!
# Almost-sure occupation frequencies of finite Markov chains

This module proves the occupation-frequency conclusion of Lemma 21 of
Bienvenu, Cifuentes, and Gimbert, arXiv:2604.12457v1. The proof uses
the finite-state Poisson equation, bounded martingale differences, and
a square-subsequence argument; it does not assume aperiodicity.
-/

namespace Agafonov

open MeasureTheory ProbabilityTheory Matrix
open Filter Topology
open scoped BigOperators ENNReal Matrix

private theorem markovPoissonSum_succ_occ
    {S : Type*} [Fintype S] [DecidableEq S]
    (P : Matrix S S ℝ) (g : S → ℝ) (n : ℕ) (w : ℕ → S) :
    markovPoissonSum P g (n + 1) w =
      markovPoissonSum P g n w + markovPoissonDifference P g n w := by
  simp [markovPoissonSum, Finset.sum_range_succ]

private theorem markovPoissonSum_square_integrable
    {S : Type*} [Fintype S] [DecidableEq S]
    [MeasurableSpace S] [MeasurableSingletonClass S]
    (P : Matrix S S ℝ) (hP : P ∈ Matrix.rowStochastic ℝ S)
    (μ : S → ℝ) (hμ : μ ∈ Agafonov.MatrixNormality.ClassifierMachine.probabilitySimplex S)
    (g : S → ℝ) (n : ℕ) :
    Integrable
      (fun w : ℕ → S => (markovPoissonSum P g n w) ^ 2)
      (markovPathMeasure P hP μ hμ) := by
  let ν := markovPathMeasure P hP μ hμ
  let B := markovPoissonBound g
  let : IsProbabilityMeasure ν :=
    markovPathMeasure_isProbabilityMeasure P hP μ hμ
  have hDmeas (k : ℕ) :
      Measurable (fun w : ℕ → S => markovPoissonDifference P g k w) := by
    dsimp [markovPoissonDifference]
    exact
      ((measurable_of_countable g).comp (measurable_pi_apply (k + 1))).sub
        ((measurable_of_countable (fun s : S => (P *ᵥ g) s)).comp
          (measurable_pi_apply k))
  have hmeas : Measurable
      (fun w : ℕ → S => markovPoissonSum P g n w) := by
    unfold markovPoissonSum
    exact Finset.measurable_fun_sum (Finset.range n)
      (fun k _hk => hDmeas k)
  have hMnorm (w : ℕ → S) :
      ‖markovPoissonSum P g n w‖ ≤ (n : ℝ) * B := by
    calc
      ‖markovPoissonSum P g n w‖ =
          ‖∑ k ∈ Finset.range n, markovPoissonDifference P g k w‖ := rfl
      _ ≤ ∑ k ∈ Finset.range n,
          ‖markovPoissonDifference P g k w‖ :=
        norm_sum_le (Finset.range n)
          (fun k => markovPoissonDifference P g k w)
      _ ≤ ∑ _k ∈ Finset.range n, B := by
        apply Finset.sum_le_sum
        intro k _hk
        calc
          ‖markovPoissonDifference P g k w‖ =
              |markovPoissonDifference P g k w| := Real.norm_eq_abs _
          _ ≤ B := by
            simpa [B, markovPoissonBound] using
              markovPoissonDifference_abs_le P hP g k w
      _ = (n : ℝ) * B := by simp
  have hMInt : Integrable
      (fun w : ℕ → S => markovPoissonSum P g n w) ν :=
    Integrable.of_bound hmeas.aestronglyMeasurable
      ((n : ℝ) * B) (ae_of_all _ hMnorm)
  have hM2Int := hMInt.mul_bdd hMInt.aestronglyMeasurable
    (ae_of_all _ hMnorm)
  simpa only [pow_two] using hM2Int

private theorem markovPoisson_deviation_bound
    {S : Type*} [Fintype S] [DecidableEq S]
    [MeasurableSpace S] [MeasurableSingletonClass S]
    (P : Matrix S S ℝ) (hP : P ∈ Matrix.rowStochastic ℝ S)
    (μ : S → ℝ) (hμ : μ ∈ Agafonov.MatrixNormality.ClassifierMachine.probabilitySimplex S)
    (g : S → ℝ) (n : ℕ) (hn : 0 < n)
    (ε : ℝ) (hε : 0 < ε) :
    (markovPathMeasure P hP μ hμ)
      {w | ε ≤ |markovPoissonSum P g n w / (n : ℝ)|} ≤
        ENNReal.ofReal
          ((markovPoissonBound g) ^ 2 / (n : ℝ) / ε ^ 2) := by
  let ν := markovPathMeasure P hP μ hμ
  let B := markovPoissonBound g
  let c : ℝ := 1 / ((n : ℝ) ^ 2 * ε ^ 2)
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
  have hc : 0 < c := by
    dsimp [c]
    positivity
  have hden : 0 < (n : ℝ) ^ 2 * ε ^ 2 := by positivity
  have hM2Int := markovPoissonSum_square_integrable P hP μ hμ g n
  have hFInt : Integrable
      (fun w : ℕ → S => c * (markovPoissonSum P g n w) ^ 2) ν :=
    hM2Int.const_mul c
  have hFNonneg :
      0 ≤ᵐ[ν] fun w : ℕ → S =>
        c * (markovPoissonSum P g n w) ^ 2 :=
    ae_of_all _ (fun w => mul_nonneg hc.le (sq_nonneg _))
  have hFle (w : ℕ → S)
      (hw : ε ≤ |markovPoissonSum P g n w / (n : ℝ)|) :
      1 ≤ c * (markovPoissonSum P g n w) ^ 2 := by
    have hratio : (n : ℝ) * ε ≤
        |markovPoissonSum P g n w| := by
      have h := hw
      rw [abs_div, abs_of_pos hnR] at h
      simpa [mul_comm] using (le_div_iff₀ hnR).mp h
    have hsqAbs :
        ((n : ℝ) * ε) ^ 2 ≤
          |markovPoissonSum P g n w| ^ 2 := by
      have hmul := mul_nonneg
        (sub_nonneg.mpr hratio)
        (add_nonneg (abs_nonneg (markovPoissonSum P g n w))
          (mul_nonneg hnR.le hε.le))
      nlinarith
    have hsq :
        (n : ℝ) ^ 2 * ε ^ 2 ≤
          (markovPoissonSum P g n w) ^ 2 := by
      calc
        (n : ℝ) ^ 2 * ε ^ 2 = ((n : ℝ) * ε) ^ 2 := by ring
        _ ≤ |markovPoissonSum P g n w| ^ 2 := hsqAbs
        _ = (markovPoissonSum P g n w) ^ 2 := by simp
    calc
      1 ≤ (markovPoissonSum P g n w) ^ 2 /
          ((n : ℝ) ^ 2 * ε ^ 2) :=
        (le_div_iff₀ hden).2 (by rw [one_mul]; exact hsq)
      _ = c * (markovPoissonSum P g n w) ^ 2 := by
        dsimp [c]
        ring
  have hsecond := markovPoisson_second_moment P hP μ hμ g n
  calc
    ν {w | ε ≤ |markovPoissonSum P g n w / (n : ℝ)|} ≤
        ENNReal.ofReal
          (∫ w, c * (markovPoissonSum P g n w) ^ 2 ∂ν) :=
      hFInt.measure_le_integral hFNonneg
        (fun w hw => hFle w hw)
    _ = ENNReal.ofReal
        (c * ∫ w, (markovPoissonSum P g n w) ^ 2 ∂ν) := by
      rw [integral_const_mul]
    _ ≤ ENNReal.ofReal (c * ((n : ℝ) * B ^ 2)) := by
      apply ENNReal.ofReal_le_ofReal
      exact mul_le_mul_of_nonneg_left hsecond hc.le
    _ = ENNReal.ofReal (B ^ 2 / (n : ℝ) / ε ^ 2) := by
      congr 1
      dsimp [c]
      field_simp [ne_of_gt hnR, ne_of_gt hε]

/-- The normalized partial sums of the bounded Poisson martingale differences
converge to zero almost surely, for every initial distribution. -/
theorem markovPoissonSum_div_tendsto_zero
    {S : Type*} [Fintype S] [DecidableEq S]
    [MeasurableSpace S] [MeasurableSingletonClass S]
    (P : Matrix S S ℝ) (hP : P ∈ Matrix.rowStochastic ℝ S)
    (μ : S → ℝ) (hμ : μ ∈ Agafonov.MatrixNormality.ClassifierMachine.probabilitySimplex S)
    (g : S → ℝ) :
    ∀ᵐ w ∂(markovPathMeasure P hP μ hμ),
      Tendsto
        (fun n : ℕ => markovPoissonSum P g n w / (n : ℝ))
        atTop (𝓝 0) := by
  let ν := markovPathMeasure P hP μ hμ
  let B := markovPoissonBound g
  have hSquare : ∀ᵐ w ∂ν,
      Tendsto
        (fun n : ℕ =>
          markovPoissonSum P g ((n + 1) ^ 2) w /
            (((n + 1) ^ 2 : ℕ) : ℝ))
        atTop (𝓝 0) := by
    apply ae_tendsto_of_quadratic_tail ν
      (fun n w =>
        markovPoissonSum P g ((n + 1) ^ 2) w /
          (((n + 1) ^ 2 : ℕ) : ℝ))
      0 (B ^ 2)
    intro n ε hε
    have h := markovPoisson_deviation_bound P hP μ hμ g
      ((n + 1) ^ 2) (by positivity) ε hε
    have hcast : (((n + 1) ^ 2 : ℕ) : ℝ) = ((n : ℝ) + 1) ^ 2 := by
      push_cast
      ring
    calc ν {ω | ε ≤ |markovPoissonSum P g ((n + 1) ^ 2) ω /
            (((n + 1) ^ 2 : ℕ) : ℝ) - 0|}
        = ν {w | ε ≤ |markovPoissonSum P g ((n + 1) ^ 2) w /
            (((n + 1) ^ 2 : ℕ) : ℝ)|} := by simp only [sub_zero]
      _ ≤ _ := h
      _ = ENNReal.ofReal (B ^ 2 / ((n : ℝ) + 1) ^ 2 / ε ^ 2) := by
        rw [hcast]
  filter_upwards [hSquare] with w hw
  let U : ℕ → ℝ := fun n =>
    markovPoissonSum P g n w + (n : ℝ) * B
  let V : ℕ → ℝ := fun n =>
    (n : ℝ) * B - markovPoissonSum P g n w
  have hD (n : ℕ) :
      -B ≤ markovPoissonDifference P g n w ∧
        markovPoissonDifference P g n w ≤ B := by
    have h := markovPoissonDifference_abs_le P hP g n w
    have h' : |markovPoissonDifference P g n w| ≤ B := by
      simpa [B, markovPoissonBound] using h
    exact abs_le.mp h'
  have hUmono : Monotone U :=
    monotone_nat_of_le_succ fun n => by
      dsimp [U]
      rw [markovPoissonSum_succ_occ]
      push_cast
      linarith [(hD n).1]
  have hVmono : Monotone V :=
    monotone_nat_of_le_succ fun n => by
      dsimp [V]
      rw [markovPoissonSum_succ_occ]
      push_cast
      linarith [(hD n).2]
  have hUsq :
      (fun n : ℕ =>
        U ((n + 1) ^ 2) / (((n + 1) ^ 2 : ℕ) : ℝ)) =
      fun n : ℕ =>
        markovPoissonSum P g ((n + 1) ^ 2) w /
          (((n + 1) ^ 2 : ℕ) : ℝ) + B := by
    funext n
    dsimp [U]
    push_cast
    have hden : ((n : ℝ) + 1) ^ 2 ≠ 0 := by positivity
    field_simp [hden]
  have hVsq :
      (fun n : ℕ =>
        V ((n + 1) ^ 2) / (((n + 1) ^ 2 : ℕ) : ℝ)) =
      fun n : ℕ =>
        -(markovPoissonSum P g ((n + 1) ^ 2) w /
          (((n + 1) ^ 2 : ℕ) : ℝ)) + B := by
    funext n
    dsimp [V]
    push_cast
    have hden : ((n : ℝ) + 1) ^ 2 ≠ 0 := by positivity
    field_simp [hden]
    ring
  have hUlimSq :
      Tendsto
        (fun n : ℕ =>
          U ((n + 1) ^ 2) / (((n + 1) ^ 2 : ℕ) : ℝ))
        atTop (𝓝 B) := by
    rw [hUsq]
    simpa using hw.add_const B
  have hVlimSq :
      Tendsto
        (fun n : ℕ =>
          V ((n + 1) ^ 2) / (((n + 1) ^ 2 : ℕ) : ℝ))
        atTop (𝓝 B) := by
    rw [hVsq]
    simpa [sub_eq_add_neg] using hw.neg.add_const B
  have hUfull := tendsto_div_of_square_subsequence U B hUmono hUlimSq
  have hVfull := tendsto_div_of_square_subsequence V B hVmono hVlimSq
  have hUVeq :
      (fun n : ℕ => (U n / (n : ℝ) - V n / (n : ℝ)) / 2) =
        fun n : ℕ => markovPoissonSum P g n w / (n : ℝ) := by
    funext n
    dsimp [U, V]
    ring
  have hMfull := (hUfull.sub hVfull).div_const 2
  rw [hUVeq] at hMfull
  simpa using hMfull

/-- The Poisson equation turns centered occupation sums into a boundary
term plus the martingale partial sum. This is the telescoping identity
used in Lemma 21. -/
theorem markovPoisson_telescope
    {S : Type*} [Fintype S] [DecidableEq S]
    (P : Matrix S S ℝ) (h : S → ℝ) (f : S → ℝ) (c : ℝ)
    (w : ℕ → S) (n : ℕ)
    (hPoisson : ∀ s, h s - (P *ᵥ h) s = f s - c) :
    (∑ k ∈ Finset.range n, (f (w k) - c)) =
      h (w 0) - h (w n) + markovPoissonSum P h n w := by
  induction n with
  | zero =>
      simp [markovPoissonSum]
  | succ n ih =>
      rw [Finset.sum_range_succ, markovPoissonSum_succ_occ, ih,
        ← hPoisson (w n)]
      simp only [markovPoissonDifference]
      ring

private theorem markovPotential_boundary_div_tendsto_zero
    {S : Type*} [Fintype S]
    (h : S → ℝ) (w : ℕ → S) :
    Tendsto
      (fun n : ℕ => (h (w 0) - h (w n)) / (n : ℝ))
      atTop (𝓝 0) := by
  let C : ℝ := 2 * ∑ s : S, |h s|
  have hbound (n : ℕ) :
      |h (w 0) - h (w n)| ≤ C := by
    calc
      |h (w 0) - h (w n)| ≤ |h (w 0)| + |h (w n)| :=
        abs_sub _ _
      _ ≤ (∑ s : S, |h s|) + ∑ s : S, |h s| :=
        add_le_add
          (Finset.single_le_sum
            (fun s _ => abs_nonneg (h s)) (Finset.mem_univ (w 0)))
          (Finset.single_le_sum
            (fun s _ => abs_nonneg (h s)) (Finset.mem_univ (w n)))
      _ = C := by
        dsimp [C]
        ring
  have hupper :
      ∀ᶠ n : ℕ in atTop,
        |(h (w 0) - h (w n)) / (n : ℝ)| ≤ C / (n : ℝ) := by
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
    rw [abs_div, abs_of_pos hnR]
    exact div_le_div_of_nonneg_right (hbound n) hnR.le
  have hlim : Tendsto (fun n : ℕ => C / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat C
  have habs :
      Tendsto
        (fun n : ℕ => |(h (w 0) - h (w n)) / (n : ℝ)|)
        atTop (𝓝 0) :=
    squeeze_zero'
      (Filter.Eventually.of_forall (fun n => abs_nonneg _))
      hupper hlim
  have hnorm :
      Tendsto
        (fun n : ℕ => ‖(h (w 0) - h (w n)) / (n : ℝ)‖)
        atTop (𝓝 0) := by
    simpa only [Real.norm_eq_abs] using habs
  exact tendsto_zero_iff_norm_tendsto_zero.mpr hnorm

private theorem exists_occupation_limit
    {S : Type*} [Fintype S] [DecidableEq S] [Nonempty S]
    [MeasurableSpace S] [MeasurableSingletonClass S]
    (P : Matrix S S ℝ)
    (hP : P ∈ Matrix.rowStochastic ℝ S)
    (hirr : P.IsIrreducible)
    (μ : S → ℝ) (hμ : μ ∈ Agafonov.MatrixNormality.ClassifierMachine.probabilitySimplex S) :
    ∃ π : S → ℝ,
      FiniteMarkov.IsStationary P π ∧
      ∀ᵐ w ∂(markovPathMeasure P hP μ hμ), ∀ s : S,
        Tendsto
          (fun n : ℕ =>
            (∑ k ∈ Finset.range n,
              if w k = s then (1 : ℝ) else 0) / (n : ℝ))
          atTop (𝓝 (π s)) := by
  obtain ⟨π, hπ, _hπunique⟩ :=
    FiniteMarkov.exists_unique_stationary (P := P) hP hirr
  refine ⟨π, hπ, ?_⟩
  apply ae_all_iff.mpr
  intro s
  let f : S → ℝ := fun q => if q = s then (1 : ℝ) else 0
  have hfirst : ∑ q : S, π q * f q = π s := by
    simp [f]
  have hf : ∑ q : S, π q * (f q - π s) = 0 := by
    calc
      ∑ q : S, π q * (f q - π s) =
          ∑ q : S, (π q * f q - π q * π s) := by
            apply Finset.sum_congr rfl
            intro q _hq
            ring
      _ = (∑ q : S, π q * f q) -
          ∑ q : S, π q * π s := Finset.sum_sub_distrib _ _
      _ = π s - (∑ q : S, π q) * π s := by
            rw [hfirst, ← Finset.sum_mul]
      _ = 0 := by
            rw [hπ.1.2]
            ring
  obtain ⟨h, hh⟩ := FiniteMarkov.exists_poisson_solution
    hP hirr hπ (fun q => f q - π s) hf
  have hPoisson (q : S) :
      h q - (P *ᵥ h) q = f q - π s := by
    simpa using congrFun hh q
  have hMart :
      ∀ᵐ w ∂(markovPathMeasure P hP μ hμ),
        Tendsto
          (fun n : ℕ => markovPoissonSum P h n w / (n : ℝ))
          atTop (𝓝 0) :=
    markovPoissonSum_div_tendsto_zero P hP μ hμ h
  have hState :
      ∀ᵐ w ∂(markovPathMeasure P hP μ hμ),
        Tendsto
          (fun n : ℕ =>
            (∑ k ∈ Finset.range n, f (w k)) / (n : ℝ))
          atTop (𝓝 (π s)) := by
    filter_upwards [hMart] with w hw
    have hboundary := markovPotential_boundary_div_tendsto_zero h w
    have hsumlim := (hboundary.add hw).add_const (π s)
    let count : ℕ → ℝ := fun n =>
      ∑ k ∈ Finset.range n, f (w k)
    have hnum (n : ℕ) :
        count n - (n : ℝ) * π s =
          h (w 0) - h (w n) + markovPoissonSum P h n w := by
      calc
        count n - (n : ℝ) * π s =
            (∑ k ∈ Finset.range n, f (w k)) -
              ∑ k ∈ Finset.range n, π s := by
                simp [count]
        _ = ∑ k ∈ Finset.range n, (f (w k) - π s) := by
              rw [← Finset.sum_sub_distrib]
        _ = h (w 0) - h (w n) + markovPoissonSum P h n w :=
          markovPoisson_telescope P h f (π s) w n hPoisson
    have hEq :
        (fun n : ℕ => count n / (n : ℝ)) =ᶠ[atTop]
          (fun n : ℕ =>
            ((h (w 0) - h (w n)) / (n : ℝ) +
              markovPoissonSum P h n w / (n : ℝ)) + π s) := by
      filter_upwards [eventually_gt_atTop 0] with n hn
      have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
      have hcount :
          count n = (n : ℝ) * π s +
            (h (w 0) - h (w n) + markovPoissonSum P h n w) := by
        linarith [hnum n]
      rw [hcount]
      field_simp [hnR]
      ring
    simpa using hsumlim.congr' hEq.symm
  simpa [f] using hState

/-- For every irreducible finite row-stochastic chain, every stationary
law `π` and every initial law, almost surely the empirical frequency of
each state converges to its stationary probability. This is Lemma 21 of
Bienvenu, Cifuentes, and Gimbert, arXiv:2604.12457v1. -/
theorem finiteMarkov_occupation_ae
    {S : Type*} [Fintype S] [DecidableEq S]
    [MeasurableSpace S] [MeasurableSingletonClass S]
    (P : Matrix S S ℝ)
    (hP : P ∈ Matrix.rowStochastic ℝ S)
    (hirr : P.IsIrreducible)
    (π : S → ℝ) (hπ : FiniteMarkov.IsStationary P π)
    (μ : S → ℝ) (hμ : μ ∈ Agafonov.MatrixNormality.ClassifierMachine.probabilitySimplex S) :
    ∀ᵐ w ∂(markovPathMeasure P hP μ hμ), ∀ s : S,
      Tendsto
        (fun n : ℕ =>
          (∑ k ∈ Finset.range n,
            if w k = s then (1 : ℝ) else 0) / (n : ℝ))
        atTop (𝓝 (π s)) := by
  have hne : Nonempty S := by
    by_contra h
    have : IsEmpty S := not_nonempty_iff.mp h
    have h1 := hπ.1.2
    simp at h1
  obtain ⟨π₀, hπ₀, hae⟩ := exists_occupation_limit P hP hirr μ hμ
  have heq : π = π₀ :=
    (FiniteMarkov.exists_unique_stationary hP hirr).unique hπ hπ₀
  subst heq
  exact hae

end Agafonov
