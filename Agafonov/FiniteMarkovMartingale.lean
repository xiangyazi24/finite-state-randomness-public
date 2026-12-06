module
public import Agafonov.FiniteMarkovCondExp
public import Agafonov.FinitePoisson
public import Mathlib.Probability.Martingale.Basic
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
@[expose] public section

/-!
# Bounded martingale differences for finite Markov paths

This module proves the martingale-difference and second-moment estimates
used in Lemma 21 of Bienvenu, Cifuentes, and Gimbert,
*Characterizing normality via automata and random matrix products*,
arXiv:2604.12457v1. The path starts from an arbitrary probability vector;
no irreducibility or aperiodicity assumption is needed for these estimates.
-/

namespace Agafonov

open MeasureTheory ProbabilityTheory Matrix
open scoped BigOperators ENNReal ProbabilityTheory Matrix

variable {S : Type*} [Fintype S] [DecidableEq S]
  [MeasurableSpace S] [MeasurableSingletonClass S]

/-- The centered one-step Poisson increment along a Markov path. -/
def markovPoissonDifference (P : Matrix S S ℝ) (g : S → ℝ)
    (k : ℕ) (w : ℕ → S) : ℝ :=
  g (w (k + 1)) - (P *ᵥ g) (w k)

/-- The partial sum of the first n Poisson increments. -/
def markovPoissonSum (P : Matrix S S ℝ) (g : S → ℝ)
    (n : ℕ) (w : ℕ → S) : ℝ :=
  ∑ k ∈ Finset.range n, markovPoissonDifference P g k w

omit [DecidableEq S] in
/-- A uniform bound for the increments, equal to twice the sum of the
absolute values of the observable. -/
def markovPoissonBound (g : S → ℝ) : ℝ :=
  2 * ∑ s : S, |g s|

omit [DecidableEq S] [MeasurableSpace S] [MeasurableSingletonClass S] in
private theorem markovPoissonBound_nonneg (g : S → ℝ) :
    0 ≤ markovPoissonBound g := by
  unfold markovPoissonBound
  exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => abs_nonneg _)

omit [MeasurableSpace S] [MeasurableSingletonClass S] in
private theorem markovPoisson_mulVec_norm_le
    (P : Matrix S S ℝ) (hP : P ∈ Matrix.rowStochastic ℝ S)
    (g : S → ℝ) (s : S) :
    ‖(P *ᵥ g) s‖ ≤ ∑ u : S, |g u| := by
  change |∑ u : S, P s u * g u| ≤ ∑ u : S, |g u|
  calc
    |∑ u : S, P s u * g u| ≤
        ∑ u : S, |P s u * g u| :=
      Finset.abs_sum_le_sum_abs _ _
    _ = ∑ u : S, P s u * |g u| := by
      apply Finset.sum_congr rfl
      intro u _hu
      rw [abs_mul, abs_of_nonneg (Matrix.nonneg_of_mem_rowStochastic hP)]
    _ ≤ ∑ u : S, |g u| := by
      apply Finset.sum_le_sum
      intro u _hu
      calc
        P s u * |g u| ≤ 1 * |g u| :=
          mul_le_mul_of_nonneg_right
            (Matrix.le_one_of_mem_rowStochastic hP) (abs_nonneg _)
        _ = |g u| := one_mul _

omit [MeasurableSpace S] [MeasurableSingletonClass S] in
private theorem markovPoissonDifference_norm_le
    (P : Matrix S S ℝ) (hP : P ∈ Matrix.rowStochastic ℝ S)
    (g : S → ℝ) (k : ℕ) (w : ℕ → S) :
    ‖markovPoissonDifference P g k w‖ ≤ markovPoissonBound g := by
  calc
    ‖markovPoissonDifference P g k w‖ ≤
        ‖g (w (k + 1))‖ + ‖(P *ᵥ g) (w k)‖ :=
      norm_sub_le _ _
    _ ≤ (∑ s : S, |g s|) + (∑ s : S, |g s|) :=
      add_le_add
        (by
          rw [Real.norm_eq_abs]
          exact Finset.single_le_sum
            (fun s _hs => abs_nonneg (g s))
            (Finset.mem_univ (w (k + 1))))
        (markovPoisson_mulVec_norm_le P hP g (w k))
    _ = markovPoissonBound g := by
      simp only [markovPoissonBound]
      ring

omit [MeasurableSpace S] [MeasurableSingletonClass S] in
/-- Every martingale increment is bounded by twice the total absolute
mass of the observable. -/
theorem markovPoissonDifference_abs_le
    (P : Matrix S S ℝ) (hP : P ∈ Matrix.rowStochastic ℝ S)
    (g : S → ℝ) (k : ℕ) (w : ℕ → S) :
    |markovPoissonDifference P g k w| ≤ 2 * ∑ s : S, |g s| := by
  simpa [markovPoissonBound, Real.norm_eq_abs] using
    (markovPoissonDifference_norm_le P hP g k w)

omit [Fintype S] [DecidableEq S] [MeasurableSingletonClass S] in
private theorem markovPoisson_history_comp_measurable
    (n : ℕ) (f : (Finset.Iic n → S) → ℝ) (hf : Measurable f) :
    Measurable[MeasurableSpace.pi.comap (Preorder.frestrictLe n)]
      (fun w : ℕ → S => f (Preorder.frestrictLe n w)) := by
  intro t ht
  apply (MeasurableSpace.measurableSet_comap).2
  exact ⟨f ⁻¹' t, hf ht, rfl⟩

omit [DecidableEq S] in
private theorem markovPoissonDifference_stronglyMeasurable
    (P : Matrix S S ℝ) (g : S → ℝ) (k : ℕ) :
    StronglyMeasurable[markovPathFiltration (S := S) (k + 1)]
      (fun w : ℕ → S => markovPoissonDifference P g k w) := by
  let iNext : Finset.Iic (k + 1) :=
    ⟨k + 1, Finset.mem_Iic.mpr le_rfl⟩
  let iCurr : Finset.Iic (k + 1) :=
    ⟨k, Finset.mem_Iic.mpr (Nat.le_succ k)⟩
  let fHist : (Finset.Iic (k + 1) → S) → ℝ :=
    fun x => g (x iNext) - (P *ᵥ g) (x iCurr)
  have hfHist : Measurable fHist := measurable_of_countable _
  rw [markovPathFiltration_eq_comap_frestrictLe (S := S) (k + 1)]
  have hcomp :=
    markovPoisson_history_comp_measurable (k + 1) fHist hfHist
  have heq :
      (fun w : ℕ → S => markovPoissonDifference P g k w) =
        fun w => fHist (Preorder.frestrictLe (k + 1) w) := by
    funext w
    simp [markovPoissonDifference, fHist, iNext, iCurr,
      Preorder.frestrictLe_apply]
  rw [heq]
  exact hcomp.stronglyMeasurable

omit [DecidableEq S] in
private theorem markovPoissonPredictable_stronglyMeasurable
    (P : Matrix S S ℝ) (g : S → ℝ) (k : ℕ) :
    StronglyMeasurable[markovPathFiltration (S := S) k]
      (fun w : ℕ → S => (P *ᵥ g) (w k)) := by
  let iLast : Finset.Iic k :=
    ⟨k, Finset.mem_Iic.mpr le_rfl⟩
  let fHist : (Finset.Iic k → S) → ℝ :=
    fun x => (P *ᵥ g) (x iLast)
  have hfHist : Measurable fHist := measurable_of_countable _
  rw [markovPathFiltration_eq_comap_frestrictLe (S := S) k]
  have hcomp := markovPoisson_history_comp_measurable k fHist hfHist
  have heq :
      (fun w : ℕ → S => (P *ᵥ g) (w k)) =
        fun w => fHist (Preorder.frestrictLe k w) := by
    funext w
    simp [fHist, iLast, Preorder.frestrictLe_apply]
  rw [heq]
  exact hcomp.stronglyMeasurable

private theorem markovPoisson_eval_integrable
    (g : S → ℝ) (k : ℕ) (P : Matrix S S ℝ)
    (hP : P ∈ Matrix.rowStochastic ℝ S)
    (μ : S → ℝ) (hμ : μ ∈ Agafonov.MatrixNormality.ClassifierMachine.probabilitySimplex S) :
    Integrable (fun w : ℕ → S => g (w k))
      (markovPathMeasure P hP μ hμ) := by
  let ν := markovPathMeasure P hP μ hμ
  let : IsProbabilityMeasure ν :=
    markovPathMeasure_isProbabilityMeasure P hP μ hμ
  have hmeas : Measurable (fun w : ℕ → S => g (w k)) :=
    (measurable_of_countable g).comp (measurable_pi_apply k)
  have hbase : 0 ≤ ∑ s : S, |g s| :=
    Finset.sum_nonneg (fun s _hs => abs_nonneg (g s))
  have hbound (w : ℕ → S) :
      ‖g (w k)‖ ≤ markovPoissonBound g := by
    rw [Real.norm_eq_abs]
    calc
      |g (w k)| ≤ ∑ s : S, |g s| :=
        Finset.single_le_sum
          (fun s _hs => abs_nonneg (g s)) (Finset.mem_univ (w k))
      _ ≤ markovPoissonBound g := by
        unfold markovPoissonBound
        linarith [hbase]
  exact Integrable.of_bound hmeas.aestronglyMeasurable
    (markovPoissonBound g) (ae_of_all _ hbound)

private theorem markovPoissonPredictable_integrable
    (P : Matrix S S ℝ) (hP : P ∈ Matrix.rowStochastic ℝ S)
    (g : S → ℝ) (k : ℕ) (μ : S → ℝ) (hμ : μ ∈ Agafonov.MatrixNormality.ClassifierMachine.probabilitySimplex S) :
    Integrable (fun w : ℕ → S => (P *ᵥ g) (w k))
      (markovPathMeasure P hP μ hμ) := by
  let ν := markovPathMeasure P hP μ hμ
  let : IsProbabilityMeasure ν :=
    markovPathMeasure_isProbabilityMeasure P hP μ hμ
  have hmeas : Measurable (fun w : ℕ → S => (P *ᵥ g) (w k)) :=
    (measurable_of_countable (fun s : S => (P *ᵥ g) s)).comp
      (measurable_pi_apply k)
  have hbase : 0 ≤ ∑ s : S, |g s| :=
    Finset.sum_nonneg (fun s _hs => abs_nonneg (g s))
  have hbound (w : ℕ → S) :
      ‖(P *ᵥ g) (w k)‖ ≤ markovPoissonBound g := by
    calc
      ‖(P *ᵥ g) (w k)‖ ≤ ∑ s : S, |g s| :=
        markovPoisson_mulVec_norm_le P hP g (w k)
      _ ≤ markovPoissonBound g := by
        unfold markovPoissonBound
        linarith [hbase]
  exact Integrable.of_bound hmeas.aestronglyMeasurable
    (markovPoissonBound g) (ae_of_all _ hbound)

private theorem markovPoissonDifference_integrable
    (P : Matrix S S ℝ) (hP : P ∈ Matrix.rowStochastic ℝ S)
    (g : S → ℝ) (k : ℕ) (μ : S → ℝ) (hμ : μ ∈ Agafonov.MatrixNormality.ClassifierMachine.probabilitySimplex S) :
    Integrable (fun w : ℕ → S => markovPoissonDifference P g k w)
      (markovPathMeasure P hP μ hμ) := by
  let ν := markovPathMeasure P hP μ hμ
  let : IsProbabilityMeasure ν :=
    markovPathMeasure_isProbabilityMeasure P hP μ hμ
  have hsm :
      StronglyMeasurable (fun w : ℕ → S => markovPoissonDifference P g k w) :=
    (markovPoissonDifference_stronglyMeasurable P g k).mono
      ((markovPathFiltration (S := S)).le (k + 1))
  exact Integrable.of_bound hsm.aestronglyMeasurable
    (markovPoissonBound g)
    (ae_of_all _ (fun w => markovPoissonDifference_norm_le P hP g k w))

private theorem markovPoissonDifference_condExp_zero
    (P : Matrix S S ℝ) (hP : P ∈ Matrix.rowStochastic ℝ S)
    (μ : S → ℝ) (hμ : μ ∈ Agafonov.MatrixNormality.ClassifierMachine.probabilitySimplex S)
    (g : S → ℝ) (k : ℕ) :
    MeasureTheory.condExp (markovPathFiltration (S := S) k)
      (markovPathMeasure P hP μ hμ)
      (fun w : ℕ → S => markovPoissonDifference P g k w)
      =ᵐ[markovPathMeasure P hP μ hμ] 0 := by
  let ν := markovPathMeasure P hP μ hμ
  let ℱ := markovPathFiltration (S := S)
  let : IsProbabilityMeasure ν :=
    markovPathMeasure_isProbabilityMeasure P hP μ hμ
  have hnextInt := markovPoisson_eval_integrable g (k + 1) P hP μ hμ
  have hprevInt := markovPoissonPredictable_integrable P hP g k μ hμ
  have hprevSM := markovPoissonPredictable_stronglyMeasurable P g k
  have hsub := condExp_sub hnextInt hprevInt (ℱ k)
  have hnext :=
    markovPathMeasure_condExp_next P hP μ hμ k g
  have hprev :=
    condExp_of_stronglyMeasurable (ℱ.le k) hprevSM hprevInt
  have hprevAE : _ =ᵐ[ν] _ :=
    Filter.Eventually.of_forall fun w => congrFun hprev w
  have hcancel := hnext.sub hprevAE
  change MeasureTheory.condExp (ℱ k) ν (fun w : ℕ → S =>
    g (w (k + 1)) - (P *ᵥ g) (w k)) =ᵐ[ν] 0
  filter_upwards [hsub, hcancel] with w hsub' hcancel'
  rw [hcancel', Pi.sub_apply, sub_self] at hsub'
  exact hsub'

omit [DecidableEq S] [MeasurableSpace S] [MeasurableSingletonClass S] in
private theorem markovPoissonSum_succ
    (P : Matrix S S ℝ) (g : S → ℝ) (n : ℕ) (w : ℕ → S) :
    markovPoissonSum P g (n + 1) w =
      markovPoissonSum P g n w + markovPoissonDifference P g n w := by
  simp [markovPoissonSum, Finset.sum_range_succ]

private theorem markovPoissonSum_integrable
    (P : Matrix S S ℝ) (hP : P ∈ Matrix.rowStochastic ℝ S)
    (μ : S → ℝ) (hμ : μ ∈ Agafonov.MatrixNormality.ClassifierMachine.probabilitySimplex S)
    (g : S → ℝ) (n : ℕ) :
    Integrable (fun w : ℕ → S => markovPoissonSum P g n w)
      (markovPathMeasure P hP μ hμ) := by
  exact integrable_finsetSum (Finset.range n)
    (fun k _hk => markovPoissonDifference_integrable P hP g k μ hμ)

/-- The partial sums of the Poisson increments form a martingale for the
natural filtration of the Markov path, from any initial distribution. -/
theorem markovMartingale
    (P : Matrix S S ℝ) (hP : P ∈ Matrix.rowStochastic ℝ S)
    (μ : S → ℝ) (hμ : μ ∈ Agafonov.MatrixNormality.ClassifierMachine.probabilitySimplex S)
    (g : S → ℝ) :
    MeasureTheory.Martingale
      (fun (n : ℕ) (w : ℕ → S) => markovPoissonSum P g n w)
      (markovPathFiltration (S := S))
      (markovPathMeasure P hP μ hμ) := by
  let ν := markovPathMeasure P hP μ hμ
  let ℱ := markovPathFiltration (S := S)
  let : IsProbabilityMeasure ν :=
    markovPathMeasure_isProbabilityMeasure P hP μ hμ
  have hadp :
      StronglyAdapted ℱ (fun (n : ℕ) (w : ℕ → S) => markovPoissonSum P g n w) := by
    intro n
    have hsum : StronglyMeasurable[ℱ n]
        (fun w : ℕ → S => ∑ k ∈ Finset.range n,
          (markovPoissonDifference P g k w : ℝ)) := by
      refine Finset.stronglyMeasurable_fun_sum (Finset.range n) ?_
      intro k hk
      have hk' : k < n := Finset.mem_range.mp hk
      exact (markovPoissonDifference_stronglyMeasurable P g k).mono
        (ℱ.mono (Nat.succ_le_of_lt hk'))
    simpa only [markovPoissonSum] using hsum
  have hint : ∀ n, Integrable (fun w : ℕ → S => markovPoissonSum P g n w) ν :=
    fun n => markovPoissonSum_integrable P hP μ hμ g n
  have hzero :
      ∀ n, ν[fun w : ℕ → S =>
        markovPoissonSum P g (n + 1) w - markovPoissonSum P g n w |
          ℱ n] =ᵐ[ν] 0 := by
    intro n
    have hinc :
        (fun w : ℕ → S =>
          markovPoissonSum P g (n + 1) w - markovPoissonSum P g n w) =
        fun w => markovPoissonDifference P g n w := by
      funext w
      rw [markovPoissonSum_succ]
      ring
    rw [hinc]
    exact markovPoissonDifference_condExp_zero P hP μ hμ g n
  exact MeasureTheory.martingale_of_condExp_sub_eq_zero_nat hadp hint hzero

omit [MeasurableSpace S] [MeasurableSingletonClass S] in
private theorem markovPoissonSum_norm_le
    (P : Matrix S S ℝ) (hP : P ∈ Matrix.rowStochastic ℝ S)
    (g : S → ℝ) (n : ℕ) (w : ℕ → S) :
    ‖markovPoissonSum P g n w‖ ≤ (n : ℝ) * markovPoissonBound g := by
  calc
    ‖markovPoissonSum P g n w‖ =
        ‖∑ k ∈ Finset.range n, markovPoissonDifference P g k w‖ := rfl
    _ ≤ ∑ k ∈ Finset.range n, ‖markovPoissonDifference P g k w‖ :=
      norm_sum_le (Finset.range n) (fun k => markovPoissonDifference P g k w)
    _ ≤ ∑ _k ∈ Finset.range n, markovPoissonBound g := by
      apply Finset.sum_le_sum
      intro k _hk
      exact markovPoissonDifference_norm_le P hP g k w
    _ = (n : ℝ) * markovPoissonBound g := by simp

/-- Orthogonality of distinct martingale increments: every cross term
has zero integral. -/
theorem markovPoisson_cross_term
    (P : Matrix S S ℝ) (hP : P ∈ Matrix.rowStochastic ℝ S)
    (μ : S → ℝ) (hμ : μ ∈ Agafonov.MatrixNormality.ClassifierMachine.probabilitySimplex S)
    (g : S → ℝ) {i j : ℕ} (hij : i < j) :
    ∫ w, markovPoissonDifference P g i w *
      markovPoissonDifference P g j w ∂markovPathMeasure P hP μ hμ = 0 := by
  let ν := markovPathMeasure P hP μ hμ
  let ℱ := markovPathFiltration (S := S)
  let : IsProbabilityMeasure ν :=
    markovPathMeasure_isProbabilityMeasure P hP μ hμ
  have hDiInt := markovPoissonDifference_integrable P hP g i μ hμ
  have hDjInt := markovPoissonDifference_integrable P hP g j μ hμ
  have hDjBound (w : ℕ → S) :
      ‖markovPoissonDifference P g j w‖ ≤ markovPoissonBound g :=
    markovPoissonDifference_norm_le P hP g j w
  have hProdInt : Integrable
      (fun w => markovPoissonDifference P g i w *
        markovPoissonDifference P g j w) ν :=
    hDiInt.mul_bdd hDjInt.aestronglyMeasurable
      (ae_of_all _ hDjBound)
  have hDiSM :
      StronglyMeasurable[ℱ j] (fun w : ℕ → S => markovPoissonDifference P g i w) :=
    (markovPoissonDifference_stronglyMeasurable P g i).mono
      (ℱ.mono (Nat.succ_le_of_lt hij))
  have hDjCond :
      ν[fun w : ℕ → S => markovPoissonDifference P g j w | ℱ j] =ᵐ[ν] 0 := by
    simpa [ν, ℱ] using
      (markovPoissonDifference_condExp_zero P hP μ hμ g j)
  calc
    ∫ w, markovPoissonDifference P g i w *
        markovPoissonDifference P g j w ∂ν =
      ∫ w, ν[fun w => markovPoissonDifference P g i w *
        markovPoissonDifference P g j w | ℱ j] w ∂ν := by
          symm
          exact integral_condExp (ℱ.le j)
    _ = ∫ w, markovPoissonDifference P g i w *
        ν[fun w => markovPoissonDifference P g j w | ℱ j] w ∂ν :=
      integral_congr_ae
        (condExp_mul_of_stronglyMeasurable_left hDiSM hProdInt hDjInt)
    _ = 0 := by
      calc
        _ = ∫ w, (0 : ℝ) ∂ν := by
          apply integral_congr_ae
          filter_upwards [hDjCond] with w hw
          simp only [hw, Pi.zero_apply, mul_zero]
        _ = 0 := by simp

private theorem markovPoissonSum_cross_term
    (P : Matrix S S ℝ) (hP : P ∈ Matrix.rowStochastic ℝ S)
    (μ : S → ℝ) (hμ : μ ∈ Agafonov.MatrixNormality.ClassifierMachine.probabilitySimplex S)
    (g : S → ℝ) (n : ℕ) :
    ∫ w, markovPoissonSum P g n w *
      markovPoissonDifference P g n w ∂markovPathMeasure P hP μ hμ = 0 := by
  let ν := markovPathMeasure P hP μ hμ
  have hterms : ∀ i ∈ Finset.range n,
      Integrable (fun w : ℕ → S =>
        markovPoissonDifference P g i w *
          markovPoissonDifference P g n w) ν := by
    intro i hi
    exact (markovPoissonDifference_integrable P hP g i μ hμ).mul_bdd
      (markovPoissonDifference_integrable P hP g n μ hμ).aestronglyMeasurable
      (ae_of_all _ (fun w =>
        markovPoissonDifference_norm_le P hP g n w))
  have hfun :
      (fun w : ℕ → S => markovPoissonSum P g n w *
        markovPoissonDifference P g n w) =
      fun w => ∑ i ∈ Finset.range n,
        markovPoissonDifference P g i w *
          markovPoissonDifference P g n w := by
    funext w
    simp [markovPoissonSum, Finset.sum_mul]
  calc
    ∫ w, markovPoissonSum P g n w *
        markovPoissonDifference P g n w ∂ν =
      ∫ w, ∑ i ∈ Finset.range n,
        markovPoissonDifference P g i w *
          markovPoissonDifference P g n w ∂ν := by
            rw [hfun]
    _ = ∑ i ∈ Finset.range n,
        ∫ w, markovPoissonDifference P g i w *
          markovPoissonDifference P g n w ∂ν :=
      integral_finsetSum (Finset.range n) hterms
    _ = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      exact markovPoisson_cross_term P hP μ hμ g
        (Finset.mem_range.mp hi)

private theorem markovPoisson_increment_square_integral_le
    (P : Matrix S S ℝ) (hP : P ∈ Matrix.rowStochastic ℝ S)
    (μ : S → ℝ) (hμ : μ ∈ Agafonov.MatrixNormality.ClassifierMachine.probabilitySimplex S)
    (g : S → ℝ) (k : ℕ) :
    ∫ w, (markovPoissonDifference P g k w)^2
      ∂markovPathMeasure P hP μ hμ ≤ (markovPoissonBound g)^2 := by
  let ν := markovPathMeasure P hP μ hμ
  let : IsProbabilityMeasure ν :=
    markovPathMeasure_isProbabilityMeasure P hP μ hμ
  have hDInt := markovPoissonDifference_integrable P hP g k μ hμ
  have hD2Int : Integrable
      (fun w : ℕ → S => (markovPoissonDifference P g k w)^2) ν := by
    have h := hDInt.mul_bdd hDInt.aestronglyMeasurable
      (ae_of_all _ (fun w =>
        markovPoissonDifference_norm_le P hP g k w))
    simpa only [pow_two] using h
  have hpoint (w : ℕ → S) :
      (markovPoissonDifference P g k w)^2 ≤ (markovPoissonBound g)^2 := by
    have hbound : |markovPoissonDifference P g k w| ≤ markovPoissonBound g := by
      simpa only [Real.norm_eq_abs] using
        markovPoissonDifference_norm_le P hP g k w
    have hnonneg := markovPoissonBound_nonneg g
    exact sq_le_sq.mpr (by rwa [abs_of_nonneg hnonneg])
  calc
    ∫ w, (markovPoissonDifference P g k w)^2 ∂ν ≤
        ∫ _ : (ℕ → S), (markovPoissonBound g)^2 ∂ν :=
      integral_mono_ae hD2Int (integrable_const _)
        (Filter.Eventually.of_forall hpoint)
    _ = (markovPoissonBound g)^2 := by simp

/-- The partial sums have a linear second-moment bound. The constant is
the square of the uniform increment bound from the preceding estimate. -/
theorem markovPoisson_second_moment
    (P : Matrix S S ℝ) (hP : P ∈ Matrix.rowStochastic ℝ S)
    (μ : S → ℝ) (hμ : μ ∈ Agafonov.MatrixNormality.ClassifierMachine.probabilitySimplex S)
    (g : S → ℝ) (n : ℕ) :
    ∫ w, (markovPoissonSum P g n w)^2
      ∂markovPathMeasure P hP μ hμ ≤
        (n : ℝ) * (markovPoissonBound g)^2 := by
  let : IsProbabilityMeasure (markovPathMeasure P hP μ hμ) :=
    markovPathMeasure_isProbabilityMeasure P hP μ hμ
  induction n with
  | zero =>
      simp [markovPoissonSum]
  | succ n ih =>
      have hsq (w : ℕ → S) :
          (markovPoissonSum P g (n + 1) w)^2 =
            (markovPoissonSum P g n w)^2 +
              (2 * (markovPoissonSum P g n w *
                markovPoissonDifference P g n w) +
                (markovPoissonDifference P g n w)^2) := by
        rw [markovPoissonSum_succ]
        ring
      have hMInt : Integrable
          (fun w : ℕ → S => markovPoissonSum P g n w)
          (markovPathMeasure P hP μ hμ) :=
        markovPoissonSum_integrable P hP μ hμ g n
      have hDInt : Integrable
          (fun w : ℕ → S => markovPoissonDifference P g n w)
          (markovPathMeasure P hP μ hμ) :=
        markovPoissonDifference_integrable P hP g n μ hμ
      have hM2Int : Integrable
          (fun w : ℕ → S => (markovPoissonSum P g n w)^2)
          (markovPathMeasure P hP μ hμ) := by
        have h := hMInt.mul_bdd hMInt.aestronglyMeasurable
          (ae_of_all _ (fun w =>
            markovPoissonSum_norm_le P hP g n w))
        simpa only [pow_two] using h
      have hProdInt : Integrable
          (fun w : ℕ → S => markovPoissonSum P g n w *
            markovPoissonDifference P g n w)
          (markovPathMeasure P hP μ hμ) :=
        hMInt.mul_bdd hDInt.aestronglyMeasurable
          (ae_of_all _ (fun w =>
            markovPoissonDifference_norm_le P hP g n w))
      have hD2Int : Integrable
          (fun w : ℕ → S => (markovPoissonDifference P g n w)^2)
          (markovPathMeasure P hP μ hμ) := by
        have h := hDInt.mul_bdd hDInt.aestronglyMeasurable
          (ae_of_all _ (fun w =>
            markovPoissonDifference_norm_le P hP g n w))
        simpa only [pow_two] using h
      have hScaleInt : Integrable
          (fun w : ℕ → S => 2 * (markovPoissonSum P g n w *
            markovPoissonDifference P g n w))
          (markovPathMeasure P hP μ hμ) :=
        hProdInt.const_mul 2
      have hrec :
          ∫ w, (markovPoissonSum P g (n + 1) w)^2
              ∂markovPathMeasure P hP μ hμ =
            (∫ w, (markovPoissonSum P g n w)^2
              ∂markovPathMeasure P hP μ hμ) +
              (2 * (∫ w, markovPoissonSum P g n w *
                markovPoissonDifference P g n w
                ∂markovPathMeasure P hP μ hμ) +
                ∫ w, (markovPoissonDifference P g n w)^2
                  ∂markovPathMeasure P hP μ hμ) := by
        calc
          _ = ∫ w, (markovPoissonSum P g n w)^2 +
              (2 * (markovPoissonSum P g n w *
                markovPoissonDifference P g n w) +
                (markovPoissonDifference P g n w)^2)
                ∂markovPathMeasure P hP μ hμ := by
                  apply integral_congr_ae
                  exact Filter.Eventually.of_forall hsq
          _ = (∫ w, (markovPoissonSum P g n w)^2
                ∂markovPathMeasure P hP μ hμ) +
              ∫ w, (2 * (markovPoissonSum P g n w *
                markovPoissonDifference P g n w) +
                (markovPoissonDifference P g n w)^2)
                ∂markovPathMeasure P hP μ hμ := by
                  exact integral_add
                    (μ := markovPathMeasure P hP μ hμ)
                    (f := fun w : ℕ → S =>
                      (markovPoissonSum P g n w)^2)
                    (g := fun w : ℕ → S =>
                      2 * (markovPoissonSum P g n w *
                        markovPoissonDifference P g n w) +
                        (markovPoissonDifference P g n w)^2)
                    hM2Int (hScaleInt.add hD2Int)
          _ = (∫ w, (markovPoissonSum P g n w)^2
                ∂markovPathMeasure P hP μ hμ) +
              ((∫ w, 2 * (markovPoissonSum P g n w *
                markovPoissonDifference P g n w)
                ∂markovPathMeasure P hP μ hμ) +
                ∫ w, (markovPoissonDifference P g n w)^2
                  ∂markovPathMeasure P hP μ hμ) := by
                  exact congrArg
                    (fun z : ℝ =>
                      (∫ w, (markovPoissonSum P g n w)^2
                        ∂markovPathMeasure P hP μ hμ) + z)
                    (integral_add
                      (μ := markovPathMeasure P hP μ hμ)
                      (f := fun w : ℕ → S =>
                        2 * (markovPoissonSum P g n w *
                          markovPoissonDifference P g n w))
                      (g := fun w : ℕ → S =>
                        (markovPoissonDifference P g n w)^2)
                      hScaleInt hD2Int)
          _ = (∫ w, (markovPoissonSum P g n w)^2
                ∂markovPathMeasure P hP μ hμ) +
              (2 * (∫ w, markovPoissonSum P g n w *
                markovPoissonDifference P g n w
                ∂markovPathMeasure P hP μ hμ) +
                ∫ w, (markovPoissonDifference P g n w)^2
                  ∂markovPathMeasure P hP μ hμ) := by
                  exact congrArg
                    (fun z : ℝ =>
                      (∫ w, (markovPoissonSum P g n w)^2
                        ∂markovPathMeasure P hP μ hμ) +
                      (z +
                        ∫ w, (markovPoissonDifference P g n w)^2
                          ∂markovPathMeasure P hP μ hμ))
                    (integral_const_mul
                      (μ := markovPathMeasure P hP μ hμ) 2
                      (fun w : ℕ → S =>
                        markovPoissonSum P g n w *
                          markovPoissonDifference P g n w))
      have hcross :
          ∫ w, markovPoissonSum P g n w *
            markovPoissonDifference P g n w
            ∂markovPathMeasure P hP μ hμ = 0 :=
        markovPoissonSum_cross_term P hP μ hμ g n
      have hrec' :
          ∫ w, (markovPoissonSum P g (n + 1) w)^2
            ∂markovPathMeasure P hP μ hμ =
          (∫ w, (markovPoissonSum P g n w)^2
            ∂markovPathMeasure P hP μ hμ) +
          ∫ w, (markovPoissonDifference P g n w)^2
            ∂markovPathMeasure P hP μ hμ := by
        calc
          _ = (∫ w, (markovPoissonSum P g n w)^2
                ∂markovPathMeasure P hP μ hμ) +
              (2 * (∫ w, markovPoissonSum P g n w *
                markovPoissonDifference P g n w
                ∂markovPathMeasure P hP μ hμ) +
                ∫ w, (markovPoissonDifference P g n w)^2
                  ∂markovPathMeasure P hP μ hμ) := hrec
          _ = (∫ w, (markovPoissonSum P g n w)^2
                ∂markovPathMeasure P hP μ hμ) +
              (2 * (0 : ℝ) +
                ∫ w, (markovPoissonDifference P g n w)^2
                  ∂markovPathMeasure P hP μ hμ) :=
            congrArg
              (fun z : ℝ =>
                (∫ w, (markovPoissonSum P g n w)^2
                  ∂markovPathMeasure P hP μ hμ) +
                (2 * z +
                  ∫ w, (markovPoissonDifference P g n w)^2
                    ∂markovPathMeasure P hP μ hμ))
              hcross
          _ = (∫ w, (markovPoissonSum P g n w)^2
                ∂markovPathMeasure P hP μ hμ) +
              ∫ w, (markovPoissonDifference P g n w)^2
                ∂markovPathMeasure P hP μ hμ := by
                  ring
      have hStep :
          ∫ w, (markovPoissonDifference P g n w)^2
            ∂markovPathMeasure P hP μ hμ ≤ (markovPoissonBound g)^2 :=
        markovPoisson_increment_square_integral_le P hP μ hμ g n
      calc
        ∫ w, (markovPoissonSum P g (n + 1) w)^2
            ∂markovPathMeasure P hP μ hμ =
          (∫ w, (markovPoissonSum P g n w)^2
            ∂markovPathMeasure P hP μ hμ) +
          ∫ w, (markovPoissonDifference P g n w)^2
            ∂markovPathMeasure P hP μ hμ := hrec'
        _ ≤ (n : ℝ) * (markovPoissonBound g)^2 +
            (markovPoissonBound g)^2 :=
          add_le_add ih hStep
        _ = ((n + 1 : ℕ) : ℝ) * (markovPoissonBound g)^2 := by
          push_cast
          ring

end Agafonov
