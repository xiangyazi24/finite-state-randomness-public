module
public import Agafonov.CountableMarkov.Ergodic
@[expose] public section

/-!
# The Cesàro form of the ergodic theorem

HLMS Theorem A.3, Norris, *Markov Chains*, §1.10: for an irreducible transition
matrix `P` and all states `i, j`,
`(1/n) ∑_{k<n} p^(k)_{ij} → 1 / m_j`.

The left side is the expectation of `V_j(n) / n` for the chain started at `i`; the ergodic
theorem gives the almost sure limit and dominated convergence (`V_j(n) / n ≤ 1`) the limit of
the expectations. Summing over finitely many states gives `∑_j 1 / m_j ≤ 1`.

Main results:
* `TransMatrix.tendsto_cesaro_step`: the Cesàro limit.
* `TransMatrix.sum_invMeanReturn_le_one`, `TransMatrix.summable_invMeanReturn`,
  `TransMatrix.tsum_invMeanReturn_le_one`: `∑_j 1 / m_j ≤ 1`.
-/

namespace Agafonov.Markov

open MeasureTheory Filter Topology Finset
open scoped ENNReal

variable {I : Type*} [MeasurableSpace I] [MeasurableSingletonClass I] [Countable I]
  {P : TransMatrix I}

omit [MeasurableSpace I] [MeasurableSingletonClass I] [Countable I] in
/-- `V_j(n)` as a sum of indicators. -/
theorem visits_cast_eq_sum {Ω : Type*} (X : ℕ → Ω → I) (j : I) (n : ℕ) (ω : Ω) :
    (visits X j n ω : ℝ) = ∑ k ∈ range n, {ω | X k ω = j}.indicator 1 ω := by
  rw [visits_eq_sum]
  push_cast
  refine sum_congr rfl fun k _ => ?_
  by_cases h : X k ω = j <;> simp [h]

namespace TransMatrix

/-- **Cesàro form of the ergodic theorem** (HLMS Theorem A.3): for irreducible
`P` and all `i, j`, `(1/n) ∑_{k<n} p^(k)_{ij} → 1 / m_j`. -/
theorem tendsto_cesaro_step (hP : P.Irreducible) (i j : I) :
    Tendsto (fun n : ℕ => (∑ k ∈ range n, (P.step k i j).toReal) / n) atTop
      (𝓝 (P.invMeanReturn j)) := by
  have hX := isMarkovChain_pathMeasure (PMF.pure i) P
  have hmeasS : ∀ k, MeasurableSet {ω : ℕ → I | ω k = j} := fun k =>
    measurableSet_X_eq (X := fun n (ω : ℕ → I) => ω n) (fun n => measurable_pi_apply n) k j
  have hmeasV : ∀ n, Measurable fun ω : ℕ → I => (visits (fun n ω => ω n) j n ω : ℝ) := by
    intro n
    simp_rw [visits_cast_eq_sum]
    exact Finset.measurable_sum _ fun k _ => measurable_const.indicator (hmeasS k)
  have hint : ∀ n : ℕ, ∫ ω, (visits (fun n ω => ω n) j n ω : ℝ) / n ∂pathMeasure (PMF.pure i) P =
      (∑ k ∈ range n, (P.step k i j).toReal) / n := by
    intro n
    rw [integral_div]
    congr 1
    simp_rw [visits_cast_eq_sum]
    rw [integral_finsetSum _ fun k _ => (integrable_const (1 : ℝ)).indicator (hmeasS k) (f := 1)]
    refine sum_congr rfl fun k _ => ?_
    rw [integral_indicator_one (hmeasS k), measureReal_def]
    congr 1
    have := hX.measure_X k j
    rwa [tsum_pure_mul i (fun i' => P.step k i' j)] at this
  have hlim := tendsto_integral_of_dominated_convergence (μ := pathMeasure (PMF.pure i) P)
    (F := fun n ω => (visits (fun n ω => ω n) j n ω : ℝ) / n)
    (f := fun _ => P.invMeanReturn j) (fun _ => 1)
    (fun n => ((hmeasV n).div_const _).aestronglyMeasurable) (integrable_const 1)
    (fun n => ae_of_all _ fun ω => by
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact div_le_one_of_le₀ (by exact_mod_cast visits_le n ω) (Nat.cast_nonneg n))
    (hX.ae_tendsto_visits_div hP j)
  have hc : ∫ _, P.invMeanReturn j ∂pathMeasure (PMF.pure i) P = P.invMeanReturn j := by
    simp
  rw [hc] at hlim
  exact hlim.congr hint

/-- For finitely many states, `∑_{j ∈ F} 1 / m_j ≤ 1`. -/
theorem sum_invMeanReturn_le_one (hP : P.Irreducible) (F : Finset I) :
    ∑ j ∈ F, P.invMeanReturn j ≤ 1 := by
  rcases F.eq_empty_or_nonempty with rfl | ⟨i, -⟩
  · simp
  have h := tendsto_finsetSum F fun j _ => tendsto_cesaro_step hP i j
  refine le_of_tendsto' h fun n => ?_
  rw [← sum_div, sum_comm]
  refine div_le_one_of_le₀ ?_ (Nat.cast_nonneg n)
  calc ∑ k ∈ range n, ∑ j ∈ F, (P.step k i j).toReal ≤ ∑ _k ∈ range n, (1 : ℝ) :=
        sum_le_sum fun k _ => ?_
    _ = n := by simp
  rw [← ENNReal.toReal_sum fun j _ => ne_top_of_le_ne_top ENNReal.one_ne_top
    (P.step_le_one k i j)]
  refine ENNReal.toReal_le_of_le_ofReal zero_le_one ?_
  rw [ENNReal.ofReal_one, ← P.tsum_step k i]
  exact sum_le_tsum F

/-- The reciprocal mean return times are summable. -/
theorem summable_invMeanReturn (hP : P.Irreducible) : Summable P.invMeanReturn :=
  summable_of_sum_le (fun j => P.invMeanReturn_nonneg j) (sum_invMeanReturn_le_one hP)

/-- `∑_j 1 / m_j ≤ 1`. -/
theorem tsum_invMeanReturn_le_one (hP : P.Irreducible) : ∑' j, P.invMeanReturn j ≤ 1 :=
  Real.tsum_le_of_sum_le (fun j => P.invMeanReturn_nonneg j) (sum_invMeanReturn_le_one hP)

end TransMatrix

end Agafonov.Markov
