module
public import Agafonov.CountableMarkov.Cesaro
@[expose] public section

/-!
# Positive recurrence and the reciprocal mean return times

Norris, *Markov Chains*, §1.7 and Theorem 1.10.2. For an irreducible transition matrix `P`, write
`π_j = 1 / m_j` (`TransMatrix.invMeanReturn`). We show:

* `π` is invariant: `∑ᵢ πᵢ p_{ij} = π_j` (`TransMatrix.tsum_invMeanReturn_mul`);
* positive recurrence is a class property (`TransMatrix.isPositiveRecurrent_of_irreducible`);
* `∑_j π_j = 1` if some state is positive recurrent (`TransMatrix.tsum_invMeanReturn_eq_one`),
  and `π = 0` otherwise (`TransMatrix.invMeanReturn_eq_zero_of_not_isPositiveRecurrent`); hence
  the dichotomy `TransMatrix.tsum_invMeanReturn_eq_one_iff`.

The route goes through the Cesàro limits `(1/n) ∑_{k<n} p^(k)_{ij} → π_j` instead of
renewal–reward along excursions:
1. Fatou over finite sets of states turns the Cesàro limit of
   `p^(k+1)_{ij} = ∑_l p^(k)_{il} p_{lj}` into subinvariance `∑ᵢ πᵢ p_{ij} ≤ π_j`.
2. Since `∑_j π_j ≤ 1 < ∞` and `P` is stochastic, subinvariance is invariance, so
   `π_j = ∑ᵢ πᵢ p^(n)_{ij}` for every `n`.
3. Averaging over `n` and dominated convergence (dominated by `π`) give
   `π_j = (∑ᵢ πᵢ) π_j`, so `∑ᵢ πᵢ = 1` as soon as one `π_j` is positive.
4. Invariance and irreducibility make `π_j > 0` for all `j` as soon as one `π_k > 0`; and
   `π_j > 0` iff `j` is positive recurrent.
-/

namespace Agafonov.Markov

open MeasureTheory Filter Topology Finset
open scoped ENNReal

variable {I : Type*} [MeasurableSpace I] [MeasurableSingletonClass I] [Countable I]
  {P : TransMatrix I}

namespace TransMatrix

/-! ### `1 / m_j` and positive recurrence -/

theorem meanReturn_ne_zero (j : I) : P.meanReturn j ≠ 0 :=
  (zero_lt_one.trans_le (P.one_le_meanReturn j)).ne'

theorem inv_meanReturn_ne_top (j : I) : (P.meanReturn j)⁻¹ ≠ ∞ :=
  ENNReal.inv_ne_top.2 (P.meanReturn_ne_zero j)

/-- `1 / m_j` in `ℝ≥0∞` is `ofReal π_j`. -/
theorem ofReal_invMeanReturn (j : I) :
    ENNReal.ofReal (P.invMeanReturn j) = (P.meanReturn j)⁻¹ :=
  ENNReal.ofReal_toReal (P.inv_meanReturn_ne_top j)

theorem isPositiveRecurrent_iff_inv_ne_zero (j : I) :
    P.IsPositiveRecurrent j ↔ (P.meanReturn j)⁻¹ ≠ 0 := by
  rw [ENNReal.inv_ne_zero]
  refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
  by_contra hj
  exact h (meanReturn_eq_top_of_not_recurrent hj)

/-- `π_j ≠ 0` iff `j` is positive recurrent. -/
theorem invMeanReturn_ne_zero_iff (j : I) :
    P.invMeanReturn j ≠ 0 ↔ P.IsPositiveRecurrent j := by
  rw [isPositiveRecurrent_iff_inv_ne_zero, invMeanReturn, Ne, ENNReal.toReal_eq_zero_iff,
    not_or]
  exact ⟨fun h => h.1, fun h => ⟨h, P.inv_meanReturn_ne_top j⟩⟩

/-- `π_j > 0` iff `j` is positive recurrent. -/
theorem invMeanReturn_pos_iff (j : I) :
    0 < P.invMeanReturn j ↔ P.IsPositiveRecurrent j :=
  (P.invMeanReturn_nonneg j).lt_iff_ne'.trans (P.invMeanReturn_ne_zero_iff j)

/-! ### Subinvariance and invariance -/

omit [MeasurableSpace I] [MeasurableSingletonClass I] [Countable I] in
theorem step_ne_top (n : ℕ) (i j : I) : P.step n i j ≠ ∞ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top (P.step_le_one n i j)

/-- The shifted Cesàro averages `(1/n) ∑_{k<n} p^(k+1)_{ij}` have the same limit. -/
theorem tendsto_cesaro_step_succ (hP : P.Irreducible) (i j : I) :
    Tendsto (fun n : ℕ => (∑ k ∈ range n, (P.step (k + 1) i j).toReal) / n) atTop
      (𝓝 (P.invMeanReturn j)) := by
  set s : ℕ → ℝ := fun k => (P.step k i j).toReal with hsdef
  have hs : ∀ k, 0 ≤ s k ∧ s k ≤ 1 := fun k =>
    ⟨ENNReal.toReal_nonneg, ENNReal.toReal_le_of_le_ofReal zero_le_one
      (by rw [ENNReal.ofReal_one]; exact P.step_le_one k i j)⟩
  have h2 : Tendsto (fun n : ℕ => (s n - s 0) / n) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le
      (tendsto_const_div_atTop_nhds_zero_nat (-1 : ℝ)) (tendsto_const_div_atTop_nhds_zero_nat 1)
      (fun n => ?_) (fun n => ?_)
    · exact div_le_div_of_nonneg_right (by linarith [hs n, hs 0]) (Nat.cast_nonneg n)
    · exact div_le_div_of_nonneg_right (by linarith [hs n, hs 0]) (Nat.cast_nonneg n)
  have h := (tendsto_cesaro_step hP i j).add h2
  rw [add_zero] at h
  refine h.congr fun n => ?_
  rw [← add_div]
  congr 1
  have := Finset.sum_range_sub s n
  rw [sum_sub_distrib] at this
  simp only [hsdef] at this ⊢
  linarith

/-- Subinvariance over a finite set of states: `∑_{i ∈ F} πᵢ p_{ij} ≤ π_j`. -/
theorem sum_invMeanReturn_mul_le (hP : P.Irreducible) (j : I) (F : Finset I) :
    ∑ i ∈ F, P.invMeanReturn i * (P i j).toReal ≤ P.invMeanReturn j := by
  have hlim : Tendsto (fun n : ℕ => ∑ i ∈ F,
      (∑ k ∈ range n, (P.step k j i).toReal) / n * (P i j).toReal) atTop
      (𝓝 (∑ i ∈ F, P.invMeanReturn i * (P i j).toReal)) :=
    tendsto_finsetSum F fun i _ => (tendsto_cesaro_step hP j i).mul_const _
  refine le_of_tendsto_of_tendsto' hlim (tendsto_cesaro_step_succ hP j j) fun n => ?_
  simp_rw [div_mul_eq_mul_div, sum_mul]
  rw [← sum_div, sum_comm]
  refine div_le_div_of_nonneg_right (sum_le_sum fun k _ => ?_) (Nat.cast_nonneg n)
  simp_rw [← ENNReal.toReal_mul]
  rw [← ENNReal.toReal_sum fun i _ => ENNReal.mul_ne_top (P.step_ne_top k j i)
    (PMF.apply_ne_top _ _)]
  refine ENNReal.toReal_mono (P.step_ne_top (k + 1) j j) ?_
  rw [step_succ]
  exact sum_le_tsum F

/-- Subinvariance: `∑ᵢ m_i⁻¹ p_{ij} ≤ m_j⁻¹`. -/
theorem tsum_inv_meanReturn_mul_le (hP : P.Irreducible) (j : I) :
    ∑' i, (P.meanReturn i)⁻¹ * P i j ≤ (P.meanReturn j)⁻¹ := by
  rw [tsum_eq_iSup_sum]
  refine iSup_le fun F => ?_
  calc ∑ i ∈ F, (P.meanReturn i)⁻¹ * P i j
      = ENNReal.ofReal (∑ i ∈ F, P.invMeanReturn i * (P i j).toReal) := by
        rw [ENNReal.ofReal_sum_of_nonneg fun i _ =>
          mul_nonneg (P.invMeanReturn_nonneg i) ENNReal.toReal_nonneg]
        refine sum_congr rfl fun i _ => ?_
        rw [ENNReal.ofReal_mul (P.invMeanReturn_nonneg i), ofReal_invMeanReturn,
          ENNReal.ofReal_toReal (PMF.apply_ne_top _ _)]
    _ ≤ ENNReal.ofReal (P.invMeanReturn j) :=
        ENNReal.ofReal_le_ofReal (sum_invMeanReturn_mul_le hP j F)
    _ = (P.meanReturn j)⁻¹ := ofReal_invMeanReturn j

/-- `∑_j m_j⁻¹ = ofReal (∑_j π_j) ≤ 1`. -/
theorem tsum_inv_meanReturn_eq (hP : P.Irreducible) :
    ∑' j, (P.meanReturn j)⁻¹ = ENNReal.ofReal (∑' j, P.invMeanReturn j) := by
  rw [ENNReal.ofReal_tsum_of_nonneg (fun j => P.invMeanReturn_nonneg j)
    (summable_invMeanReturn hP)]
  exact tsum_congr fun j => (ofReal_invMeanReturn j).symm

theorem tsum_inv_meanReturn_ne_top (hP : P.Irreducible) : ∑' j, (P.meanReturn j)⁻¹ ≠ ∞ := by
  rw [tsum_inv_meanReturn_eq hP]
  exact ENNReal.ofReal_ne_top

/-- **Invariance**: `∑ᵢ m_i⁻¹ p_{ij} = m_j⁻¹`. -/
theorem tsum_inv_meanReturn_mul (hP : P.Irreducible) (j : I) :
    ∑' i, (P.meanReturn i)⁻¹ * P i j = (P.meanReturn j)⁻¹ := by
  have hle := tsum_inv_meanReturn_mul_le hP
  have hq : ∑' j, ∑' i, (P.meanReturn i)⁻¹ * P i j = ∑' j, (P.meanReturn j)⁻¹ := by
    rw [tsum_comm]
    simp_rw [ENNReal.tsum_mul_left, PMF.tsum_coe, mul_one]
  have hfin := tsum_inv_meanReturn_ne_top hP
  have hsum : ∑' j, ((P.meanReturn j)⁻¹ - ∑' i, (P.meanReturn i)⁻¹ * P i j) = 0 := by
    have h : ∑' j, ((P.meanReturn j)⁻¹ - ∑' i, (P.meanReturn i)⁻¹ * P i j) +
        ∑' j, ∑' i, (P.meanReturn i)⁻¹ * P i j = 0 + ∑' j, ∑' i, (P.meanReturn i)⁻¹ * P i j := by
      rw [← tsum_add, zero_add, hq]
      exact tsum_congr fun j => tsub_add_cancel_of_le (hle j)
    exact (ENNReal.add_left_inj (hq ▸ hfin)).1 h
  exact le_antisymm (hle j) (tsub_eq_zero_iff_le.1 (tsum_eq_zero_iff.1 hsum j))

/-- Invariance under `P^n`: `∑ᵢ m_i⁻¹ p^(n)_{ij} = m_j⁻¹`. -/
theorem tsum_inv_meanReturn_mul_step (hP : P.Irreducible) (n : ℕ) (j : I) :
    ∑' i, (P.meanReturn i)⁻¹ * P.step n i j = (P.meanReturn j)⁻¹ := by
  induction n generalizing j with
  | zero =>
    classical
    rw [tsum_eq_single j]
    · rw [step_zero, ite_eq_left rfl, mul_one]
    · intro i hi
      rw [step_zero, ite_eq_right (Ne.symm hi), mul_zero]
  | succ n ih =>
    simp_rw [step_succ, ← ENNReal.tsum_mul_left]
    rw [tsum_comm]
    simp_rw [← mul_assoc, ENNReal.tsum_mul_right, ih]
    exact tsum_inv_meanReturn_mul hP j

/-- **Invariance**, real form: `∑ᵢ πᵢ p_{ij} = π_j` for `π_j = 1 / m_j`. -/
theorem tsum_invMeanReturn_mul (hP : P.Irreducible) (j : I) :
    ∑' i, P.invMeanReturn i * (P i j).toReal = P.invMeanReturn j := by
  have h := congrArg ENNReal.toReal (tsum_inv_meanReturn_mul hP j)
  rw [ENNReal.tsum_toReal_eq fun i => ENNReal.mul_ne_top (P.inv_meanReturn_ne_top i)
    (PMF.apply_ne_top _ _)] at h
  simpa only [ENNReal.toReal_mul, invMeanReturn] using h

/-! ### The total mass -/

omit [MeasurableSpace I] [MeasurableSingletonClass I] [Countable I] in
/-- `ofReal` of a Cesàro average. -/
theorem ofReal_cesaro {n : ℕ} (hn : 1 ≤ n) (i j : I) :
    ENNReal.ofReal ((∑ k ∈ range n, (P.step k i j).toReal) / n) =
      (∑ k ∈ range n, P.step k i j) * (n : ℝ≥0∞)⁻¹ := by
  rw [ENNReal.ofReal_div_of_pos (by exact_mod_cast hn), ENNReal.ofReal_natCast,
    ENNReal.ofReal_sum_of_nonneg fun k _ => ENNReal.toReal_nonneg, div_eq_mul_inv]
  congr 1
  exact sum_congr rfl fun k _ => ENNReal.ofReal_toReal (P.step_ne_top k i j)

/-- `(∑ᵢ m_i⁻¹) m_j⁻¹ = m_j⁻¹`, by dominated convergence in the averaged invariance equation. -/
theorem tsum_inv_meanReturn_mul_self (hP : P.Irreducible) (j : I) :
    (∑' i, (P.meanReturn i)⁻¹) * (P.meanReturn j)⁻¹ = (P.meanReturn j)⁻¹ := by
  set C : ℕ → I → ℝ := fun n i => (∑ k ∈ range n, (P.step k i j).toReal) / n with hC
  have hC1 : ∀ n i, C n i ≤ 1 := by
    intro n i
    refine div_le_one_of_le₀ ?_ (Nat.cast_nonneg n)
    calc ∑ k ∈ range n, (P.step k i j).toReal ≤ ∑ _k ∈ range n, (1 : ℝ) :=
          sum_le_sum fun k _ => ENNReal.toReal_le_of_le_ofReal zero_le_one
            (by rw [ENNReal.ofReal_one]; exact P.step_le_one k i j)
      _ = n := by simp
  have hG : ∀ n, 1 ≤ n →
      ∑' i, ENNReal.ofReal (P.invMeanReturn i * C n i) = (P.meanReturn j)⁻¹ := by
    intro n hn
    have hn0 : (n : ℝ≥0∞) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    simp_rw [hC, ENNReal.ofReal_mul (P.invMeanReturn_nonneg _), ofReal_invMeanReturn,
      ofReal_cesaro hn, ← mul_assoc, ENNReal.tsum_mul_right, mul_sum]
    rw [Summable.tsum_finsetSum fun k _ => CompleteLattice.summable]
    simp_rw [tsum_inv_meanReturn_mul_step hP]
    rw [sum_const, card_range, nsmul_eq_mul, ← div_eq_mul_inv]
    exact ((ENNReal.eq_div_iff hn0 (ENNReal.natCast_ne_top n)).2 rfl).symm
  have hlim := tendsto_lintegral_of_dominated_convergence (μ := Measure.count)
    (F := fun n i => ENNReal.ofReal (P.invMeanReturn i * C n i))
    (f := fun i => ENNReal.ofReal (P.invMeanReturn i * P.invMeanReturn j))
    (fun i => ENNReal.ofReal (P.invMeanReturn i)) (fun n => measurable_of_countable _)
    (fun n => ae_of_all _ fun i => ENNReal.ofReal_le_ofReal
      (mul_le_of_le_one_right (P.invMeanReturn_nonneg i) (hC1 n i)))
    (by
      rw [lintegral_count]
      simp_rw [ofReal_invMeanReturn]
      exact tsum_inv_meanReturn_ne_top hP)
    (ae_of_all _ fun i => ENNReal.tendsto_ofReal
      (tendsto_const_nhds.mul (tendsto_cesaro_step hP i j)))
  simp only [lintegral_count] at hlim
  have h1 : Tendsto (fun n : ℕ => ∑' i, ENNReal.ofReal (P.invMeanReturn i * C n i)) atTop
      (𝓝 (P.meanReturn j)⁻¹) :=
    tendsto_const_nhds.congr' (eventually_atTop.2 ⟨1, fun n hn => (hG n hn).symm⟩)
  have e := tendsto_nhds_unique hlim h1
  simp_rw [ENNReal.ofReal_mul (P.invMeanReturn_nonneg _), ENNReal.tsum_mul_right,
    ofReal_invMeanReturn] at e
  exact e

/-! ### The dichotomy -/

/-- **Positive recurrence is a class property**: in an irreducible chain, if one state is
positive recurrent then every state is. -/
theorem isPositiveRecurrent_of_irreducible (hP : P.Irreducible) {k : I}
    (hk : P.IsPositiveRecurrent k) (j : I) : P.IsPositiveRecurrent j := by
  rw [isPositiveRecurrent_iff_inv_ne_zero] at hk ⊢
  obtain ⟨n, hn⟩ := hP k j
  rw [← tsum_inv_meanReturn_mul_step hP n j]
  exact (pos_iff_ne_zero.2 (mul_ne_zero hk hn)).trans_le
    (le_tsum (fun i => (P.meanReturn i)⁻¹ * P.step n i j) k) |>.ne'

/-- **Positive recurrent case**: if some state is positive recurrent, `∑_j 1 / m_j = 1`, so
`π_j = 1 / m_j` is an invariant distribution. -/
theorem tsum_invMeanReturn_eq_one (hP : P.Irreducible) {k : I} (hk : P.IsPositiveRecurrent k) :
    ∑' j, P.invMeanReturn j = 1 := by
  have h := tsum_inv_meanReturn_mul_self hP k
  have h0 := (isPositiveRecurrent_iff_inv_ne_zero k).1 hk
  have hs : ∑' i, (P.meanReturn i)⁻¹ = 1 := by
    rw [← ENNReal.mul_left_inj h0 (P.inv_meanReturn_ne_top k), one_mul]
    exact h
  rw [tsum_inv_meanReturn_eq hP, ENNReal.ofReal_eq_one] at hs
  exact hs

/-- **Null recurrent or transient case**: if some state is not positive recurrent, then
`1 / m_j = 0` for every state `j`. -/
theorem invMeanReturn_eq_zero_of_not_isPositiveRecurrent (hP : P.Irreducible) {k : I}
    (hk : ¬ P.IsPositiveRecurrent k) (j : I) : P.invMeanReturn j = 0 := by
  by_contra h
  exact hk (isPositiveRecurrent_of_irreducible hP ((P.invMeanReturn_ne_zero_iff j).1 h) k)

/-- If no state is positive recurrent, `∑_j 1 / m_j = 0`. -/
theorem tsum_invMeanReturn_eq_zero (hP : P.Irreducible) (h : ¬ ∃ j, P.IsPositiveRecurrent j) :
    ∑' j, P.invMeanReturn j = 0 := by
  by_cases hI : Nonempty I
  · obtain ⟨k⟩ := hI
    have hk : ¬ P.IsPositiveRecurrent k := fun hk => h ⟨k, hk⟩
    simp [invMeanReturn_eq_zero_of_not_isPositiveRecurrent hP hk]
  · rw [not_nonempty_iff] at hI
    exact tsum_empty

/-- **The dichotomy**: for irreducible `P`, `∑_j 1 / m_j = 1` iff some (equivalently, every)
state is positive recurrent; otherwise the sum is `0`. -/
theorem tsum_invMeanReturn_eq_one_iff (hP : P.Irreducible) :
    ∑' j, P.invMeanReturn j = 1 ↔ ∃ j, P.IsPositiveRecurrent j := by
  refine ⟨fun h => ?_, fun ⟨k, hk⟩ => tsum_invMeanReturn_eq_one hP hk⟩
  by_contra hne
  rw [tsum_invMeanReturn_eq_zero hP hne] at h
  exact zero_ne_one h

end TransMatrix

end Agafonov.Markov
