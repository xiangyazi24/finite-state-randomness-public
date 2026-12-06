module
public import Agafonov.WeightedStationary
@[expose] public section

/-! A genuinely period-two chain: Cesàro convergence must not imply power convergence. -/
namespace Agafonov.WeightedDTMCRegression
open scoped BigOperators Matrix
open Filter Topology

noncomputable def flipMatrix : Matrix Bool Bool ℝ :=
  fun q r => if !q = r then 1 else 0

theorem flip_stochastic : flipMatrix ∈ Matrix.rowStochastic ℝ Bool := by
  rw [Matrix.mem_rowStochastic_iff_sum]
  constructor
  · intro q r; unfold flipMatrix; positivity
  · intro q; cases q <;> simp [flipMatrix]

theorem flip_square : flipMatrix ^ 2 = 1 := by
  ext q r
  cases q <;> cases r <;> norm_num [pow_two, Matrix.mul_apply, flipMatrix, Fintype.sum_bool]

theorem flip_irreducible : flipMatrix.IsIrreducible := by
  apply (Matrix.isIrreducible_iff_exists_pow_pos
    (fun q r => Matrix.nonneg_of_mem_rowStochastic flip_stochastic (i := q) (j := r))).mpr
  intro q r
  cases q <;> cases r
  · exact ⟨2, by decide, by rw [flip_square]; norm_num⟩
  · exact ⟨1, by decide, by norm_num [flipMatrix]⟩
  · exact ⟨1, by decide, by norm_num [flipMatrix]⟩
  · exact ⟨2, by decide, by rw [flip_square]; norm_num⟩

theorem half_stationary : FiniteMarkov.IsStationary flipMatrix (fun _ => 1 / 2) := by
  constructor
  · constructor
    · intro q; norm_num
    · norm_num [Fintype.sum_bool]
  · ext q
    cases q <;> norm_num [Matrix.vecMul, dotProduct, flipMatrix, Fintype.sum_bool]

theorem flip_cesaro (q r : Bool) :
    Tendsto (fun n : ℕ => (∑ k ∈ Finset.range n, (flipMatrix ^ (k + 1)) q r) / n)
      atTop (𝓝 (1 / 2)) :=
  FiniteMarkov.cesaro_one_tendsto flip_stochastic flip_irreducible half_stationary q r

theorem flip_even (n : ℕ) : flipMatrix ^ (2 * n) = 1 := by
  rw [pow_mul, flip_square, one_pow]

theorem flip_odd (n : ℕ) : flipMatrix ^ (2 * n + 1) = flipMatrix := by
  rw [pow_add, flip_even, pow_one, one_mul]

/-- The powers themselves do not converge, despite irreducibility and a unique positive law. -/
theorem flip_powers_not_tendsto :
    ¬ ∃ l : ℝ, Tendsto (fun n : ℕ => (flipMatrix ^ n) false false) atTop (𝓝 l) := by
  rintro ⟨l, hl⟩
  have he : Tendsto (fun n : ℕ => 2 * n) atTop atTop :=
    (show StrictMono (fun n : ℕ => 2 * n) from
      fun _ _ h => Nat.mul_lt_mul_of_pos_left h (by decide)).tendsto_atTop
  have ho : Tendsto (fun n : ℕ => 2 * n + 1) atTop atTop :=
    (tendsto_add_atTop_nat 1).comp he
  have hlone : l = 1 := by
    have h := hl.comp he
    simp only [Function.comp_def, flip_even, Matrix.one_apply_eq] at h
    exact tendsto_nhds_unique h tendsto_const_nhds
  have hlzero : l = 0 := by
    have h := hl.comp ho
    simp [Function.comp_def, flip_odd, flipMatrix] at h
    exact h.symm
  linarith

/-- A zero-weight letter can destroy irreducibility even for a strongly connected graph. -/
def resetMachine : Selector (Fin 2) (Fin 2) where
  step _ a := a
  keep _ := true
  start := 0

noncomputable def pointMassZero : LetterDistribution 2 where
  prob a := if a = 0 then 1 else 0
  nonneg a := by positivity
  sum_eq_one := by norm_num [Fin.sum_univ_two]

theorem reset_stronglyConnected (q r : Fin 2) : resetMachine.Reaches q r :=
  ⟨[r], rfl⟩

theorem pointMassZero_not_fullSupport : ¬ pointMassZero.FullSupport := by
  intro h
  have := h 1
  norm_num [pointMassZero] at this

theorem reset_matrix (q r : Fin 2) :
    resetMachine.transitionMatrix pointMassZero q r = if r = 0 then 1 else 0 := by
  fin_cases q <;> fin_cases r <;>
    norm_num [Selector.transitionMatrix, resetMachine, pointMassZero, Fin.sum_univ_two]

theorem reset_not_irreducible :
    ¬ (resetMachine.transitionMatrix pointMassZero).IsIrreducible := by
  intro h
  let π : Fin 2 → ℝ := fun r => if r = 0 then 1 else 0
  have hπ : FiniteMarkov.IsStationary (resetMachine.transitionMatrix pointMassZero) π := by
    constructor
    · constructor
      · intro r; dsimp [π]; positivity
      · norm_num [π, Fin.sum_univ_two]
    · funext r
      simp [Matrix.vecMul, dotProduct, reset_matrix, π]
  have hp := hπ.pos h 1
  norm_num [π] at hp

end Agafonov.WeightedDTMCRegression
