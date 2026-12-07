module
public import Agafonov.CountableMarkov.RandomWalk
public import Agafonov.CountableMarkov.Stationary
@[expose] public section

/-!
# The simple random walk: recurrent but null recurrent

HLMS Example 3 (and Remark 1). For an irreducible chain with a recurrent state, the Cesàro
limits `π_j = lim (1/n) ∑_{k<n} p^(k)_{ij}` need not form a probability vector. The simple
random walk on `ℤ` is irreducible and recurrent, but every `π_j` is `0`. Positive recurrence is
needed in HLMS Theorem A.3.
-/

namespace Agafonov.Markov

open Filter Topology Finset

/-- The simple random walk on `ℤ` is recurrent at every state. -/
theorem srw_isRecurrent (j : ℤ) : srw.IsRecurrent j :=
  srw.isRecurrent_of_irreducible srw_irreducible
    ((srw.isRecurrent_iff_tsum_step 0).2 srw_tsum_step_eq_top) j

/-- Every `1 / m_j` of the simple random walk is `0`: the expected return times are all equal,
and their reciprocals are summable over the infinite set `ℤ`. -/
theorem srw_invMeanReturn_eq_zero (j : ℤ) : srw.invMeanReturn j = 0 := by
  have hconst : srw.invMeanReturn = fun _ => srw.invMeanReturn 0 := by
    funext i
    simp only [TransMatrix.invMeanReturn, srw_meanReturn_eq i]
  have hs := TransMatrix.summable_invMeanReturn srw_irreducible
  rw [hconst, summable_const_iff] at hs
  rw [hconst, hs]

/-- No state of the simple random walk is positive recurrent. -/
theorem srw_not_isPositiveRecurrent (j : ℤ) : ¬ srw.IsPositiveRecurrent j := fun h =>
  absurd (TransMatrix.tsum_invMeanReturn_eq_one srw_irreducible h)
    (by simp [srw_invMeanReturn_eq_zero])

/-- The Cesàro limits of the simple random walk are all `0`. -/
theorem srw_tendsto_cesaro_step (i j : ℤ) :
    Tendsto (fun n : ℕ => (∑ k ∈ range n, (srw.step k i j).toReal) / n) atTop (𝓝 0) := by
  simpa [srw_invMeanReturn_eq_zero] using TransMatrix.tendsto_cesaro_step srw_irreducible i j

/-- Recurrence does not suffice in HLMS Theorem A.3: the simple random walk is irreducible with
a recurrent state, yet its Cesàro limits `π_j` do not sum to `1`. -/
theorem srw_recurrent_cesaro_eq_zero :
    srw.Irreducible ∧ srw.IsRecurrent 0 ∧ ∑' j, srw.invMeanReturn j = 0 ∧
      ∀ i j, Tendsto (fun n : ℕ => (∑ k ∈ range n, (srw.step k i j).toReal) / n) atTop
        (𝓝 (srw.invMeanReturn j)) :=
  ⟨srw_irreducible, srw_isRecurrent 0, by simp [srw_invMeanReturn_eq_zero],
    TransMatrix.tendsto_cesaro_step srw_irreducible⟩

end Agafonov.Markov
