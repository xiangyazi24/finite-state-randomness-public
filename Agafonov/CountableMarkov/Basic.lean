module
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.Probability.ProbabilityMassFunction.Monad
@[expose] public section

/-!
# Markov chains on a countable state space: definitions

This is the setting of HLMS Appendix A (Norris, *Markov Chains*, §1.1–1.10).

* `TransMatrix I`: a transition matrix, one probability mass function per row.
* `TransMatrix.step P n i j`: the `n`-step transition probability `p^(n)_{ij}`.
* `TransMatrix.Irreducible`: every state leads to every state.
* `TransMatrix.firstPassage P j n i`: `f^(n)_{ij} = P_i(T_j = n)`, where
  `T_j = inf {n ≥ 1 | X_n = j}`; it is defined from the matrix, by first-step analysis.
* `TransMatrix.returnProb`, `IsRecurrent`, `meanReturn` (`m_j = E_j T_j ∈ [1, ∞]`, with
  `T_j = ∞` when there is no return), `IsPositiveRecurrent`, and `invMeanReturn` (`1/m_j`, with
  `1/∞ = 0`).
* `IsMarkovChain μ X ν P`: the process `X` under `μ` is `Markov(ν, P)`, in the
  finite-dimensional form of Norris, Theorem 1.1.1.
* `visits X j n ω`: the number of visits `V_j(n)` to `j` before step `n`.

The return-time quantities are defined from the matrix, so they do not depend on a chain.
Later modules prove that they agree with the chain-level quantities of Appendix A.
-/

namespace Agafonov.Markov

open MeasureTheory
open scoped ENNReal

variable {I : Type*}

/-- A transition matrix on `I`: row `i` is the law of the next state from `i`. -/
abbrev TransMatrix (I : Type*) := I → PMF I

namespace TransMatrix

variable (P : TransMatrix I)

/-- Row `i` of `P^n`: the law of `X_n` for the chain started at `i`. -/
noncomputable def stepLaw : ℕ → I → PMF I
  | 0, i => PMF.pure i
  | n + 1, i => (stepLaw n i).bind P

/-- The `n`-step transition probability `p^(n)_{ij}`. -/
noncomputable def step (n : ℕ) (i j : I) : ℝ≥0∞ := P.stepLaw n i j

theorem step_zero (i j : I) [Decidable (j = i)] : P.step 0 i j = if j = i then 1 else 0 := by
  simp only [step, stepLaw, PMF.pure_apply]
  split_ifs <;> rfl

theorem step_succ (n : ℕ) (i j : I) : P.step (n + 1) i j = ∑' k, P.step n i k * P k j :=
  PMF.bind_apply _ _ _

theorem tsum_step (n : ℕ) (i : I) : ∑' j, P.step n i j = 1 := (P.stepLaw n i).tsum_coe

theorem step_le_one (n : ℕ) (i j : I) : P.step n i j ≤ 1 := (P.stepLaw n i).coe_le_one j

/-- Irreducibility: for all `i, j` some `p^(n)_{ij}` is positive. -/
def Irreducible : Prop := ∀ i j, ∃ n, P.step n i j ≠ 0

/-- `f^(n)_{ij} = P_i(T_j = n)` with `T_j = inf {n ≥ 1 | X_n = j}`: the first step goes to `j`
(`n = 1`), or to some `k ≠ j` from which `j` is first reached `n - 1` steps later. -/
noncomputable def firstPassage (j : I) : ℕ → I → ℝ≥0∞
  | 0, _ => 0
  | 1, i => P i j
  | n + 2, i => ∑' k : {k // k ≠ j}, P i k * firstPassage j (n + 1) k

/-- `P_j(T_j < ∞)`, the probability of returning to `j`. -/
noncomputable def returnProb (j : I) : ℝ≥0∞ := ∑' n, P.firstPassage j n j

/-- `j` is recurrent: the chain started at `j` returns to `j` with probability one. -/
def IsRecurrent (j : I) : Prop := P.returnProb j = 1

/-- `m_j = E_j T_j ∈ [1, ∞]`, the expected return time, with `T_j = ∞` on non-return. -/
noncomputable def meanReturn (j : I) : ℝ≥0∞ :=
  (∑' n : ℕ, (n : ℝ≥0∞) * P.firstPassage j n j) + ∞ * (1 - P.returnProb j)

/-- `j` is positive recurrent: recurrent with finite expected return time. -/
def IsPositiveRecurrent (j : I) : Prop := P.IsRecurrent j ∧ P.meanReturn j ≠ ∞

/-- `1 / m_j` as a real number, with `1 / ∞ = 0`. -/
noncomputable def invMeanReturn (j : I) : ℝ := (P.meanReturn j)⁻¹.toReal

end TransMatrix

/-- The process `X` under `μ` is `Markov(ν, P)`: every finite path has probability
`ν(x₀) p_{x₀x₁} ⋯ p_{x_{n-1}x_n}` (Norris, Theorem 1.1.1). -/
structure IsMarkovChain {Ω : Type*} [MeasurableSpace Ω] [MeasurableSpace I] (μ : Measure Ω)
    (X : ℕ → Ω → I) (ν : PMF I) (P : TransMatrix I) : Prop where
  measurable : ∀ n, Measurable (X n)
  cylinder : ∀ (n : ℕ) (x : Fin (n + 1) → I),
    μ {ω | ∀ k : Fin (n + 1), X k ω = x k} = ν (x 0) * ∏ k : Fin n, P (x k.castSucc) (x k.succ)

open Classical in
/-- `V_j(n)`, the number of visits to `j` at times `0, …, n - 1`. -/
noncomputable def visits {Ω : Type*} (X : ℕ → Ω → I) (j : I) (n : ℕ) (ω : Ω) : ℕ :=
  ((Finset.range n).filter (fun k => X k ω = j)).card

end Agafonov.Markov
