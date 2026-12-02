import Agafonov.FiniteStationary
import Mathlib.Probability.Kernel.IonescuTulcea.Traj
import Mathlib.MeasureTheory.Measure.Dirac
import Mathlib.Data.ENNReal.BigOperators

/-!
# Finite-state Markov transition kernels and path measures

This module supplies the probability-space construction needed for
Lemma 21 of Bienvenu, Cifuentes, and Gimbert,
arXiv:2604.12457v1. A finite row-stochastic matrix defines a Markov
kernel on the discrete measurable state space. Composing this kernel
with evaluation at the last coordinate gives the history-dependent
kernels required by the Ionescu--Tulcea trajectory construction.
The resulting trajectory measure starts from an arbitrary probability
vector and is itself a probability measure.
-/

namespace Agafonov

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal ProbabilityTheory

variable {S : Type*} [Fintype S] [DecidableEq S]
  [MeasurableSpace S] [MeasurableSingletonClass S]

/-- The finite measure whose mass at each state is the prescribed
nonnegative weight. -/
noncomputable def finiteWeightedDiracMeasure (w : S → ℝ) : Measure S :=
  ∑ s : S, ENNReal.ofReal (w s) • Measure.dirac s

/-- A singleton has exactly its assigned mass in a finite weighted
sum of Dirac measures. -/
theorem finiteWeightedDiracMeasure_singleton (w : S → ℝ)
    (_hw : ∀ s, 0 ≤ w s) (t : S) :
    finiteWeightedDiracMeasure w {t} = ENNReal.ofReal (w t) := by
  classical
  simp only [finiteWeightedDiracMeasure, Measure.coe_finsetSum, Finset.sum_apply,
    Measure.smul_apply, smul_eq_mul,
    Measure.dirac_apply' _ (MeasurableSet.singleton t)]
  simp [Set.indicator_apply, eq_comm]

omit [DecidableEq S] [MeasurableSingletonClass S] in
/-- The total mass of a finite weighted sum of Dirac measures is the
sum of its weights. -/
theorem finiteWeightedDiracMeasure_univ (w : S → ℝ)
    (hw : ∀ s, 0 ≤ w s) :
    finiteWeightedDiracMeasure w Set.univ =
      ENNReal.ofReal (∑ s : S, w s) := by
  classical
  simp only [finiteWeightedDiracMeasure, Measure.coe_finsetSum, Finset.sum_apply,
    Measure.smul_apply, smul_eq_mul, measure_univ, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (s := Finset.univ) (f := w)
    (fun s _ => hw s)]

omit [DecidableEq S] [MeasurableSingletonClass S] in
/-- A nonnegative vector with total mass one induces a probability
measure by placing its weights on the singleton states. -/
theorem finiteWeightedDiracMeasure_isProbabilityMeasure (w : S → ℝ)
    (hw : ∀ s, 0 ≤ w s) (hsum : ∑ s : S, w s = 1) :
    IsProbabilityMeasure (finiteWeightedDiracMeasure w) := by
  refine ⟨?_⟩
  rw [finiteWeightedDiracMeasure_univ w hw, hsum]
  simp

/-- The initial distribution, viewed as a finite measure on the state
space. -/
noncomputable def markovInitialMeasure (μ : S → ℝ) : Measure S :=
  finiteWeightedDiracMeasure μ

omit [DecidableEq S] [MeasurableSingletonClass S] in
/-- A probability vector gives a probability initial measure. -/
theorem markovInitialMeasure_isProbabilityMeasure (μ : S → ℝ)
    (hμ : μ ∈ stdSimplex ℝ S) :
    IsProbabilityMeasure (markovInitialMeasure μ) :=
  finiteWeightedDiracMeasure_isProbabilityMeasure μ hμ.1 hμ.2

/-- The row of a stochastic matrix, viewed as a finite measure on the
state space. -/
noncomputable def markovRowMeasure (P : Matrix S S ℝ)
    (s : S) : Measure S :=
  finiteWeightedDiracMeasure (P s)

/-- The mass assigned by a stochastic row to a singleton. -/
theorem markovRowMeasure_singleton (P : Matrix S S ℝ)
    (hP : P ∈ Matrix.rowStochastic ℝ S) (s t : S) :
    markovRowMeasure P s {t} = ENNReal.ofReal (P s t) :=
  finiteWeightedDiracMeasure_singleton (P s)
    (fun _ => Matrix.nonneg_of_mem_rowStochastic hP) t

omit [MeasurableSingletonClass S] in
/-- The row measure of a row-stochastic matrix is a probability
measure. -/
theorem markovRowMeasure_isProbabilityMeasure (P : Matrix S S ℝ)
    (hP : P ∈ Matrix.rowStochastic ℝ S) (s : S) :
    IsProbabilityMeasure (markovRowMeasure P s) :=
  finiteWeightedDiracMeasure_isProbabilityMeasure (P s)
    (fun _ => Matrix.nonneg_of_mem_rowStochastic hP)
    (Matrix.sum_row_of_mem_rowStochastic hP s)

/-- The one-step Markov kernel associated with a finite row-stochastic
matrix. Its value at a state is the finite weighted sum of Dirac
measures given by the corresponding row. -/
noncomputable def markovStepKernel (P : Matrix S S ℝ)
    (_hP : P ∈ Matrix.rowStochastic ℝ S) : Kernel S S :=
  Kernel.ofFunOfCountable (markovRowMeasure P)

/-- The one-step kernel assigns mass P(s,t) to the singleton {t}. -/
theorem markovStepKernel_singleton (P : Matrix S S ℝ)
    (hP : P ∈ Matrix.rowStochastic ℝ S) (s t : S) :
    markovStepKernel P hP s {t} = ENNReal.ofReal (P s t) := by
  exact markovRowMeasure_singleton P hP s t

/-- The one-step kernel is a Markov kernel. -/
theorem markovStepKernel_isMarkovKernel (P : Matrix S S ℝ)
    (hP : P ∈ Matrix.rowStochastic ℝ S) :
    IsMarkovKernel (markovStepKernel P hP) := by
  exact ⟨fun s => markovRowMeasure_isProbabilityMeasure P hP s⟩

instance (P : Matrix S S ℝ)
    (hP : P ∈ Matrix.rowStochastic ℝ S) :
    IsMarkovKernel (markovStepKernel P hP) :=
  markovStepKernel_isMarkovKernel P hP

/-- Given the history through time n, evaluate its last state and use
the one-step transition kernel to choose the next state. The history
index is the finite initial interval used by the Ionescu--Tulcea API. -/
noncomputable def markovHistoryKernel (P : Matrix S S ℝ)
    (hP : P ∈ Matrix.rowStochastic ℝ S) (n : ℕ) :
    Kernel (Finset.Iic n → S) S := by
  exact markovStepKernel P hP ∘ₖ
    Kernel.deterministic
      (fun x : Finset.Iic n → S => x ⟨n, Finset.mem_Iic.mpr le_rfl⟩)
      (measurable_pi_apply _)

/-- Every history kernel is Markov: it is the composition of the
one-step Markov kernel with a deterministic history-evaluation kernel. -/
theorem markovHistoryKernel_isMarkovKernel (P : Matrix S S ℝ)
    (hP : P ∈ Matrix.rowStochastic ℝ S) (n : ℕ) :
    IsMarkovKernel (markovHistoryKernel P hP n) := by
  unfold markovHistoryKernel
  infer_instance

instance (P : Matrix S S ℝ)
    (hP : P ∈ Matrix.rowStochastic ℝ S) (n : ℕ) :
    IsMarkovKernel (markovHistoryKernel P hP n) :=
  markovHistoryKernel_isMarkovKernel P hP n

/-- The path measure on S^N obtained by starting from μ and iterating
the history kernels induced by P. The construction is exactly
Mathlib's Ionescu--Tulcea trajectory measure at time zero. -/
noncomputable def markovPathMeasure (P : Matrix S S ℝ)
    (hP : P ∈ Matrix.rowStochastic ℝ S)
    (μ : S → ℝ) (hμ : μ ∈ stdSimplex ℝ S) : Measure (ℕ → S) :=
  letI : IsProbabilityMeasure (markovInitialMeasure μ) :=
    markovInitialMeasure_isProbabilityMeasure μ hμ
  Kernel.trajMeasure (markovInitialMeasure μ)
    (fun n => markovHistoryKernel P hP n)

/-- The trajectory measure from an arbitrary initial probability
vector is a probability measure. -/
theorem markovPathMeasure_isProbabilityMeasure (P : Matrix S S ℝ)
    (hP : P ∈ Matrix.rowStochastic ℝ S)
    (μ : S → ℝ) (hμ : μ ∈ stdSimplex ℝ S) :
    IsProbabilityMeasure (markovPathMeasure P hP μ hμ) := by
  dsimp [markovPathMeasure]
  letI : IsProbabilityMeasure (markovInitialMeasure μ) :=
    markovInitialMeasure_isProbabilityMeasure μ hμ
  infer_instance

end Agafonov

#print axioms Agafonov.finiteWeightedDiracMeasure_singleton
#print axioms Agafonov.finiteWeightedDiracMeasure_univ
#print axioms Agafonov.finiteWeightedDiracMeasure_isProbabilityMeasure
#print axioms Agafonov.markovInitialMeasure_isProbabilityMeasure
#print axioms Agafonov.markovRowMeasure_singleton
#print axioms Agafonov.markovRowMeasure_isProbabilityMeasure
#print axioms Agafonov.markovStepKernel_singleton
#print axioms Agafonov.markovStepKernel_isMarkovKernel
#print axioms Agafonov.markovHistoryKernel_isMarkovKernel
#print axioms Agafonov.markovPathMeasure_isProbabilityMeasure
