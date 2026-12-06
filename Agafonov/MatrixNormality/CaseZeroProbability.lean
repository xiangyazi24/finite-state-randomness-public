module
public import Agafonov.MatrixNormality.SupportAutomaton
public import Agafonov.MatrixNormality.CaseTwoConclusion
public import Agafonov.MatrixNormality.WordProbBasics
public import Agafonov.WeightedNormalAlmostSure
public import Agafonov.WeightedNormality
public import Mathlib.MeasureTheory.MeasurableSpace.Constructions
public import Mathlib.MeasureTheory.Measure.Basic
public import Mathlib.MeasureTheory.Measure.CompleteLattice
public import Mathlib.MeasureTheory.Measure.Continuity
public import Mathlib.MeasureTheory.Measure.Filter
public import Mathlib.MeasureTheory.Measure.Interval
public import Mathlib.MeasureTheory.Measure.Module
public import Mathlib.MeasureTheory.Measure.OuterMeasure
public import Mathlib.MeasureTheory.Measure.Sum
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Tactic.NormNum
@[expose] public section

open Filter Topology MeasureTheory

/-!
# Case 0 in probability form

Bienvenu–Cifuentes–Gimbert, Proposition 28 (Case 0), in the form used by
Proposition 33. If every closed support state reachable from a singleton is
empty, a uniform word of length `N` has zero matrix product with probability
tending to one (`caseZero_probability`): almost every input is normal, and a
normal input contains the killing word. The conclusion is stated in the same
shape as the Case 2 conclusion (`caseZero_conclusion`). Two general tools are
exported: measurability of prefix events (`prefixEvent_measurableSet`) and
the passage from an almost-surely eventual prefix property to uniform word
probabilities (`wordProb_eventually_of_ae`).
-/

namespace Agafonov

/-- The event determined by a predicate on a finite prefix is measurable.
This is the cylinder-event interface used in the probability arguments
of Bienvenu–Cifuentes–Gimbert (2026), Propositions 28 and 33. -/
theorem prefixEvent_measurableSet {q N : ℕ}
    (P : (Fin N → Fin q) → Prop) :
    MeasurableSet
      {x : ℕ → Fin q | P (fun k : Fin N => x k)} := by
  have hprefix :
      Measurable
        (fun x : ℕ → Fin q => fun k : Fin N => x k) :=
    Measurable.of_eval (fun k => measurable_pi_apply (k : ℕ))
  have hP : MeasurableSet {z : Fin N → Fin q | P z} :=
    (Set.toFinite _).measurableSet
  exact hprefix hP

private theorem prefixEvent_wordProb_nonneg {q N : ℕ}
    (P : (Fin N → Fin q) → Prop) :
    0 ≤ wordProb N P := by
  classical
  unfold wordProb
  exact div_nonneg (Nat.cast_nonneg _)
    (pow_nonneg (Nat.cast_nonneg q) N)

/-- An almost-surely eventual property of uniformly sampled finite
prefixes has uniform word probability at least one minus any given
positive error at all sufficiently large lengths.
Bienvenu–Cifuentes–Gimbert (2026), Propositions 28 and 33. -/
theorem wordProb_eventually_of_ae {q : ℕ} (hq : 0 < q)
    (P : (N : ℕ) → (Fin N → Fin q) → Prop)
    (hAE :
      ∀ᵐ x ∂(LetterDistribution.uniform q hq).bernoulli,
        ∀ᶠ N : ℕ in atTop,
          P N (fun k : Fin N => x k)) :
    ∀ η : ℝ, 0 < η →
      ∀ᶠ N : ℕ in atTop, 1 - η ≤ wordProb N (P N) := by
  intro η hη
  let s : ℕ → Set (ℕ → Fin q) :=
    fun N => {x | P N (fun k : Fin N => x k)}
  have hs (N : ℕ) : MeasurableSet (s N) := by
    change MeasurableSet
      {x : ℕ → Fin q | P N (fun k : Fin N => x k)}
    exact prefixEvent_measurableSet (P N)
  have hAE' :
      ∀ᵐ x ∂(LetterDistribution.uniform q hq).bernoulli,
        ∀ᶠ N : ℕ in atTop, x ∈ s N := hAE
  obtain ⟨N₀, hN₀⟩ :=
    caseTwo_aeEventually_highProbability
      (LetterDistribution.uniform q hq).bernoulli
      s hs hAE' η hη
  refine Filter.eventually_atTop.mpr ⟨N₀, ?_⟩
  intro N hN
  have hprefix :
      (LetterDistribution.uniform q hq).bernoulli (s N) =
        ENNReal.ofReal (wordProb N (P N)) := by
    change (LetterDistribution.uniform q hq).bernoulli
      {x : ℕ → Fin q | P N (fun k : Fin N => x k)} =
        ENNReal.ofReal (wordProb N (P N))
    exact caseTwo_uniformPrefix_measure hq N (P N)
  calc
    1 - η ≤
        ((LetterDistribution.uniform q hq).bernoulli (s N)).toReal :=
      hN₀ N hN
    _ = (ENNReal.ofReal (wordProb N (P N))).toReal := by
      rw [hprefix]
    _ = wordProb N (P N) :=
      ENNReal.toReal_ofReal (prefixEvent_wordProb_nonneg (P N))

private theorem caseZero_matrix_eventually_ae {q m : ℕ}
    (hq : 0 < q)
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (hM : ∀ a i j, 0 ≤ M a i j)
    (hnull : ∀ (i : Fin m) (E : Finset (Fin m)),
      (supportSelector M).Reaches {i} E →
      (supportSelector M).ClosedState E → E = ∅) :
    ∀ᵐ x ∂(LetterDistribution.uniform q hq).bernoulli,
      ∀ᶠ N : ℕ in atTop,
        wordMatrix M (fun k : Fin N => x k) = 0 := by
  have hnormal :
      ∀ᵐ x ∂(LetterDistribution.uniform q hq).bernoulli,
        IsNormal x := by
    filter_upwards
      [(LetterDistribution.uniform q hq).ae_isWeightedNormal]
      with x hx
    exact (isWeightedNormal_uniform_iff hq x).mp hx
  filter_upwards [hnormal] with x hx
  have hBasis (i : Fin m) :
      ∀ᶠ N : ℕ in atTop,
        windowContractionRow M x
          (fun j => if j = i then (1 : ℝ) else 0) N = 0 := by
    obtain ⟨N₀, hN₀⟩ :=
      caseZero_eventually_zero M hM hnull x hx
        (fun j => if j = i then (1 : ℝ) else 0)
    refine Filter.eventually_atTop.mpr ⟨N₀, ?_⟩
    intro N hN
    exact hN₀ N hN
  have hAll :
      ∀ᶠ N : ℕ in atTop,
        ∀ i : Fin m,
          windowContractionRow M x
            (fun j => if j = i then (1 : ℝ) else 0) N = 0 :=
    (Filter.eventually_all).mpr hBasis
  filter_upwards [hAll] with N hN
  apply Matrix.ext
  intro i j
  have hRow :
      (wordMatrix M (fun k : Fin N => x k)) i =
        (0 : Fin m → ℝ) := by
    calc
      (wordMatrix M (fun k : Fin N => x k)) i =
          windowContractionRow M x
            (fun t => if t = i then (1 : ℝ) else 0) N :=
        (caseTwo_windowBasisRow_eq_wordMatrix M x i N).symm
      _ = 0 := hN i
  have hEntry := congrArg (fun u : Fin m → ℝ => u j) hRow
  simpa using hEntry

/-- In Case 0 the probability that a uniformly sampled word has
zero matrix product tends to one; no superfairness hypothesis is
needed. Bienvenu–Cifuentes–Gimbert (2026), Proposition 28. -/
theorem caseZero_probability {q m : ℕ}
    (hq : 0 < q)
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (hM : ∀ a i j, 0 ≤ M a i j)
    (hnull : ∀ (i : Fin m) (E : Finset (Fin m)),
      (supportSelector M).Reaches {i} E →
      (supportSelector M).ClosedState E → E = ∅) :
    ∀ η : ℝ, 0 < η →
      ∀ᶠ N : ℕ in atTop,
        1 - η ≤ wordProb N
          (fun z : Fin N → Fin q => wordMatrix M z = 0) := by
  exact wordProb_eventually_of_ae hq
    (fun N (z : Fin N → Fin q) => wordMatrix M z = 0)
    (caseZero_matrix_eventually_ae hq M hM hnull)

/-- Case 0 has the same high-probability exponential Live-to-Live
contraction as the Case 2 conclusion, with the fixed rate beta = 1.
On the zero-matrix event the resulting row is zero and has no live
capital. Bienvenu–Cifuentes–Gimbert (2026), Propositions 28 and 33. -/
theorem caseZero_conclusion {q m : ℕ}
    (hq : 0 < q)
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (hM : ∀ a i j, 0 ≤ M a i j)
    (hnull : ∀ (i : Fin m) (E : Finset (Fin m)),
      (supportSelector M).Reaches {i} E →
      (supportSelector M).ClosedState E → E = ∅) :
    ∃ β : ℝ, 0 < β ∧
      ∀ η : ℝ, 0 < η →
        ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
          1 - η ≤ wordProb N
            (fun z : Fin N → Fin q =>
              ∀ v : Fin m → ℝ, NonnegRow v →
                rowLive M (Matrix.vecMul v (wordMatrix M z)) ≤
                  Real.exp (-β * (N : ℝ)) * rowLive M v) := by
  refine ⟨1, by norm_num, ?_⟩
  intro η hη
  obtain ⟨N₀, hN₀⟩ :=
    Filter.eventually_atTop.mp
      (caseZero_probability hq M hM hnull η hη)
  refine ⟨N₀, ?_⟩
  intro N hN
  have hLiveZero : rowLive M (0 : Fin m → ℝ) = 0 :=
    (rowLive_eq_zero_iff M _ (fun _ => le_rfl)).mpr
      (stableRow_zero M)
  calc
    1 - η ≤
        wordProb N
          (fun z : Fin N → Fin q => wordMatrix M z = 0) :=
      hN₀ N hN
    _ ≤ wordProb N
        (fun z : Fin N → Fin q =>
          ∀ v : Fin m → ℝ, NonnegRow v →
            rowLive M (Matrix.vecMul v (wordMatrix M z)) ≤
              Real.exp (-(1 : ℝ) * (N : ℝ)) * rowLive M v) :=
      wordProb_mono hq (fun z hz v hv => by
        have hzv : Matrix.vecMul v (wordMatrix M z) = 0 := by
          rw [hz]
          simp
        calc
          rowLive M (Matrix.vecMul v (wordMatrix M z)) = 0 := by
            rw [hzv, hLiveZero]
          _ ≤ Real.exp (-(1 : ℝ) * (N : ℝ)) * rowLive M v :=
            mul_nonneg (Real.exp_nonneg _) (rowLive_nonneg M v hv))

end Agafonov
