module
public import Agafonov.MatrixNormality.CaseTwoClaimFive
public import Agafonov.WeightedOccupationAlmostSure
public import Mathlib.MeasureTheory.Measure.Basic
public import Mathlib.MeasureTheory.Measure.CompleteLattice
public import Mathlib.MeasureTheory.Measure.Continuity
public import Mathlib.MeasureTheory.Measure.Filter
public import Mathlib.MeasureTheory.Measure.Interval
public import Mathlib.MeasureTheory.Measure.Module
public import Mathlib.MeasureTheory.Measure.OuterMeasure
public import Mathlib.MeasureTheory.Measure.Sum
public import Mathlib.MeasureTheory.MeasurableSpace.Constructions
public import Mathlib.Order.Filter.Finite
public import Mathlib.Analysis.SpecialFunctions.Exp
@[expose] public section

/-!
# Case 2, Claim 5: the finite-word probability form

Bienvenu–Cifuentes–Gimbert, Proposition 30, Case 2, Claim 5, in the form
consumed by Claims 6–9. The almost-sure exponential Live bound of
`caseTwo_claimFive_exponential_ae` holds at all large times for almost every
input. Prefix events have Bernoulli measure equal to the uniform word
probability (`caseTwo_uniformPrefix_measure`), and an almost-surely eventual
property has probability at least `1 - δ` at every large fixed time
(`caseTwo_aeEventually_highProbability`). Hence for every `ε > 0` and `δ > 0`,
at all large lengths `N`, a uniform word satisfies
`rowLive ≤ ε · RowMass` on every basis row with probability at least `1 - δ`
(`caseTwo_claimFive_finiteWord_probability`).
-/

open Filter MeasureTheory Topology
open scoped BigOperators ENNReal

namespace Agafonov

/-- The action on a basis row at time n is the corresponding row of
the function-coded prefix matrix. Bienvenu–Cifuentes–Gimbert,
Proposition 30, Case 2, Claim 5. -/
theorem caseTwo_windowBasisRow_eq_wordMatrix {q m : ℕ}
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (x : ℕ → Fin q) (i : Fin m) (n : ℕ) :
    windowContractionRow M x
        (fun j => if j = i then (1 : ℝ) else 0) n =
      (wordMatrix M (fun k : Fin n => x k)) i := by
  classical
  change Matrix.vecMul
      (fun j => if j = i then (1 : ℝ) else 0)
      (wordMatrixList M (List.ofFn (fun k : Fin n => x k))) =
    (wordMatrix M (fun k : Fin n => x k)) i
  rw [← wordMatrix_eq_wordMatrixList]
  funext j
  simp [Matrix.vecMul, dotProduct]

/-- The uniform Bernoulli measure of a finite-prefix event is its
finite-word probability, embedded into the extended nonnegative
reals. Bienvenu–Cifuentes–Gimbert, Proposition 30, Case 2,
Claim 5 (finite-word probability form). -/
theorem caseTwo_uniformPrefix_measure {q : ℕ}
    (hq : 0 < q) (N : ℕ) (P : (Fin N → Fin q) → Prop) :
    (LetterDistribution.uniform q hq).bernoulli
        {x : ℕ → Fin q | P (fun k : Fin N => x k)} =
      ENNReal.ofReal (wordProb N P) := by
  classical
  rw [(LetterDistribution.uniform q hq).bernoulli_prefix_predicate N P]
  change
    ENNReal.ofReal
        (∑ z ∈ Finset.univ.filter P,
          (LetterDistribution.uniform q hq).wordMass (List.ofFn z)) =
      ENNReal.ofReal
        (((Finset.univ.filter P).card : ℝ) / (q : ℝ) ^ N)
  congr 1
  simp only [LetterDistribution.uniform_wordMass, List.length_ofFn]
  simp [div_eq_mul_inv, nsmul_eq_mul]

private def caseTwoTailEvent {Ω : Type*}
    (s : ℕ → Set Ω) (K : ℕ) : Set Ω :=
  {ω | ∀ n : ℕ, K ≤ n → ω ∈ s n}

/-- A probability-one eventual property produces, at all sufficiently
large fixed times, event probabilities at least one minus any
positive error. Bienvenu–Cifuentes–Gimbert, Proposition 30,
Case 2, Claim 5 (passage to finite-word probabilities). -/
theorem caseTwo_aeEventually_highProbability {Ω : Type*}
    [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ]
    (s : ℕ → Set Ω) (hs : ∀ n, MeasurableSet (s n))
    (hAE : ∀ᵐ ω ∂μ, ∀ᶠ n : ℕ in atTop, ω ∈ s n)
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      1 - δ ≤ (μ (s N)).toReal := by
  have hmeas (K : ℕ) : MeasurableSet (caseTwoTailEvent s K) := by
    have hEq : caseTwoTailEvent s K = ⋂ n : ℕ, ⋂ (_ : K ≤ n), s n := by
      ext ω
      simp [caseTwoTailEvent]
    rw [hEq]
    exact MeasurableSet.iInter (fun n =>
      MeasurableSet.iInter (fun _ => hs n))
  have hmono : Monotone (caseTwoTailEvent s) := by
    intro K L hKL ω hω
    exact fun n hn => hω n (hKL.trans hn)
  have hunionAE :
      ∀ᵐ ω ∂μ, ω ∈ ⋃ K : ℕ, caseTwoTailEvent s K := by
    filter_upwards [hAE] with ω hω
    obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp hω
    exact Set.mem_iUnion.mpr ⟨K, hK⟩
  have hunion :
      μ (⋃ K : ℕ, caseTwoTailEvent s K) = 1 :=
    (MeasureTheory.mem_ae_iff_prob_eq_one
      (MeasurableSet.iUnion hmeas)).mp hunionAE
  have hsup :
      (⨆ K : ℕ, μ (caseTwoTailEvent s K)) = 1 := by
    rw [← hmono.measure_iUnion]
    exact hunion
  have hlt :
      ENNReal.ofReal (1 - δ) <
        ⨆ K : ℕ, μ (caseTwoTailEvent s K) := by
    rw [hsup]
    exact ENNReal.ofReal_lt_one.mpr (by linarith)
  obtain ⟨K, hK⟩ := (lt_iSup_iff).mp hlt
  refine ⟨K, ?_⟩
  intro N hKN
  have hsubset : caseTwoTailEvent s K ⊆ s N := by
    intro ω hω
    exact hω N hKN
  have hbound : ENNReal.ofReal (1 - δ) ≤ μ (s N) :=
    (le_of_lt hK).trans (measure_mono hsubset)
  have hfinite : μ (s N) ≠ ∞ := by
    exact ne_top_of_le_ne_top (by simp)
      (MeasureTheory.prob_le_one (μ := μ) (s := s N))
  exact (ENNReal.ofReal_le_iff_le_toReal hfinite).mp hbound

private theorem caseTwo_probability_prefix_measurable {q N : ℕ}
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

private theorem caseTwo_probability_basisSupport {m : ℕ}
    (i : Fin m) :
    HasPosSupport ({i} : Finset (Fin m))
      (fun j => if j = i then (1 : ℝ) else 0) := by
  classical
  constructor
  · intro j hj
    have hji : j = i := Finset.mem_singleton.mp hj
    subst j
    simp
  · intro j hj
    have hji : j ≠ i :=
      fun h => hj (Finset.mem_singleton.mpr h)
    simp [hji]

private theorem caseTwo_probability_extinctRow_zero {q m : ℕ}
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (hM : ∀ a i j, 0 ≤ M a i j)
    (x : ℕ → Fin q) (i : Fin m) (n : ℕ)
    (hdead :
      (supportSelector M).run {i} (prefixList x n) = ∅) :
    windowContractionRow M x
        (fun j => if j = i then (1 : ℝ) else 0) n = 0 := by
  have hpos :=
    caseTwo_window_hasPosSupport M hM
      ({i} : Finset (Fin m)) x
      (fun j => if j = i then (1 : ℝ) else 0)
      (caseTwo_probability_basisSupport i) n
  have hs :
      windowContractionSupport M
        ({i} : Finset (Fin m)) x n = ∅ := hdead
  rw [hs] at hpos
  funext j
  exact hpos.2 j (Finset.notMem_empty j)

private theorem caseTwo_probability_basisMass_nonneg {q m : ℕ}
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (hM : ∀ a i j, 0 ≤ M a i j)
    (x : ℕ → Fin q) (i : Fin m) (n : ℕ) :
    0 ≤ RowMass
      (windowContractionRow M x
        (fun j => if j = i then (1 : ℝ) else 0) n) := by
  have hpos :=
    caseTwo_window_hasPosSupport M hM
      ({i} : Finset (Fin m)) x
      (fun j => if j = i then (1 : ℝ) else 0)
      (caseTwo_probability_basisSupport i) n
  change 0 ≤
    ∑ j : Fin m,
      windowContractionRow M x
        (fun k => if k = i then (1 : ℝ) else 0) n j
  apply Finset.sum_nonneg
  intro j _
  by_cases hj :
      j ∈ windowContractionSupport M ({i} : Finset (Fin m)) x n
  · exact (hpos.1 j hj).le
  · exact le_of_eq (hpos.2 j hj).symm

private theorem caseTwo_probability_rowLive_zero {q m : ℕ}
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ) :
    rowLive M (0 : Fin m → ℝ) = 0 :=
  (rowLive_eq_zero_iff M _ (fun _ => le_rfl)).mpr
    (stableRow_zero M)

private theorem caseTwo_probability_exp_eventually
    (C κ ε : ℝ) (hκ : 0 < κ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      C * Real.exp (-κ * (n : ℝ)) ≤ ε := by
  have hscale :
      Tendsto (fun n : ℕ => κ * (n : ℝ)) atTop atTop :=
    (tendsto_const_mul_atTop_of_pos hκ).mpr
      tendsto_natCast_atTop_atTop
  have hexp :
      Tendsto
        (fun n : ℕ => Real.exp (-(κ * (n : ℝ))))
        atTop (𝓝 (0 : ℝ)) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp hscale
  have hmul :
      Tendsto
        (fun n : ℕ => C * Real.exp (-(κ * (n : ℝ))))
        atTop (𝓝 (C * (0 : ℝ))) :=
    tendsto_const_nhds.mul hexp
  have hzero :
      Tendsto (fun n : ℕ => C * Real.exp (-κ * (n : ℝ)))
        atTop (𝓝 (0 : ℝ)) := by
    simpa only [neg_mul, mul_zero] using hmul
  exact hzero.eventually (eventually_le_nhds hε)

private theorem caseTwo_probability_eventuallyGood {q m : ℕ}
    (hq : 0 < q)
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (hM : ∀ a i j, 0 ≤ M a i j)
    (hsf : SuperfairRows M)
    (F : Finset (Fin m)) (hF : F.Nonempty)
    (w : List (Fin q)) (hw : 0 < w.length)
    (hpseudo : ListPseudoMixes M F w)
    (y : Fin m → ℝ) (hy : HasPosSupport F y)
    (hyUnit : RowMass y = 1)
    (hRisk : ∀ z : List (Fin q),
      0 < RowMass (Matrix.vecMul y (wordMatrixList M z)) →
        wordRisk M
          ((RowMass (Matrix.vecMul y (wordMatrixList M z)))⁻¹ •
            Matrix.vecMul y (wordMatrixList M z)) = 0)
    (hreturn : ∀ (i : Fin m) (E : Finset (Fin m)),
      (supportSelector M).Reaches {i} E →
      (supportSelector M).ClosedState E →
      E ≠ ∅ → (supportSelector M).Reaches E F)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᵐ x ∂(LetterDistribution.uniform q hq).bernoulli,
      ∀ᶠ n : ℕ in atTop,
        ∀ i : Fin m,
          rowLive M
              (windowContractionRow M x
                (fun j => if j = i then (1 : ℝ) else 0) n) ≤
            ε * RowMass
              (windowContractionRow M x
                (fun j => if j = i then (1 : ℝ) else 0) n) := by
  have hAE :=
    caseTwo_claimFive_exponential_ae
      hq M hM hsf F hF w hw hpseudo
      y hy hyUnit hRisk hreturn
  filter_upwards [hAE] with x hx
  apply (Filter.eventually_all).mpr
  intro i
  rcases hx i with hdead |
      ⟨t, C, κ, _htF, _hC, hκ, hLive⟩
  · obtain ⟨t, _ht, hstay⟩ := hdead
    refine Filter.eventually_atTop.mpr ⟨t, ?_⟩
    intro n htn
    have hzero :
        windowContractionRow M x
          (fun j => if j = i then (1 : ℝ) else 0) n = 0 :=
      caseTwo_probability_extinctRow_zero M hM x i n (hstay n htn)
    rw [hzero]
    simp [RowMass, caseTwo_probability_rowLive_zero]
  · filter_upwards
      [caseTwo_probability_exp_eventually C κ ε hκ hε,
       caseTwo_probability_exp_eventually C κ 1 hκ (by norm_num),
       eventually_ge_atTop t]
      with n hsmall hone htn
    calc
      rowLive M
          (windowContractionRow M x
            (fun j => if j = i then (1 : ℝ) else 0) n) ≤
          (C * Real.exp (-κ * (n : ℝ))) *
            RowMass (windowContractionRow M x
              (fun j => if j = i then (1 : ℝ) else 0) n) :=
        hLive n htn hone
      _ ≤ ε *
          RowMass (windowContractionRow M x
            (fun j => if j = i then (1 : ℝ) else 0) n) :=
        mul_le_mul_of_nonneg_right hsmall
          (caseTwo_probability_basisMass_nonneg M hM x i n)

private theorem caseTwo_probability_wordProb_nonneg {q N : ℕ}
    (P : (Fin N → Fin q) → Prop) : 0 ≤ wordProb N P := by
  classical
  unfold wordProb
  exact div_nonneg (Nat.cast_nonneg _)
    (pow_nonneg (Nat.cast_nonneg q) N)

/-- Bienvenu–Cifuentes–Gimbert, Proposition 30, Case 2,
Claim 5, in its finite-word probability form: for every positive
relative Live tolerance and every positive probability error,
all sufficiently long uniform words simultaneously satisfy the
relative Live bound for every basis row. -/
theorem caseTwo_claimFive_finiteWord_probability {q m : ℕ}
    (hq : 0 < q)
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (hM : ∀ a i j, 0 ≤ M a i j)
    (hsf : SuperfairRows M)
    (F : Finset (Fin m)) (hF : F.Nonempty)
    (w : List (Fin q)) (hw : 0 < w.length)
    (hpseudo : ListPseudoMixes M F w)
    (y : Fin m → ℝ) (hy : HasPosSupport F y)
    (hyUnit : RowMass y = 1)
    (hRisk : ∀ z : List (Fin q),
      0 < RowMass (Matrix.vecMul y (wordMatrixList M z)) →
        wordRisk M
          ((RowMass (Matrix.vecMul y (wordMatrixList M z)))⁻¹ •
            Matrix.vecMul y (wordMatrixList M z)) = 0)
    (hreturn : ∀ (i : Fin m) (E : Finset (Fin m)),
      (supportSelector M).Reaches {i} E →
      (supportSelector M).ClosedState E →
      E ≠ ∅ → (supportSelector M).Reaches E F)
    (ε δ : ℝ) (hε : 0 < ε) (hδ : 0 < δ) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      1 - δ ≤ wordProb N
        (fun z : Fin N → Fin q =>
          ∀ i : Fin m,
            rowLive M ((wordMatrix M z) i) ≤
              ε * RowMass ((wordMatrix M z) i)) := by
  let s : ℕ → Set (ℕ → Fin q) := fun N =>
    {x | ∀ i : Fin m,
      rowLive M ((wordMatrix M (fun k : Fin N => x k)) i) ≤
        ε * RowMass ((wordMatrix M (fun k : Fin N => x k)) i)}
  have hs (N : ℕ) : MeasurableSet (s N) := by
    change MeasurableSet
      {x : ℕ → Fin q |
        (fun z : Fin N → Fin q =>
          ∀ i : Fin m,
            rowLive M ((wordMatrix M z) i) ≤
              ε * RowMass ((wordMatrix M z) i))
        (fun k : Fin N => x k)}
    exact caseTwo_probability_prefix_measurable (q := q) (N := N)
      (fun z : Fin N → Fin q =>
        ∀ i : Fin m,
          rowLive M ((wordMatrix M z) i) ≤
            ε * RowMass ((wordMatrix M z) i))
  have hpath :=
    caseTwo_probability_eventuallyGood
      hq M hM hsf F hF w hw hpseudo y hy hyUnit
      hRisk hreturn ε hε
  have hAE :
      ∀ᵐ x ∂(LetterDistribution.uniform q hq).bernoulli,
        ∀ᶠ N : ℕ in atTop, x ∈ s N := by
    filter_upwards [hpath] with x hx
    filter_upwards [hx] with N hN
    change
      ∀ i : Fin m,
        rowLive M ((wordMatrix M (fun k : Fin N => x k)) i) ≤
          ε * RowMass ((wordMatrix M (fun k : Fin N => x k)) i)
    intro i
    simpa only [caseTwo_windowBasisRow_eq_wordMatrix M x i N]
      using hN i
  obtain ⟨N₀, hN₀⟩ :=
    caseTwo_aeEventually_highProbability
      (LetterDistribution.uniform q hq).bernoulli
      s hs hAE δ hδ
  refine ⟨N₀, ?_⟩
  intro N hN
  have hprefix :
      (LetterDistribution.uniform q hq).bernoulli (s N) =
        ENNReal.ofReal
          (wordProb N
            (fun z : Fin N → Fin q =>
              ∀ i : Fin m,
                rowLive M ((wordMatrix M z) i) ≤
                  ε * RowMass ((wordMatrix M z) i))) := by
    change
      (LetterDistribution.uniform q hq).bernoulli
          {x : ℕ → Fin q |
            (fun z : Fin N → Fin q =>
              ∀ i : Fin m,
                rowLive M ((wordMatrix M z) i) ≤
                  ε * RowMass ((wordMatrix M z) i))
            (fun k : Fin N => x k)} = _
    exact caseTwo_uniformPrefix_measure hq N
      (fun z : Fin N → Fin q =>
        ∀ i : Fin m,
          rowLive M ((wordMatrix M z) i) ≤
            ε * RowMass ((wordMatrix M z) i))
  calc
    1 - δ ≤
        ((LetterDistribution.uniform q hq).bernoulli (s N)).toReal :=
      hN₀ N hN
    _ = (ENNReal.ofReal
          (wordProb N
            (fun z : Fin N → Fin q =>
              ∀ i : Fin m,
                rowLive M ((wordMatrix M z) i) ≤
                  ε * RowMass ((wordMatrix M z) i)))).toReal := by
      rw [hprefix]
    _ = wordProb N
          (fun z : Fin N → Fin q =>
            ∀ i : Fin m,
              rowLive M ((wordMatrix M z) i) ≤
                ε * RowMass ((wordMatrix M z) i)) :=
      ENNReal.toReal_ofReal (caseTwo_probability_wordProb_nonneg _)

end Agafonov
