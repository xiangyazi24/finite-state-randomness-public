module
public import Agafonov.Closing.Umbrella.UniformProjectiveRate
@[expose] public section

/-!
# Case 2, Claim 5 with a fixed exponential rate

Bienvenu–Cifuentes–Gimbert, Proposition 30, Case 2, Claim 5 as printed: one
fixed `α > 0` serves every `η > 0` and all large `N`. The visit density of the
bottom support has a deterministic positive lower bound, the minimum over the
finitely many closed support states (`bottomVisitDensity_uniform_ae`); with
the fixed contraction coefficient of the pseudo-mixing word this fixes the
Hilbert contraction rate `κ` outside the almost-sure quantifier
(`caseTwo_claimFive_exponential_uniform_ae`). Only the prefactor depends on the
path, and it is absorbed by halving the rate, which gives
`rowLive ≤ exp(-α N) · RowMass` on every basis row with probability at least
`1 - η` (`caseTwo_claimFive_rate`); the paper's constant 4 is not needed.
-/

open Filter Topology MeasureTheory
open scoped BigOperators Classical
namespace Agafonov

private theorem caseTwo_rate_prefix_measurable {q N : ℕ}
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

private theorem caseTwo_rate_extinctRow_zero {q m : ℕ}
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
      (caseTwo_rate_basis_hasPosSupport i) n
  have hs :
      windowContractionSupport M
        ({i} : Finset (Fin m)) x n = ∅ := hdead
  rw [hs] at hpos
  funext j
  exact hpos.2 j (Finset.notMem_empty j)

private theorem caseTwo_rate_basisMass_nonneg {q m : ℕ}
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
      (caseTwo_rate_basis_hasPosSupport i) n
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

private theorem caseTwo_rate_rowLive_zero {q m : ℕ}
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ) :
    rowLive M (0 : Fin m → ℝ) = 0 :=
  (rowLive_eq_zero_iff M _ (fun _ => le_rfl)).mpr
    (stableRow_zero M)

private theorem caseTwo_rate_exp_eventually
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

private theorem caseTwo_rate_wordProb_nonneg {q N : ℕ}
    (P : (Fin N → Fin q) → Prop) : 0 ≤ wordProb N P := by
  classical
  unfold wordProb
  exact div_nonneg (Nat.cast_nonneg _)
    (pow_nonneg (Nat.cast_nonneg q) N)

/-- A path-dependent positive multiplier can be absorbed into half
of a fixed exponential rate at all sufficiently large indices.
Bienvenu–Cifuentes–Gimbert (2026), Proposition 30, Claim 5. -/
private theorem caseTwo_rate_absorb_prefactor
    (C κ : ℝ) (hκ : 0 < κ) :
    ∀ᶠ n : ℕ in atTop,
      C * Real.exp (-κ * (n : ℝ)) ≤
        Real.exp (-(κ / 2) * (n : ℝ)) := by
  have hhalf : 0 < κ / 2 := by positivity
  have hevent :=
    caseTwo_rate_exp_eventually C (κ / 2) 1 hhalf (by norm_num)
  filter_upwards [hevent] with n hn
  have hfactor :
      Real.exp (-κ * (n : ℝ)) =
        Real.exp (-(κ / 2) * (n : ℝ)) *
          Real.exp (-(κ / 2) * (n : ℝ)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [hfactor]
  calc
    C * (Real.exp (-(κ / 2) * (n : ℝ)) *
        Real.exp (-(κ / 2) * (n : ℝ))) =
      (C * Real.exp (-(κ / 2) * (n : ℝ))) *
        Real.exp (-(κ / 2) * (n : ℝ)) := by ring
    _ ≤ 1 * Real.exp (-(κ / 2) * (n : ℝ)) :=
      mul_le_mul_of_nonneg_right hn (Real.exp_pos _).le
    _ = Real.exp (-(κ / 2) * (n : ℝ)) := one_mul _


/-- Claim 5 with one fixed exponential rate for every sufficiently
long finite word: almost all paths have a faster rate κ, so their
individual positive prefactors are absorbed into α = κ/2.
The bound here uses coefficient 1, hence implies the printed
coefficient 4. Bienvenu–Cifuentes–Gimbert (2026), Proposition 30,
Case 2, Claim 5 (26:18–27:13). -/
theorem caseTwo_claimFive_rate {q m : ℕ}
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
      E ≠ ∅ → (supportSelector M).Reaches E F) :
    ∃ α : ℝ, 0 < α ∧
      ∀ η : ℝ, 0 < η →
        ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
          1 - η ≤ wordProb N
            (fun z : Fin N → Fin q =>
              ∀ i : Fin m,
                rowLive M ((wordMatrix M z) i) ≤
                  Real.exp (-α * (N : ℝ)) *
                    RowMass ((wordMatrix M z) i)) := by
  classical
  obtain ⟨κ, hκ, hpath⟩ :=
    caseTwo_claimFive_exponential_uniform_ae
      hq M hM hsf F hF w hw hpseudo y hy hyUnit hRisk hreturn
  let α : ℝ := κ / 2
  have hα : 0 < α := by dsimp [α]; positivity
  refine ⟨α, hα, ?_⟩
  intro η hη
  have hEventually :
      ∀ᵐ x ∂(LetterDistribution.uniform q hq).bernoulli,
        ∀ᶠ N : ℕ in atTop,
          ∀ i : Fin m,
            rowLive M
                (windowContractionRow M x
                  (fun j => if j = i then (1 : ℝ) else 0) N) ≤
              Real.exp (-α * (N : ℝ)) *
                RowMass
                  (windowContractionRow M x
                    (fun j => if j = i then (1 : ℝ) else 0) N) := by
    filter_upwards [hpath] with x hx
    apply (Filter.eventually_all).mpr
    intro i
    rcases hx i with hdead | ⟨t, C, _htF, _hC, hLive⟩
    · obtain ⟨t, _ht, hstay⟩ := hdead
      refine Filter.eventually_atTop.mpr ⟨t, ?_⟩
      intro N htn
      have hzero :=
        caseTwo_rate_extinctRow_zero M hM x i N (hstay N htn)
      rw [hzero]
      simp [RowMass, caseTwo_rate_rowLive_zero]
    · filter_upwards
        [caseTwo_rate_absorb_prefactor C κ hκ,
          caseTwo_rate_exp_eventually C κ 1 hκ (by norm_num),
          eventually_ge_atTop t]
        with N hCexp hCone hNt
      have hmass : 0 ≤ RowMass
          (windowContractionRow M x
            (fun j => if j = i then (1 : ℝ) else 0) N) :=
        caseTwo_rate_basisMass_nonneg M hM x i N
      calc
        rowLive M
            (windowContractionRow M x
              (fun j => if j = i then (1 : ℝ) else 0) N) ≤
            (C * Real.exp (-κ * (N : ℝ))) *
              RowMass (windowContractionRow M x
                (fun j => if j = i then (1 : ℝ) else 0) N) :=
          hLive N hNt hCone
        _ ≤ Real.exp (-α * (N : ℝ)) *
              RowMass (windowContractionRow M x
                (fun j => if j = i then (1 : ℝ) else 0) N) :=
          mul_le_mul_of_nonneg_right hCexp hmass
  let P : (N : ℕ) → (Fin N → Fin q) → Prop := fun N z =>
    ∀ i : Fin m,
      rowLive M ((wordMatrix M z) i) ≤
        Real.exp (-α * (N : ℝ)) *
          RowMass ((wordMatrix M z) i)
  let s : ℕ → Set (ℕ → Fin q) := fun N =>
    {x | P N (fun k : Fin N => x k)}
  have hs (N : ℕ) : MeasurableSet (s N) := by
    change MeasurableSet {x : ℕ → Fin q |
      P N (fun k : Fin N => x k)}
    exact caseTwo_rate_prefix_measurable (P N)
  have hAE :
      ∀ᵐ x ∂(LetterDistribution.uniform q hq).bernoulli,
        ∀ᶠ N : ℕ in atTop, x ∈ s N := by
    filter_upwards [hEventually] with x hx
    filter_upwards [hx] with N hN
    change ∀ i : Fin m,
      rowLive M ((wordMatrix M (fun k : Fin N => x k)) i) ≤
        Real.exp (-α * (N : ℝ)) *
          RowMass ((wordMatrix M (fun k : Fin N => x k)) i)
    intro i
    simpa only [caseTwo_windowBasisRow_eq_wordMatrix M x i N]
      using hN i
  obtain ⟨N₀, hN₀⟩ :=
    caseTwo_aeEventually_highProbability
      (LetterDistribution.uniform q hq).bernoulli
      s hs hAE η hη
  refine ⟨N₀, ?_⟩
  intro N hN
  have hprefix :
      (LetterDistribution.uniform q hq).bernoulli (s N) =
        ENNReal.ofReal (wordProb N (P N)) := by
    change (LetterDistribution.uniform q hq).bernoulli
      {x : ℕ → Fin q | P N (fun k : Fin N => x k)} = _
    exact caseTwo_uniformPrefix_measure hq N (P N)
  change 1 - η ≤ wordProb N (P N)
  calc
    1 - η ≤
        ((LetterDistribution.uniform q hq).bernoulli (s N)).toReal :=
      hN₀ N hN
    _ = (ENNReal.ofReal (wordProb N (P N))).toReal := by
      rw [hprefix]
    _ = wordProb N (P N) :=
      ENNReal.toReal_ofReal (caseTwo_rate_wordProb_nonneg (P N))


end Agafonov
