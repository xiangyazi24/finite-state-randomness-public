import Agafonov.MatrixNormality.CaseTwoClaimFiveRate
import Agafonov.MatrixNormality.WordRiskCompensation
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Filter Topology MeasureTheory
open scoped BigOperators Classical ENNReal

/-!
# Case 1, Claim 1: positive risk at a positive frequency

Bienvenu–Cifuentes–Gimbert, Proposition 29 (Case 1), the universal risk word
and Claim 1. `caseOne_universalRiskWord_of_projectiveNeighbourhood`: if the
powers of the pseudo-mixing word `w` attract every row of exact support `F`
geometrically to the direction `x` (Proposition 27), and the risk after `z` is
positive at `x` and stays above any lower threshold near `x` in the Hilbert
metric (Lemma 24 on the fixed support), then one word `h = w^k z` has risk
above a fixed `δ > 0` for every row of support `F`. Both premises are explicit
hypotheses here. Given such a word, almost surely every basis row dies out or
accumulates risk at least `α N` (`caseOne_almostSure_riskFrequency_of_universalWord`),
and Claim 1 holds in the finite-word form with probability at least `1 - η`
simultaneously for all basis rows
(`caseOne_claimOne_finiteWord_of_universalRisk`).
-/

namespace Agafonov

noncomputable section

/-- The canonical row used in the basis version of the risk-frequency
estimate. Bienvenu–Cifuentes–Gimbert (2026), Proposition 29, Claim 1. -/
def caseOneBasis {m : ℕ} (i : Fin m) : Fin m → ℝ :=
  fun j => if j = i then 1 else 0

private theorem caseOne_basis_positive {m : ℕ} (i : Fin m) :
    HasPosSupport ({i} : Finset (Fin m)) (caseOneBasis i) := by
  classical
  constructor
  · intro j hj
    have hji : j = i := Finset.mem_singleton.mp hj
    subst j
    simp [caseOneBasis]
  · intro j hj
    have hji : j ≠ i := by
      intro h
      exact hj (Finset.mem_singleton.mpr h)
    simp [caseOneBasis, hji]

private theorem caseOne_list_nonneg {q m : ℕ}
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (hM : ∀ a i j, 0 ≤ M a i j)
    (w : List (Fin q)) (i j : Fin m) :
    0 ≤ wordMatrixList M w i j := by
  have h := wordMatrix_nonneg M hM w.get i j
  rw [wordMatrix_eq_wordMatrixList, List.ofFn_get] at h
  exact h

private theorem caseOne_list_append {q m : ℕ}
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (u v : List (Fin q)) :
    wordMatrixList M (u ++ v) =
      wordMatrixList M u * wordMatrixList M v := by
  simp only [wordMatrixList, List.map_append, List.prod_append]

private def caseOneRepeatWord {q : ℕ} (w : List (Fin q)) : ℕ → List (Fin q)
  | 0 => []
  | k + 1 => caseOneRepeatWord w k ++ w

private theorem caseOne_repeatWord_matrix {q m : ℕ}
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (w : List (Fin q)) (k : ℕ) :
    wordMatrixList M (caseOneRepeatWord w k) =
      (wordMatrixList M w) ^ k := by
  induction k with
  | zero =>
      simp [caseOneRepeatWord, wordMatrixList]
  | succ k ih =>
      change wordMatrixList M (caseOneRepeatWord w k ++ w) =
        (wordMatrixList M w) ^ (k + 1)
      rw [caseOne_list_append, ih, pow_succ]

private theorem caseOne_power_support {m : ℕ}
    (W : Matrix (Fin m) (Fin m) ℝ)
    (hW : ∀ i j, 0 ≤ W i j)
    (F : Finset (Fin m)) (hmix : PseudoMixes W F)
    (u : Fin m → ℝ) (hu : HasPosSupport F u)
    (k : ℕ) :
    HasPosSupport F (Matrix.vecMul u (W ^ k)) := by
  induction k with
  | zero =>
      simpa only [pow_zero, Matrix.vecMul_one] using hu
  | succ k ih =>
      rw [pow_succ, ← Matrix.vecMul_vecMul]
      exact pseudoMixes_vecMul_support W hW F hmix _ ih

/-- Uniform attraction to the projective fixed direction, together with
the support-restricted risk neighbourhood, produces one test word
whose risk is positive for every row with exactly that support.
Bienvenu–Cifuentes–Gimbert (2026), Proposition 29, Case 1. -/
theorem caseOne_universalRiskWord_of_projectiveNeighbourhood {q m : ℕ}
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (hM : ∀ a i j, 0 ≤ M a i j)
    (F : Finset (Fin m)) (w z : List (Fin q))
    (hmix : PseudoMixes (wordMatrixList M w) F)
    (x : Fin m → ℝ)
    (hgeo : ∃ c τ : ℝ, 0 < τ ∧ τ < 1 ∧
      ∀ u : Fin m → ℝ, HasPosSupport F u →
        ∀ k : ℕ, 1 ≤ k →
          HilbertDist F
            (Matrix.vecMul u ((wordMatrixList M w) ^ k)) x ≤ c * τ ^ k)
    (hpositive :
      0 < wordRisk M (Matrix.vecMul x (wordMatrixList M z)))
    (hlocal : ∀ d : ℝ,
      d < wordRisk M (Matrix.vecMul x (wordMatrixList M z)) →
      ∃ ε : ℝ, 0 < ε ∧
        ∀ y : Fin m → ℝ, HasPosSupport F y →
          HilbertDist F y x < ε →
          d < wordRisk M (Matrix.vecMul y (wordMatrixList M z))) :
    ∃ δ : ℝ, 0 < δ ∧
      ∃ h : List (Fin q),
        ∀ u : Fin m → ℝ, HasPosSupport F u →
          δ < wordRisk M
            (Matrix.vecMul u (wordMatrixList M h)) := by
  let δ : ℝ := wordRisk M (Matrix.vecMul x (wordMatrixList M z)) / 2
  have hδ : 0 < δ := by
    dsimp [δ]
    linarith
  have hδsmall :
      δ < wordRisk M (Matrix.vecMul x (wordMatrixList M z)) := by
    dsimp [δ]
    linarith
  obtain ⟨ε, hε, hnear⟩ := hlocal δ hδsmall
  obtain ⟨c, τ, hτpos, hτlt, hclose⟩ := hgeo
  have hlim :
      Tendsto (fun k : ℕ => c * τ ^ k) atTop (𝓝 (0 : ℝ)) := by
    simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one hτpos.le hτlt).const_mul c
  have hev : ∀ᶠ k : ℕ in atTop, c * τ ^ k < ε :=
    hlim.eventually (eventually_lt_nhds hε)
  obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp hev
  let k : ℕ := max K 1
  have hk : 1 ≤ k := le_max_right K 1
  have hKk : K ≤ k := le_max_left K 1
  have hsmall : c * τ ^ k < ε := hK k hKk
  have hW : ∀ i j, 0 ≤ wordMatrixList M w i j :=
    caseOne_list_nonneg M hM w
  let h : List (Fin q) := caseOneRepeatWord w k ++ z
  have hmatrix :
      wordMatrixList M h =
        (wordMatrixList M w) ^ k * wordMatrixList M z := by
    dsimp only [h]
    rw [caseOne_list_append, caseOne_repeatWord_matrix]
  refine ⟨δ, hδ, h, ?_⟩
  intro u hu
  have hsupported :
      HasPosSupport F
        (Matrix.vecMul u ((wordMatrixList M w) ^ k)) :=
    caseOne_power_support _ hW F hmix u hu k
  have hdist :
      HilbertDist F
        (Matrix.vecMul u ((wordMatrixList M w) ^ k)) x < ε :=
    (hclose u hu k hk).trans_lt hsmall
  rw [hmatrix, ← Matrix.vecMul_vecMul]
  exact hnear _ hsupported hdist

private theorem caseOne_prefix_succ {α : Type*}
    (x : ℕ → α) (n : ℕ) :
    prefixList x (n + 1) =
      x 0 :: prefixList (fun j => x (j + 1)) n := by
  simp [prefixList, List.ofFn_succ]

private theorem caseOne_prefix_take {α : Type*}
    (x : ℕ → α) (k n : ℕ) (hkn : k ≤ n) :
    (prefixList x n).take k = prefixList x k := by
  induction k generalizing x n with
  | zero =>
      simp
  | succ k ih =>
      cases n with
      | zero =>
          omega
      | succ n =>
          rw [caseOne_prefix_succ, caseOne_prefix_succ]
          simp only [List.take_succ_cons, List.cons.injEq, true_and]
          exact ih (x := fun j => x (j + 1)) n (by omega)

private theorem caseOne_risk_prefix_sum {q m : ℕ}
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (x : ℕ → Fin q) (i : Fin m) (N : ℕ) :
    riskCompensator M (caseOneBasis i) (prefixList x N) =
      ∑ k ∈ Finset.range N,
        wordRisk M
          (Matrix.vecMul (caseOneBasis i)
            (wordMatrixList M (prefixList x k))) := by
  unfold riskCompensator
  simp only [prefix_length]
  apply Finset.sum_congr rfl
  intro k hk
  rw [caseOne_prefix_take x k N (Finset.mem_range.mp hk).le]

private theorem caseOne_shifted_risk_sum
    (risk : ℕ → ℝ) (hnonneg : ∀ k, 0 ≤ risk k)
    (ell K : ℕ) :
    (∑ t ∈ Finset.range K, risk (t + ell)) ≤
      ∑ k ∈ Finset.range (K + ell), risk k := by
  have hprefix :
      0 ≤ ∑ k ∈ Finset.range ell, risk k :=
    Finset.sum_nonneg (fun k _ => hnonneg k)
  calc
    (∑ t ∈ Finset.range K, risk (t + ell)) =
        ∑ t ∈ Finset.range K, risk (ell + t) := by
          apply Finset.sum_congr rfl
          intro t _
          rw [Nat.add_comm]
    _ ≤ (∑ k ∈ Finset.range ell, risk k) +
          ∑ t ∈ Finset.range K, risk (ell + t) :=
      le_add_of_nonneg_left hprefix
    _ = ∑ k ∈ Finset.range (K + ell), risk k := by
      rw [Nat.add_comm K ell, Finset.sum_range_add]

private theorem caseOne_window_risk_sum
    (risk : ℕ → ℝ) (good : ℕ → Prop)
    (ell K : ℕ) (δ : ℝ) (_hδ : 0 ≤ δ)
    (hnonneg : ∀ k, 0 ≤ risk k)
    (hgood : ∀ t, good t → δ ≤ risk (t + ell)) :
    δ * (∑ t ∈ Finset.range K,
      if good t then (1 : ℝ) else 0) ≤
        ∑ k ∈ Finset.range (K + ell), risk k := by
  classical
  have hscaled :
      (∑ t ∈ Finset.range K,
        if good t then δ else 0) =
          δ * (∑ t ∈ Finset.range K,
            if good t then (1 : ℝ) else 0) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro t _
    by_cases ht : good t <;> simp [ht]
  have hterms (t : ℕ) :
      (if good t then δ else 0) ≤ risk (t + ell) := by
    by_cases ht : good t
    · simpa only [if_pos ht] using hgood t ht
    · simpa only [if_neg ht] using hnonneg (t + ell)
  calc
    δ * (∑ t ∈ Finset.range K,
      if good t then (1 : ℝ) else 0) =
        (∑ t ∈ Finset.range K, if good t then δ else 0) :=
      hscaled.symm
    _ ≤ ∑ t ∈ Finset.range K, risk (t + ell) :=
      Finset.sum_le_sum (fun t _ => hterms t)
    _ ≤ ∑ k ∈ Finset.range (K + ell), risk k :=
      caseOne_shifted_risk_sum risk hnonneg ell K

/-- Positive risk at every designated completed window, together with
positive limiting frequency of those windows, forces linear
compensated risk. The window ending at t+ell contributes only when
t+ell < N, respecting strict prefixes.
Bienvenu–Cifuentes–Gimbert (2026), Proposition 29, Case 1, Claim 1. -/
private theorem caseOne_eventualRisk_of_windowFrequency
    (risk : ℕ → ℝ) (good : ℕ → Prop) (ell : ℕ)
    (δ ρ α : ℝ) (hδ : 0 < δ) (hα : α < δ * ρ)
    (hnonneg : ∀ k, 0 ≤ risk k)
    (hgood : ∀ t, good t → δ ≤ risk (t + ell))
    (hfreq : Tendsto
      (fun K : ℕ =>
        (∑ t ∈ Finset.range K,
          if good t then (1 : ℝ) else 0) / (K : ℝ))
      atTop (𝓝 ρ)) :
    ∀ᶠ N : ℕ in atTop,
      α * (N : ℝ) ≤ ∑ k ∈ Finset.range N, risk k := by
  classical
  have hratio :
      Tendsto (fun K : ℕ =>
        (K : ℝ) / ((K + ell : ℕ) : ℝ)) atTop (𝓝 (1 : ℝ)) := by
    simpa only [Nat.cast_add] using
      tendsto_natCast_div_add_atTop (ell : ℝ)
  have hlimit :
      Tendsto
        (fun K : ℕ =>
          (δ * ((∑ t ∈ Finset.range K,
            if good t then (1 : ℝ) else 0) / (K : ℝ))) *
              ((K : ℝ) / ((K + ell : ℕ) : ℝ)))
        atTop (𝓝 (δ * ρ)) := by
    simpa only [mul_one] using (hfreq.const_mul δ).mul hratio
  have hev :
      ∀ᶠ K : ℕ in atTop,
        α < (δ * ((∑ t ∈ Finset.range K,
          if good t then (1 : ℝ) else 0) / (K : ℝ))) *
            ((K : ℝ) / ((K + ell : ℕ) : ℝ)) :=
    hlimit.eventually (eventually_gt_nhds hα)
  obtain ⟨K₀, hK₀⟩ := Filter.eventually_atTop.mp hev
  filter_upwards [eventually_ge_atTop (K₀ + ell + 1)] with N hN
  let K : ℕ := N - ell
  have hNK : N = K + ell := by
    dsimp [K]
    omega
  have hK : K₀ ≤ K := by
    dsimp [K]
    omega
  have hKpos : 0 < K := by
    dsimp [K]
    omega
  have hNpos : 0 < (N : ℝ) := by
    exact_mod_cast (show 0 < N by omega)
  have hKne : (K : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.ne_of_gt hKpos)
  have hKellne : ((K + ell : ℕ) : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt (show 0 < K + ell by omega))
  have hfraction :
      (δ * ((∑ t ∈ Finset.range K,
        if good t then (1 : ℝ) else 0) / (K : ℝ))) *
          ((K : ℝ) / ((K + ell : ℕ) : ℝ)) =
        δ * (∑ t ∈ Finset.range K,
          if good t then (1 : ℝ) else 0) / ((K + ell : ℕ) : ℝ) := by
    field_simp [hKne, hKellne]
  have hlower :
      α < δ * (∑ t ∈ Finset.range K,
        if good t then (1 : ℝ) else 0) / (N : ℝ) := by
    have hh := hK₀ K hK
    rw [hfraction] at hh
    rw [hNK]
    exact hh
  have hmul :
      α * (N : ℝ) ≤
        δ * (∑ t ∈ Finset.range K,
          if good t then (1 : ℝ) else 0) :=
    le_of_lt ((lt_div_iff₀ hNpos).mp hlower)
  calc
    α * (N : ℝ) ≤
        δ * (∑ t ∈ Finset.range K,
          if good t then (1 : ℝ) else 0) := hmul
    _ ≤ ∑ k ∈ Finset.range N, risk k := by
      rw [hNK]
      exact caseOne_window_risk_sum risk good ell K δ hδ.le
        hnonneg hgood

private theorem caseOne_basisRisk_nonneg {q m : ℕ}
    (hq : 0 < q)
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (hM : ∀ a i j, 0 ≤ M a i j)
    (hsf : SuperfairRows M)
    (x : ℕ → Fin q) (i : Fin m) (k : ℕ) :
    0 ≤ wordRisk M
      (Matrix.vecMul (caseOneBasis i)
        (wordMatrixList M (prefixList x k))) := by
  have hb : NonnegRow (caseOneBasis i) := by
    intro j
    by_cases hj : j = i <;> simp [caseOneBasis, hj]
  have hu : NonnegRow
      (Matrix.vecMul (caseOneBasis i)
        (wordMatrixList M (prefixList x k))) := by
    intro j
    change 0 ≤ ∑ a : Fin m,
      caseOneBasis i a * wordMatrixList M (prefixList x k) a j
    exact Finset.sum_nonneg (fun a _ =>
      mul_nonneg (hb a)
        (caseOne_list_nonneg M hM (prefixList x k) a j))
  exact wordRisk_nonneg hq M hM hsf _ hu

private theorem caseOne_extinct_basis {q m : ℕ}
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (hM : ∀ a i j, 0 ≤ M a i j)
    (x : ℕ → Fin q) (i : Fin m) (N : ℕ)
    (hdead : (supportSelector M).run {i} (prefixList x N) = ∅) :
    (wordMatrix M (fun k : Fin N => x k)) i = 0 := by
  have hp := caseTwo_window_hasPosSupport M hM
    ({i} : Finset (Fin m)) x
    (caseOneBasis i) (caseOne_basis_positive i) N
  change HasPosSupport
    ((supportSelector M).run {i} (prefixList x N))
    (Matrix.vecMul (caseOneBasis i)
      (wordMatrixList M (prefixList x N))) at hp
  rw [hdead] at hp
  have hrow :
      Matrix.vecMul (caseOneBasis i)
        (wordMatrixList M (prefixList x N)) = 0 := by
    funext j
    exact hp.2 j (Finset.notMem_empty j)
  have hmatrix := caseTwo_windowBasisRow_eq_wordMatrix M x i N
  change Matrix.vecMul (caseOneBasis i)
      (wordMatrixList M (prefixList x N)) =
        (wordMatrix M (fun k : Fin N => x k)) i at hmatrix
  exact hmatrix.symm.trans hrow

private theorem caseOne_positive_completed_window {q m : ℕ}
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (hM : ∀ a i j, 0 ≤ M a i j)
    (F : Finset (Fin m)) (h : List (Fin q))
    (δ : ℝ)
    (hrisk : ∀ u : Fin m → ℝ, HasPosSupport F u →
      δ ≤ wordRisk M (Matrix.vecMul u (wordMatrixList M h)))
    (x : ℕ → Fin q) (i : Fin m) (t : ℕ)
    (hstate : (supportSelector M).run {i} (prefixList x t) = F)
    (hword : ∀ j : Fin h.length, x (t + j.val) = h.get j) :
    δ ≤ wordRisk M
      (Matrix.vecMul (caseOneBasis i)
        (wordMatrixList M (prefixList x (t + h.length)))) := by
  let u : Fin m → ℝ :=
    Matrix.vecMul (caseOneBasis i)
      (wordMatrixList M (prefixList x t))
  have hu : HasPosSupport F u := by
    have hs := caseTwo_window_hasPosSupport M hM
      ({i} : Finset (Fin m)) x
      (caseOneBasis i) (caseOne_basis_positive i) t
    change HasPosSupport
      ((supportSelector M).run {i} (prefixList x t)) u at hs
    rw [hstate] at hs
    exact hs
  have hprefix :
      prefixList (fun j => x (t + j)) h.length = h := by
    change List.ofFn
      (fun j : Fin h.length => x (t + j.val)) = h
    have hfun :
        (fun j : Fin h.length => x (t + j.val)) = h.get := by
      funext j
      exact hword j
    rw [hfun, List.ofFn_get]
  have haction :
      Matrix.vecMul (caseOneBasis i)
        (wordMatrixList M (prefixList x (t + h.length))) =
      Matrix.vecMul u (wordMatrixList M h) := by
    rw [prefix_add, hprefix, caseOne_list_append,
      Matrix.vecMul_vecMul]
  rw [haction]
  exact hrisk u hu

/-- A positive-risk test word at a fixed bottom support and the
uniform bottom-visit density imply eventual extinction or linear
risk on almost every input, simultaneously for all basis rows.
The word completion is counted at a strict prefix.
Bienvenu–Cifuentes–Gimbert (2026), Proposition 29, Case 1, Claim 1. -/
theorem caseOne_almostSure_riskFrequency_of_universalWord {q m : ℕ}
    (hq : 0 < q)
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (hM : ∀ a i j, 0 ≤ M a i j)
    (hsf : SuperfairRows M)
    (F : Finset (Fin m))
    (hreturn : ∀ (i : Fin m) (E : Finset (Fin m)),
      (supportSelector M).Reaches {i} E →
      (supportSelector M).ClosedState E →
      E ≠ ∅ → (supportSelector M).Reaches E F)
    (h : List (Fin q)) (δ : ℝ) (hδ : 0 < δ)
    (hrisk : ∀ u : Fin m → ℝ, HasPosSupport F u →
      δ ≤ wordRisk M (Matrix.vecMul u (wordMatrixList M h))) :
    ∃ ρ₀ : ℝ, 0 < ρ₀ ∧
      ∀ α : ℝ, α < δ * ρ₀ →
        ∀ᵐ x ∂(LetterDistribution.uniform q hq).bernoulli,
          ∀ i : Fin m,
            ∀ᶠ N : ℕ in atTop,
              (wordMatrix M (fun k : Fin N => x k)) i = 0 ∨
                α * (N : ℝ) ≤
                  riskCompensator M (caseOneBasis i) (prefixList x N) := by
  obtain ⟨ρ₀, hρ₀, hpaths⟩ :=
    bottomVisitDensity_uniform_ae hq M F hreturn h
  refine ⟨ρ₀, hρ₀, ?_⟩
  intro α hα
  filter_upwards [hpaths] with x hx
  intro i
  rcases hx i with ⟨t, _ht, hdead⟩ | ⟨ρ, _hρ, hρbound, hfreq⟩
  · filter_upwards [eventually_ge_atTop t] with N hN
    exact Or.inl (caseOne_extinct_basis M hM x i N (hdead N hN))
  · let risk : ℕ → ℝ := fun k =>
      wordRisk M
        (Matrix.vecMul (caseOneBasis i)
          (wordMatrixList M (prefixList x k)))
    let good : ℕ → Prop := fun t =>
      (supportSelector M).run {i} (prefixList x t) = F ∧
        (∀ j : Fin h.length, x (t + j.val) = h.get j)
    have hnonneg (k : ℕ) : 0 ≤ risk k :=
      caseOne_basisRisk_nonneg hq M hM hsf x i k
    have hgood (t : ℕ) (ht : good t) :
        δ ≤ risk (t + h.length) :=
      caseOne_positive_completed_window M hM F h δ hrisk
        x i t ht.1 ht.2
    have hfrequency :
        Tendsto
          (fun K : ℕ =>
            (∑ t ∈ Finset.range K,
              if good t then (1 : ℝ) else 0) / (K : ℝ))
          atTop (𝓝 ρ) := by
      simpa only [good] using hfreq
    have hrate : α < δ * ρ :=
      lt_of_lt_of_le hα
        (mul_le_mul_of_nonneg_left hρbound hδ.le)
    have hev :=
      caseOne_eventualRisk_of_windowFrequency
        risk good h.length δ ρ α hδ hrate
        hnonneg hgood (by convert hfrequency)
    filter_upwards [hev] with N hN
    right
    rw [caseOne_risk_prefix_sum M x i N]
    exact hN

private theorem caseOne_prefix_measurable {q N : ℕ}
    (P : (Fin N → Fin q) → Prop) :
    MeasurableSet {x : ℕ → Fin q | P (fun k : Fin N => x k)} := by
  have hprefix :
      Measurable
        (fun x : ℕ → Fin q => fun k : Fin N => x k) :=
    measurable_pi_lambda _ (fun k => measurable_pi_apply (k : ℕ))
  have hP : MeasurableSet {z : Fin N → Fin q | P z} :=
    (Set.toFinite _).measurableSet
  exact hprefix hP

private theorem caseOne_ae_risk_to_finiteWord {q m : ℕ}
    (hq : 0 < q)
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (α : ℝ)
    (hAE :
      ∀ᵐ x ∂(LetterDistribution.uniform q hq).bernoulli,
        ∀ i : Fin m,
          ∀ᶠ N : ℕ in atTop,
            (wordMatrix M (fun k : Fin N => x k)) i = 0 ∨
              α * (N : ℝ) ≤
                riskCompensator M (caseOneBasis i) (prefixList x N))
    (η : ℝ) (hη : 0 < η) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      1 - η ≤ wordProb N
        (fun z : Fin N → Fin q =>
          ∀ i : Fin m,
            (wordMatrix M z) i = 0 ∨
              α * (N : ℝ) ≤
                riskCompensator M (caseOneBasis i) (List.ofFn z)) := by
  let P : (N : ℕ) → (Fin N → Fin q) → Prop := fun N z =>
    ∀ i : Fin m,
      (wordMatrix M z) i = 0 ∨
        α * (N : ℝ) ≤
          riskCompensator M (caseOneBasis i) (List.ofFn z)
  let s : ℕ → Set (ℕ → Fin q) := fun N =>
    {x | P N (fun k : Fin N => x k)}
  have hs (N : ℕ) : MeasurableSet (s N) := by
    change MeasurableSet
      {x : ℕ → Fin q | P N (fun k : Fin N => x k)}
    exact caseOne_prefix_measurable (P N)
  have hAE' :
      ∀ᵐ x ∂(LetterDistribution.uniform q hq).bernoulli,
        ∀ᶠ N : ℕ in atTop, x ∈ s N := by
    filter_upwards [hAE] with x hx
    have hevent :
        ∀ᶠ N : ℕ in atTop, ∀ i : Fin m,
          (wordMatrix M (fun k : Fin N => x k)) i = 0 ∨
            α * (N : ℝ) ≤
              riskCompensator M (caseOneBasis i) (prefixList x N) := by
      exact Filter.eventually_all.mpr hx
    filter_upwards [hevent] with N hN
    change P N (fun k : Fin N => x k)
    simpa only [P, prefixList] using hN
  obtain ⟨N₀, hN₀⟩ :=
    caseTwo_aeEventually_highProbability
      (LetterDistribution.uniform q hq).bernoulli
      s hs hAE' η hη
  refine ⟨N₀, ?_⟩
  intro N hN
  have hprefix :
      (LetterDistribution.uniform q hq).bernoulli (s N) =
        ENNReal.ofReal (wordProb N (P N)) := by
    change
      (LetterDistribution.uniform q hq).bernoulli
        {x : ℕ → Fin q | P N (fun k : Fin N => x k)} = _
    exact caseTwo_uniformPrefix_measure hq N (P N)
  have hnonneg : 0 ≤ wordProb N (P N) := by
    classical
    unfold wordProb
    exact div_nonneg (Nat.cast_nonneg _)
      (pow_nonneg (Nat.cast_nonneg q) N)
  change 1 - η ≤ wordProb N (P N)
  calc
    1 - η ≤
        ((LetterDistribution.uniform q hq).bernoulli (s N)).toReal :=
      hN₀ N hN
    _ = (ENNReal.ofReal (wordProb N (P N))).toReal := by
      rw [hprefix]
    _ = wordProb N (P N) := ENNReal.toReal_ofReal hnonneg

/-- The finite-word form of Case 1, Claim 1, uniformly over all
basis rows, follows from one universal risk word. An almost-sure
eventual statement is transferred at every sufficiently large
fixed length using uniform Bernoulli cylinder measure.
Bienvenu–Cifuentes–Gimbert (2026), Proposition 29, Case 1, Claim 1. -/
theorem caseOne_claimOne_finiteWord_of_universalRisk {q m : ℕ}
    (hq : 0 < q)
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (hM : ∀ a i j, 0 ≤ M a i j)
    (hsf : SuperfairRows M)
    (F : Finset (Fin m))
    (hreturn : ∀ (i : Fin m) (E : Finset (Fin m)),
      (supportSelector M).Reaches {i} E →
      (supportSelector M).ClosedState E →
      E ≠ ∅ → (supportSelector M).Reaches E F)
    (h : List (Fin q)) (δ : ℝ) (hδ : 0 < δ)
    (hrisk : ∀ u : Fin m → ℝ, HasPosSupport F u →
      δ ≤ wordRisk M (Matrix.vecMul u (wordMatrixList M h))) :
    ∃ ρ₀ : ℝ, 0 < ρ₀ ∧
      ∀ α η : ℝ, α < δ * ρ₀ → 0 < η →
        ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
          1 - η ≤ wordProb N
            (fun z : Fin N → Fin q =>
              ∀ i : Fin m,
                (wordMatrix M z) i = 0 ∨
                  α * (N : ℝ) ≤
                    riskCompensator M (caseOneBasis i) (List.ofFn z)) := by
  obtain ⟨ρ₀, hρ₀, hpath⟩ :=
    caseOne_almostSure_riskFrequency_of_universalWord
      hq M hM hsf F hreturn h δ hδ hrisk
  refine ⟨ρ₀, hρ₀, ?_⟩
  intro α η hαbound hη
  exact caseOne_ae_risk_to_finiteWord hq M α
    (hpath α hαbound) η hη

end

end Agafonov

#print axioms Agafonov.caseOne_universalRiskWord_of_projectiveNeighbourhood
#print axioms Agafonov.caseOne_almostSure_riskFrequency_of_universalWord
#print axioms Agafonov.caseOne_claimOne_finiteWord_of_universalRisk
