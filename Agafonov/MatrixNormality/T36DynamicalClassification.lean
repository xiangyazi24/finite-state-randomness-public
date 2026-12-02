import Agafonov.MatrixNormality.T36CaseClassification
import Agafonov.MatrixNormality.T36PseudoMixerEigenrowRate
import Agafonov.MatrixNormality.CaseZeroProbability
import Agafonov.MatrixNormality.CaseOneConclusion
import Agafonov.MatrixNormality.CaseOneSurvivingRow
import Agafonov.MatrixNormality.CaseTwoPositiveLimit
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Topology.Order.OrderClosed

/-!
# Theorem 36: dynamical classification along normal inputs

This module assembles Propositions 28, 29, and 30 of
Bienvenu, Cifuentes, and Gimbert, arXiv:2604.12457v1.
The finite Case 0/1/2 sentences are equivalent, for each normal
input, to eventual matrix extinction, a surviving trajectory with
mass tending to zero, and a trajectory with positive limiting mass.
The uniform exponential and nonextinct-row conclusions are retained.
-/

namespace Agafonov

open Filter Topology
open scoped BigOperators

private theorem t36_caseZero_of_zero_word {q m : ℕ}
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (hM : ∀ a i j, 0 ≤ M a i j)
    (w : List (Fin q))
    (hw : wordMatrixList M w = 0) :
    CaseZero M := by
  intro _i E _hReach hClosed
  have hKill : (supportSelector M).run E w = ∅ := by
    rw [supportSelector_run M hM E w]
    simp [hw]
  obtain ⟨u, hu⟩ := hClosed ∅ ⟨w, hKill⟩
  have hEmpty : (supportSelector M).run ∅ u = ∅ := by
    rw [supportSelector_run M hM ∅ u]
    simp
  rw [hEmpty] at hu
  exact hu.symm

private theorem t36_caseZero_eventually_matrix_zero {q m : ℕ}
    (I : T36InputCode q m) (X : ℕ → Fin q) (hX : IsNormal X)
    (hZero : T36CaseZeroSentence I) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      wordMatrixList (decodeAlgebraicMatrixFamily I.entries.entries)
        (prefixList X n) = 0 := by
  let M := decodeAlgebraicMatrixFamily I.entries.entries
  have hspec := t36_input_nonneg_superfair I
  have hCaseZero : CaseZero M := (t36_caseZero_sentence_iff I).mp hZero
  obtain ⟨w, hw⟩ := caseZero_killing_word M hspec.1 hCaseZero
  obtain ⟨k, hk⟩ := hX.block_occurs w
  let N : ℕ := k + w.length
  have hPrefix : prefixList X N = prefixList X k ++ w := by
    dsimp [N]
    rw [prefix_add, hk]
  have hAtN : wordMatrixList M (prefixList X N) = 0 := by
    rw [hPrefix, wordMatrixList_append, hw]
    simp
  refine ⟨N, ?_⟩
  intro n hn
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [prefix_add, wordMatrixList_append, hAtN]
  simp

/-- Case 0 of Theorem 36 is exactly eventual zero of the prefix
matrix along each normal input (Proposition 28). -/
theorem t36_caseZeroSentence_iff_normal_extinction {q m : ℕ}
    (I : T36InputCode q m) (X : ℕ → Fin q) (hX : IsNormal X) :
    T36CaseZeroSentence I ↔
      ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
        wordMatrixList (decodeAlgebraicMatrixFamily I.entries.entries)
          (prefixList X n) = 0 := by
  constructor
  · exact t36_caseZero_eventually_matrix_zero I X hX
  · rintro ⟨N, hN⟩
    apply (t36_caseZero_sentence_iff I).2
    apply t36_caseZero_of_zero_word
      (decodeAlgebraicMatrixFamily I.entries.entries)
      (t36_input_nonneg_superfair I).1
        (prefixList X N)
    exact hN N le_rfl

private theorem t36_caseOne_uniform_parameters {q m : ℕ}
    (I : T36InputCode q m) (hOne : T36CaseOneSentence I) :
    ∃ α : ℝ, 0 < α ∧
      ∀ η : ℝ, 0 < η →
        ∃ N : ℕ, 0 < N ∧
          1 - η ≤ wordProb N
            (fun z : Fin N → Fin q =>
              ∀ v : Fin m → ℝ, NonnegRow v →
                RowMass (Matrix.vecMul v
                  (wordMatrix (decodeAlgebraicMatrixFamily I.entries.entries) z)) ≤
                  Real.exp (-(α / 2) * (N : ℝ)) * RowMass v) := by
  let M := decodeAlgebraicMatrixFamily I.entries.entries
  rcases hOne with ⟨F, w, hF, _hw, hPseudo, hAt⟩
  rcases hAt with ⟨x, ρ, hEigen, hx, hPolynomial⟩
  have hspec := t36_input_nonneg_superfair I
  obtain ⟨c, τ, _hc, hτpos, hτlt, hRate⟩ :=
    t36_eigenrow_geometric_rate M hspec.1 F hF.1 w.1 hPseudo x ρ hEigen
  have hGeo :
      ∃ c τ : ℝ, 0 < τ ∧ τ < 1 ∧
        ∀ u : Fin m → ℝ, HasPosSupport F u →
          ∀ k : ℕ, 1 ≤ k →
            HilbertDist F
              (Matrix.vecMul u ((wordMatrixList M w.1) ^ k)) x ≤
                c * τ ^ k :=
    ⟨c, τ, hτpos, hτlt, hRate⟩
  have hRisk : CaseOneRiskCondition M x :=
    (caseOnePolynomialConditions_iff_positiveRisk
      I.alphabet_pos M hspec.1 hspec.2 x hx).2 hPolynomial
  obtain ⟨z, hz⟩ := hRisk
  obtain ⟨α, hα, hClaim⟩ :=
    caseOne_claimFour I.alphabet_pos M hspec.1 hspec.2
      F hF.1 w.1 hPseudo x hEigen.1 hGeo z hz
      hF.2.2.2.2.1
  refine ⟨α, hα, ?_⟩
  intro η hη
  obtain ⟨N₀, hN₀⟩ := hClaim η hη
  let N := max N₀ 1
  refine ⟨N, lt_of_lt_of_le (by norm_num) (le_max_right N₀ 1), ?_⟩
  exact hN₀ N (le_max_left N₀ 1)

/-- The exponential envelope in Propositions 29 and 30 tends to zero. -/
private theorem t36_exp_decay_tendsto_zero {c C : ℝ} (hc : 0 < c) :
    Tendsto (fun n : ℕ => C * Real.exp (-c * (n : ℝ)))
      atTop (𝓝 0) := by
  have hArg : Tendsto (fun n : ℕ => -c * (n : ℝ)) atTop atBot := by
    apply tendsto_atTop_atBot.2
    intro b
    obtain ⟨N, hN⟩ := exists_nat_gt (-b / c)
    refine ⟨N, ?_⟩
    intro n hn
    have hNr : -b / c < (N : ℝ) := by exact_mod_cast hN
    have hnr : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hlt : -b / c < (n : ℝ) := lt_of_lt_of_le hNr hnr
    have hmul : -b < (n : ℝ) * c := (div_lt_iff₀ hc).mp hlt
    have hfinal : -c * (n : ℝ) < b := by nlinarith
    exact hfinal.le
  have hExp : Tendsto (fun n : ℕ => Real.exp (-c * (n : ℝ)))
      atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp hArg
  simpa only [mul_zero] using
    (tendsto_const_nhds.mul hExp :
      Tendsto (fun n : ℕ => C * Real.exp (-c * (n : ℝ)))
        atTop (𝓝 (C * 0)))

private theorem t36_mass_tendsto_zero_of_exp_bound {q m : ℕ}
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (hM : ∀ a i j, 0 ≤ M a i j)
    (X : ℕ → Fin q)
    (v : Fin m → ℝ) (hv : NonnegRow v)
    (c C : ℝ) (hc : 0 < c)
    (hBound : ∀ n : ℕ,
      RowMass (Matrix.vecMul v (wordMatrixList M (prefixList X n))) ≤
        C * Real.exp (-c * (n : ℝ))) :
    Tendsto
      (fun n : ℕ =>
        RowMass (Matrix.vecMul v (wordMatrixList M (prefixList X n))))
      atTop (𝓝 0) := by
  have hLower (n : ℕ) :
      0 ≤ RowMass (Matrix.vecMul v (wordMatrixList M (prefixList X n))) := by
    change 0 ≤ ∑ j : Fin m,
      Matrix.vecMul v (wordMatrixList M (prefixList X n)) j
    apply Finset.sum_nonneg
    intro j hj
    change 0 ≤ ∑ i : Fin m, v i * wordMatrixList M
      (prefixList X n) i j
    apply Finset.sum_nonneg
    intro i hi
    exact mul_nonneg (hv i)
      (wordMatrixList_nonneg M hM (prefixList X n) i j)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds (t36_exp_decay_tendsto_zero hc)
    (Filter.Eventually.of_forall hLower)
    (Filter.Eventually.of_forall hBound)

private theorem t36_caseOne_row_mass_tendsto_zero {q m : ℕ}
    (I : T36InputCode q m) (hOne : T36CaseOneSentence I)
    (X : ℕ → Fin q) (hX : IsNormal X)
    (v : Fin m → ℝ) (hv : NonnegRow v) :
    Tendsto
      (fun n : ℕ =>
        RowMass (Matrix.vecMul v
          (wordMatrixList (decodeAlgebraicMatrixFamily I.entries.entries)
            (prefixList X n))))
      atTop (𝓝 0) := by
  let M := decodeAlgebraicMatrixFamily I.entries.entries
  obtain ⟨α, hα, hGood⟩ := t36_caseOne_uniform_parameters I hOne
  have hspec := t36_input_nonneg_superfair I
  have hsuperfair : ∀ u : Fin m → ℝ, (∀ i, 0 ≤ u i) →
      ∑ a : Fin q, ∑ j, Matrix.vecMul u (M a) j ≤
        (q : ℝ) * ∑ j, u j := by
    intro u hu
    simpa only [RowMass] using hspec.2 u hu
  rcases caseOne_normal_decay I.alphabet_pos M hspec.1 hsuperfair
      α hα hGood X hX v hv with hZero | hDecay
  · obtain ⟨N, hN⟩ := hZero
    apply tendsto_const_nhds.congr'
    filter_upwards [Filter.eventually_atTop.2 ⟨N, hN⟩] with n hn
    rw [hn]
    simp [RowMass]
  · rcases hDecay with ⟨_hPositive, C, _hC, hBound⟩
    apply t36_mass_tendsto_zero_of_exp_bound M hspec.1 X v hv
      (α / 4) C (by linarith)
    intro n
    simpa only [RowMass] using hBound n

/-- The Case 1 normal-input conclusion of Proposition 29: one exponent
works for every normal input and every nonnegative initial row. -/
theorem t36_caseOne_normal_decay {q m : ℕ}
    (I : T36InputCode q m) (hOne : T36CaseOneSentence I) :
    ∃ α : ℝ, 0 < α ∧
      ∀ X : ℕ → Fin q, IsNormal X →
      ∀ v : Fin m → ℝ, (∀ i, 0 ≤ v i) →
        (∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
          Matrix.vecMul v
            (wordMatrixList (decodeAlgebraicMatrixFamily I.entries.entries)
              (prefixList X n)) = 0) ∨
        ((∀ n : ℕ, 0 < ∑ j,
          Matrix.vecMul v
            (wordMatrixList (decodeAlgebraicMatrixFamily I.entries.entries)
              (prefixList X n)) j) ∧
          ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
            ∑ j, Matrix.vecMul v
              (wordMatrixList (decodeAlgebraicMatrixFamily I.entries.entries)
                (prefixList X n)) j ≤
              C * Real.exp (-(α / 4) * (n : ℝ))) := by
  let M := decodeAlgebraicMatrixFamily I.entries.entries
  obtain ⟨α, hα, hGood⟩ := t36_caseOne_uniform_parameters I hOne
  have hspec := t36_input_nonneg_superfair I
  have hsuperfair : ∀ u : Fin m → ℝ, (∀ i, 0 ≤ u i) →
      ∑ a : Fin q, ∑ j, Matrix.vecMul u (M a) j ≤
        (q : ℝ) * ∑ j, u j := by
    intro u hu
    simpa only [RowMass] using hspec.2 u hu
  refine ⟨α, hα, ?_⟩
  intro X hX v hv
  exact caseOne_normal_decay I.alphabet_pos M hspec.1 hsuperfair
    α hα hGood X hX v hv

/-- Proposition 29's surviving row, with the same family-wide
exponent as the all-row conclusion. -/
theorem t36_caseOne_exists_surviving_decaying_row {q m : ℕ}
    (I : T36InputCode q m) (hOne : T36CaseOneSentence I) :
    ∃ α : ℝ, 0 < α ∧
      ∃ vF : Fin m → ℝ, (∀ i, 0 ≤ vF i) ∧
        (∀ w : List (Fin q), 0 < ∑ j,
          Matrix.vecMul vF
            (wordMatrixList (decodeAlgebraicMatrixFamily I.entries.entries) w) j) ∧
        ∀ X : ℕ → Fin q, IsNormal X →
          ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
            ∑ j, Matrix.vecMul vF
              (wordMatrixList (decodeAlgebraicMatrixFamily I.entries.entries)
                (prefixList X n)) j ≤
              C * Real.exp (-(α / 4) * (n : ℝ)) := by
  let M := decodeAlgebraicMatrixFamily I.entries.entries
  rcases id hOne with ⟨F, _w, hF, _hw, _hPseudo, _hAt⟩
  obtain ⟨α, hα, hGood⟩ := t36_caseOne_uniform_parameters I hOne
  have hspec := t36_input_nonneg_superfair I
  have hsuperfair : ∀ u : Fin m → ℝ, (∀ i, 0 ≤ u i) →
      ∑ a : Fin q, ∑ j, Matrix.vecMul u (M a) j ≤
        (q : ℝ) * ∑ j, u j := by
    intro u hu
    simpa only [RowMass] using hspec.2 u hu
  obtain ⟨vF, hvF, hSurv, hDecay⟩ :=
    caseOne_exists_surviving_decaying_row I.alphabet_pos M hspec.1
      hsuperfair α hα hGood F hF.1 hF.2.1
  exact ⟨α, hα, vF, hvF, hSurv, hDecay⟩

/-- The Case 2 positive-limit theorem of Proposition 30, preserving
the full nonextinct-row conclusion of the compiled result. -/
theorem t36_caseTwo_positive_limit_of_nonextinct {q m : ℕ}
    (I : T36InputCode q m) (hTwo : T36CaseTwoSentence I)
    (X : ℕ → Fin q) (hX : IsNormal X)
    (v : Fin m → ℝ) (hv : NonnegRow v)
    (hnotEventuallyZero :
      ¬ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
        Matrix.vecMul v
          (wordMatrixList (decodeAlgebraicMatrixFamily I.entries.entries)
            (prefixList X n)) = 0) :
    ∃ ℓ C β : ℝ,
      0 < ℓ ∧ 0 ≤ C ∧ 0 < β ∧
      Tendsto
        (fun n : ℕ =>
          RowMass (Matrix.vecMul v
            (wordMatrixList (decodeAlgebraicMatrixFamily I.entries.entries)
              (prefixList X n))))
        atTop (𝓝 ℓ) ∧
      ∀ n : ℕ,
        |RowMass (Matrix.vecMul v
            (wordMatrixList (decodeAlgebraicMatrixFamily I.entries.entries)
              (prefixList X n))) - ℓ| ≤
          C * Real.exp (-β * (n : ℝ)) := by
  let M := decodeAlgebraicMatrixFamily I.entries.entries
  rcases hTwo with ⟨F, _w, hF, _hw, _hPseudo, hAt⟩
  rcases hAt with ⟨x, ρ, hEigen, hx, hPolynomial⟩
  have hspec := t36_input_nonneg_superfair I
  have hRisk : CaseTwoRiskCondition M x :=
    (caseTwoPolynomialConditions_iff_riskZero
      I.alphabet_pos M hspec.1 hspec.2 x hx).2 hPolynomial
  exact caseTwo_positive_limit_of_nonextinct I.alphabet_pos M hspec.1
    hspec.2 F hF.2.2.2.2.1 x hEigen.1 hEigen.2.1 hRisk
    X hX v hv hnotEventuallyZero

/-- Case 1's finite sentence is equivalent to a surviving normal-input
trajectory whose total mass tends to zero (Proposition 29). -/
theorem t36_caseOneSentence_iff_normal_trajectory {q m : ℕ}
    (I : T36InputCode q m) (X : ℕ → Fin q) (hX : IsNormal X) :
    T36CaseOneSentence I ↔
      ∃ v : Fin m → ℝ, NonnegRow v ∧
        (∀ n : ℕ, 0 < RowMass
          (Matrix.vecMul v
            (wordMatrixList (decodeAlgebraicMatrixFamily I.entries.entries)
              (prefixList X n)))) ∧
        Tendsto
          (fun n : ℕ =>
            RowMass (Matrix.vecMul v
              (wordMatrixList (decodeAlgebraicMatrixFamily I.entries.entries)
                (prefixList X n))))
          atTop (𝓝 0) := by
  constructor
  · intro hOne
    let M := decodeAlgebraicMatrixFamily I.entries.entries
    rcases id hOne with ⟨F, _w, hF, _hw, _hPseudo, _hAt⟩
    obtain ⟨α, hα, hGood⟩ := t36_caseOne_uniform_parameters I hOne
    obtain ⟨v, hv, hSurv, hDecay⟩ :=
      caseOne_exists_surviving_decaying_row I.alphabet_pos M
        (t36_input_nonneg_superfair I).1
        (fun u hu => by
          simpa only [RowMass] using
            (t36_input_nonneg_superfair I).2 u hu)
        α hα hGood F hF.1 hF.2.1
    refine ⟨v, hv, ?_, ?_⟩
    · intro n
      simpa only [RowMass] using hSurv (prefixList X n)
    · obtain ⟨C, hC, hBound⟩ := hDecay X hX
      apply t36_mass_tendsto_zero_of_exp_bound M
        (t36_input_nonneg_superfair I).1 X v hv
        (α / 4) C (by linarith)
      intro n
      simpa only [RowMass] using hBound n
  · rintro ⟨v, hv, hPositive, hTendsto⟩
    let M := decodeAlgebraicMatrixFamily I.entries.entries
    have hNotZero : ¬ T36CaseZeroSentence I := by
      intro hZero
      obtain ⟨N, hN⟩ :=
        t36_caseZero_eventually_matrix_zero I X hX hZero
      have hMassZero : RowMass
          (Matrix.vecMul v (wordMatrixList M (prefixList X N))) = 0 := by
        rw [hN N le_rfl]
        simp [RowMass]
      exact (ne_of_gt (hPositive N)) hMassZero
    have hNotTwo : ¬ T36CaseTwoSentence I := by
      intro hTwo
      have hnotEventuallyZero :
          ¬ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
            Matrix.vecMul v (wordMatrixList M (prefixList X n)) = 0 := by
        rintro ⟨N, hN⟩
        have hMassZero : RowMass
            (Matrix.vecMul v (wordMatrixList M (prefixList X N))) = 0 := by
          rw [hN N le_rfl]
          simp [RowMass]
        exact (ne_of_gt (hPositive N)) hMassZero
      obtain ⟨ℓ, C, β, hℓ, _hC, _hβ, hLimit, _hBound⟩ :=
        t36_caseTwo_positive_limit_of_nonextinct I hTwo X hX
          v hv hnotEventuallyZero
      exact (ne_of_gt hℓ) (tendsto_nhds_unique hLimit hTendsto)
    rcases t36_cases_exhaustive I with hZero | hOne | hTwo
    · exact (hNotZero hZero).elim
    · exact hOne
    · exact (hNotTwo hTwo).elim

/-- Case 2's finite sentence is equivalent to a nonnegative normal-input
trajectory with strictly positive limiting mass (Proposition 30). -/
theorem t36_caseTwoSentence_iff_positive_limit {q m : ℕ}
    (I : T36InputCode q m) (X : ℕ → Fin q) (hX : IsNormal X) :
    T36CaseTwoSentence I ↔
      ∃ v : Fin m → ℝ, NonnegRow v ∧
        ∃ ℓ : ℝ, 0 < ℓ ∧
          Tendsto
            (fun n : ℕ =>
              RowMass (Matrix.vecMul v
                (wordMatrixList (decodeAlgebraicMatrixFamily I.entries.entries)
                  (prefixList X n))))
            atTop (𝓝 ℓ) := by
  constructor
  · intro hTwo
    let M := decodeAlgebraicMatrixFamily I.entries.entries
    rcases hTwo with ⟨F, _w, _hF, _hw, _hPseudo, hAt⟩
    rcases hAt with ⟨x, ρ, hEigen, hx, hPolynomial⟩
    have hspec := t36_input_nonneg_superfair I
    have hRisk : CaseTwoRiskCondition M x :=
      (caseTwoPolynomialConditions_iff_riskZero
        I.alphabet_pos M hspec.1 hspec.2 x hx).2 hPolynomial
    have hImmortal := caseTwo_riskZero_immortal I.alphabet_pos M
      hspec.1 hspec.2 F x hEigen.1 hEigen.2.1 hRisk
    have hMass (n : ℕ) :
        RowMass (Matrix.vecMul x
          (wordMatrixList M (prefixList X n))) = 1 :=
      hImmortal.2.1 (prefixList X n)
    have hLimit :
        Tendsto
          (fun n : ℕ =>
            RowMass (Matrix.vecMul x
              (wordMatrixList M (prefixList X n))))
          atTop (𝓝 1) := by
      convert (tendsto_const_nhds :
        Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1)) using 1
      funext n
      exact hMass n
    exact ⟨x, hx, 1, by norm_num, hLimit⟩
  · rintro ⟨v, hv, ℓ, hℓ, hLimit⟩
    let M := decodeAlgebraicMatrixFamily I.entries.entries
    have hNotZero : ¬ T36CaseZeroSentence I := by
      intro hZero
      obtain ⟨N, hN⟩ :=
        t36_caseZero_eventually_matrix_zero I X hX hZero
      have hZeroLimit : Tendsto
          (fun n : ℕ =>
            RowMass (Matrix.vecMul v (wordMatrixList M (prefixList X n))))
          atTop (𝓝 0) := by
        apply tendsto_const_nhds.congr'
        filter_upwards [Filter.eventually_atTop.2 ⟨N, fun n hn => hN n hn⟩]
          with n hn
        rw [hn]
        simp [RowMass]
      exact (ne_of_gt hℓ) (tendsto_nhds_unique hLimit hZeroLimit)
    have hNotOne : ¬ T36CaseOneSentence I := by
      intro hOne
      have hZeroLimit :=
        t36_caseOne_row_mass_tendsto_zero I hOne X hX v hv
      exact (ne_of_gt hℓ) (tendsto_nhds_unique hLimit hZeroLimit)
    rcases t36_cases_exhaustive I with hZero | hOne | hTwo
    · exact (hNotZero hZero).elim
    · exact (hNotOne hOne).elim
    · exact hTwo

/-- The complete normal-input bridge for Theorem 36, with the three
dynamical alternatives of Propositions 28, 29, and 30. -/
theorem t36_cases_iff_normal_trajectories {q m : ℕ}
    (I : T36InputCode q m) (X : ℕ → Fin q) (hX : IsNormal X) :
    let M := decodeAlgebraicMatrixFamily I.entries.entries
    let R := fun (v : Fin m → ℝ) (n : ℕ) =>
      Matrix.vecMul v (wordMatrixList M (prefixList X n))
    (T36CaseZeroSentence I ↔
      ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
        wordMatrixList M (prefixList X n) = 0) ∧
    (T36CaseOneSentence I ↔
      ∃ v : Fin m → ℝ, NonnegRow v ∧
        (∀ n : ℕ, 0 < RowMass (R v n)) ∧
        Tendsto (fun n : ℕ => RowMass (R v n)) atTop (𝓝 0)) ∧
    (T36CaseTwoSentence I ↔
      ∃ v : Fin m → ℝ, NonnegRow v ∧
        ∃ ℓ : ℝ, 0 < ℓ ∧
          Tendsto (fun n : ℕ => RowMass (R v n)) atTop (𝓝 ℓ)) := by
  dsimp only
  exact ⟨t36_caseZeroSentence_iff_normal_extinction I X hX,
    ⟨t36_caseOneSentence_iff_normal_trajectory I X hX,
      t36_caseTwoSentence_iff_positive_limit I X hX⟩⟩

end Agafonov

#print axioms Agafonov.t36_caseZeroSentence_iff_normal_extinction
#print axioms Agafonov.t36_caseOne_normal_decay
#print axioms Agafonov.t36_caseOne_exists_surviving_decaying_row
#print axioms Agafonov.t36_caseTwo_positive_limit_of_nonextinct
#print axioms Agafonov.t36_caseOneSentence_iff_normal_trajectory
#print axioms Agafonov.t36_caseTwoSentence_iff_positive_limit
#print axioms Agafonov.t36_cases_iff_normal_trajectories
