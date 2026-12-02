import Agafonov.MatrixNormality.T36FiniteDecisionSpec
import Agafonov.MatrixNormality.T36PseudoMixerEigenrowRate
import Agafonov.MatrixNormality.T36RowRiskComplement
import Agafonov.MatrixNormality.CaseTwoPositiveLimit
import Agafonov.MatrixNormality.LiveHilbertContinuity
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Order.OrderClosed

/-!
# Theorem 36: independence of the selected positive eigenrow

For a nonnegative superfair family, two certified bottom supports may have
different pseudo-mixing words and different attracting eigenrows. The finite
zero-defect test nevertheless agrees for these eigenrows. A stable unit row
is transported between the supports; projective contraction and continuity
of live capital then place the second eigenrow in the stable cone.

This is the independent-choice assertion of Bienvenu--Cifuentes--Gimbert,
Theorem 36 (2026), using Proposition 30 and Proposition 32(d).
-/

namespace Agafonov

open Filter Topology
open scoped BigOperators

/-- Positive support implies coordinatewise nonnegativity. -/
private theorem t36Witness_nonnegative {m : ℕ}
    (E : Finset (Fin m)) (x : Fin m → ℝ)
    (hx : HasPosSupport E x) : NonnegRow x := by
  intro i
  by_cases hi : i ∈ E
  · exact (hx.1 i hi).le
  · exact le_of_eq (hx.2 i hi).symm

/-- A stable row preserves its mass after any list word. -/
private theorem t36Witness_stable_list_mass {q m : ℕ}
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (s : Fin m → ℝ) (hs : StableRow M s)
    (w : List (Fin q)) :
    RowMass (Matrix.vecMul s (wordMatrixList M w)) = RowMass s := by
  simpa only [wordMatrix_eq_wordMatrixList, List.ofFn_get] using
    (hs.2 w.length w.get)

/-- The non-betting cone is invariant under a nonnegative list-word matrix. -/
private theorem t36Witness_stable_list_action {q m : ℕ}
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (hM : ∀ a i j, 0 ≤ M a i j)
    (s : Fin m → ℝ) (hs : StableRow M s)
    (w : List (Fin q)) :
    StableRow M (Matrix.vecMul s (wordMatrixList M w)) := by
  have hnonneg : NonnegRow (Matrix.vecMul s (wordMatrixList M w)) := by
    intro j
    change 0 ≤ ∑ i : Fin m, s i * wordMatrixList M w i j
    exact Finset.sum_nonneg (fun i _ =>
      mul_nonneg (hs.1 i) (wordMatrixList_nonneg M hM w i j))
  refine ⟨hnonneg, ?_⟩
  intro N z
  have hproduct :
      wordMatrixList M (w ++ List.ofFn z) =
        wordMatrixList M w * wordMatrix M z := by
    calc
      wordMatrixList M (w ++ List.ofFn z) =
          wordMatrixList M w * wordMatrixList M (List.ofFn z) := by
        simp only [wordMatrixList, List.map_append, List.prod_append]
      _ = wordMatrixList M w * wordMatrix M z := by
        rw [wordMatrix_eq_wordMatrixList]
  calc
    RowMass (Matrix.vecMul
        (Matrix.vecMul s (wordMatrixList M w)) (wordMatrix M z)) =
        RowMass (Matrix.vecMul s (wordMatrixList M (w ++ List.ofFn z))) := by
      rw [hproduct, Matrix.vecMul_vecMul]
    _ = RowMass s :=
      t36Witness_stable_list_mass M s hs (w ++ List.ofFn z)
    _ = RowMass (Matrix.vecMul s (wordMatrixList M w)) :=
      (t36Witness_stable_list_mass M s hs w).symm

/-- Every stable row satisfies the finite zero-defect test in Theorem 36. -/
private theorem t36Witness_stable_caseTwo {q m : ℕ}
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (y : Fin m → ℝ) (hy : StableRow M y) :
    CaseTwoPolynomialConditions M y := by
  intro w a
  rw [t36DefectPolynomialValue_eq_massDifference]
  have hproduct :
      wordMatrixList M (w.1 ++ [a]) =
        wordMatrixList M w.1 * M a := by
    simp [wordMatrixList]
  have htail :
      RowMass
        (Matrix.vecMul (Matrix.vecMul y (wordMatrixList M w.1)) (M a)) =
        RowMass y := by
    have hfull :=
      t36Witness_stable_list_mass M y hy (w.1 ++ [a])
    rw [hproduct, ← Matrix.vecMul_vecMul] at hfull
    exact hfull
  rw [t36Witness_stable_list_mass M y hy w.1, htail, sub_self]

/-- One-way stable-cone transfer for Theorem 36.

A positive unit row on one certified support that satisfies the finite
Case 2 test forces the independently selected pseudo-mixing eigenrow
on a second certified support to satisfy that test. The starting row
need not itself be an eigenrow. -/
theorem t36_caseTwoPolynomial_transfer {q m : ℕ}
    (hq : 0 < q)
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (hM : ∀ a i j, 0 ≤ M a i j)
    (hsf : SuperfairRows M)
    (F G : Finset (Fin m))
    (hF : T36BottomComponentCertificate M F)
    (hG : T36BottomComponentCertificate M G)
    (x : Fin m → ℝ)
    (hxSupport : HasPosSupport F x)
    (hxUnit : RowMass x = 1)
    (v : List (Fin q)) (hv : ListPseudoMixes M G v)
    (y : Fin m → ℝ) (σ : ℝ)
    (hy : PseudoMixerEigenrowPolynomialConditions M G v y σ)
    (hxTwo : CaseTwoPolynomialConditions M x) :
    CaseTwoPolynomialConditions M y := by
  classical
  rcases hF with ⟨hFnonempty, hFclosed, _, hFsingle, _, _⟩
  rcases hG with ⟨hGnonempty, _, _, _, hGreturn, _⟩
  have hFne : F ≠ ∅ := hFnonempty.ne_empty
  obtain ⟨i, _⟩ := hFnonempty
  obtain ⟨w, hw⟩ := hFsingle i
  have hSingleton :
      (supportSelector M).Reaches ({i} : Finset (Fin m)) F :=
    ⟨w.1, hw⟩
  have hFG : (supportSelector M).Reaches F G :=
    hGreturn i F hSingleton hFclosed hFne
  obtain ⟨p, hp⟩ := hFG
  have hxNonneg : NonnegRow x :=
    t36Witness_nonnegative F x hxSupport
  have hxRisk : CaseTwoRiskCondition M x :=
    (caseTwoPolynomialConditions_iff_riskZero
      hq M hM hsf x hxNonneg).2 hxTwo
  let s : Fin m → ℝ := Matrix.vecMul x (wordMatrixList M p)
  obtain ⟨hsSupport, hsStable, hsUnit⟩ :=
    caseTwo_transport_stable_reference_row
      hq M hM hsf F G x hxSupport hxUnit hxRisk p hp

  let V : Matrix (Fin m) (Fin m) ℝ := wordMatrixList M v
  have hVnonneg : ∀ i j, 0 ≤ V i j := by
    intro i j
    exact wordMatrixList_nonneg M hM v i j
  have hVmix : PseudoMixes V G :=
    t36_listPseudoMixes_wordMatrix M hM G v hv

  have hStableIter (k : ℕ) :
      StableRow M (Matrix.vecMul s (V ^ k)) := by
    induction k with
    | zero =>
        simpa only [pow_zero, Matrix.vecMul_one] using hsStable
    | succ k ih =>
        have hnext :=
          t36Witness_stable_list_action M hM
            (Matrix.vecMul s (V ^ k)) ih v
        simpa only [pow_succ, Matrix.vecMul_vecMul] using hnext

  have hUnitIter (k : ℕ) :
      RowMass (Matrix.vecMul s (V ^ k)) = 1 := by
    induction k with
    | zero =>
        simpa only [pow_zero, Matrix.vecMul_one] using hsUnit
    | succ k ih =>
        have hnext :=
          t36Witness_stable_list_mass M
            (Matrix.vecMul s (V ^ k)) (hStableIter k) v
        have hstep :
            RowMass (Matrix.vecMul s (V ^ (k + 1))) =
              RowMass (Matrix.vecMul s (V ^ k)) := by
          simpa only [pow_succ, Matrix.vecMul_vecMul] using hnext
        exact hstep.trans ih

  have hSupportIter (k : ℕ) :
      HasPosSupport G (Matrix.vecMul s (V ^ k)) := by
    induction k with
    | zero =>
        simpa only [pow_zero, Matrix.vecMul_one] using hsSupport
    | succ k ih =>
        have hnext :=
          pseudoMixes_vecMul_support V hVnonneg G hVmix
            (Matrix.vecMul s (V ^ k)) ih
        simpa only [pow_succ, Matrix.vecMul_vecMul] using hnext

  have hySupport : HasPosSupport G y := hy.1
  have hyUnit : RowMass y = 1 := hy.2.1
  have hyNonneg : NonnegRow y :=
    t36Witness_nonnegative G y hySupport
  have hyLiveNonneg : 0 ≤ rowLive M y :=
    rowLive_nonneg M y hyNonneg
  obtain ⟨c, τ, hc, hτpos, hτlt, hRate⟩ :=
    t36_eigenrow_geometric_rate M hM G hGnonempty
      v hv y σ hy

  have hBound (k : ℕ) (hk : 1 ≤ k) :
      rowLive M y ≤ c * τ ^ k := by
    have hDist :
        HilbertDist G (Matrix.vecMul s (V ^ k)) y ≤
          c * τ ^ k := by
      change HilbertDist G
        (Matrix.vecMul s ((wordMatrixList M v) ^ k)) y ≤
          c * τ ^ k
      exact hRate s hsSupport k hk
    have hMassEq :
        RowMass (Matrix.vecMul s (V ^ k)) = RowMass y := by
      rw [hUnitIter k, hyUnit]
    have hEps : 0 ≤ c * τ ^ k :=
      mul_nonneg hc.le (pow_nonneg hτpos.le k)
    have hLip :=
      rowLive_hilbert_lipschitz M G hGnonempty
        (Matrix.vecMul s (V ^ k)) y
        (hSupportIter k) hySupport hMassEq
        (c * τ ^ k) hEps hDist
    have hLiveIter :
        rowLive M (Matrix.vecMul s (V ^ k)) = 0 :=
      (rowLive_eq_zero_iff M _
        (hStableIter k).1).2 (hStableIter k)
    rw [hLiveIter, hUnitIter k, mul_one, zero_sub,
      abs_neg, abs_of_nonneg hyLiveNonneg] at hLip
    exact hLip

  have hPow :
      Tendsto (fun k : ℕ => τ ^ k) atTop (𝓝 (0 : ℝ)) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hτpos.le hτlt
  have hDecay :
      Tendsto (fun k : ℕ => c * τ ^ k) atTop (𝓝 (0 : ℝ)) := by
    simpa only [mul_zero] using (tendsto_const_nhds.mul hPow)
  have hEventually :
      ∀ᶠ k : ℕ in atTop, rowLive M y ≤ c * τ ^ k :=
    (eventually_ge_atTop (1 : ℕ)).mono (fun k hk => hBound k hk)
  have hLiveZero : rowLive M y = 0 :=
    le_antisymm (ge_of_tendsto hDecay hEventually) hyLiveNonneg
  have hyStable : StableRow M y :=
    (rowLive_eq_zero_iff M y hyNonneg).1 hLiveZero
  exact t36Witness_stable_caseTwo M y hyStable

/-- The Case 1 and Case 2 finite tests in Theorem 36 are independent
of the selected certified pseudo-mixing support, word, and eigenrow. -/
theorem t36_selected_eigenrow_cases_independent
    {q m : ℕ} (hq : 0 < q)
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (hM : ∀ a i j, 0 ≤ M a i j)
    (hsf : SuperfairRows M)
    (F G : Finset (Fin m))
    (hF : T36BottomComponentCertificate M F)
    (hG : T36BottomComponentCertificate M G)
    (u v : List (Fin q))
    (hu : ListPseudoMixes M F u)
    (hv : ListPseudoMixes M G v)
    (x y : Fin m → ℝ) (ρ σ : ℝ)
    (hx : PseudoMixerEigenrowPolynomialConditions M F u x ρ)
    (hy : PseudoMixerEigenrowPolynomialConditions M G v y σ) :
    (CaseTwoPolynomialConditions M x ↔
      CaseTwoPolynomialConditions M y) ∧
    (CaseOnePolynomialConditions M x ↔
      CaseOnePolynomialConditions M y) := by
  have hxSupport : HasPosSupport F x := hx.1
  have hySupport : HasPosSupport G y := hy.1
  have hxUnit : RowMass x = 1 := hx.2.1
  have hyUnit : RowMass y = 1 := hy.2.1
  have hxNonneg : NonnegRow x :=
    t36Witness_nonnegative F x hxSupport
  have hyNonneg : NonnegRow y :=
    t36Witness_nonnegative G y hySupport
  have hTwo :
      CaseTwoPolynomialConditions M x ↔
        CaseTwoPolynomialConditions M y := by
    constructor
    · intro h
      exact t36_caseTwoPolynomial_transfer
        hq M hM hsf F G hF hG
        x hxSupport hxUnit v hv y σ hy h
    · intro h
      exact t36_caseTwoPolynomial_transfer
        hq M hM hsf G F hG hF
        y hySupport hyUnit u hu x ρ hx h
  have hOneX :=
    t36_caseOnePolynomial_iff_not_caseTwoPolynomial
      hq M hM hsf x hxNonneg
  have hOneY :=
    t36_caseOnePolynomial_iff_not_caseTwoPolynomial
      hq M hM hsf y hyNonneg
  refine ⟨hTwo, ?_⟩
  rw [hOneX, hOneY]
  exact not_congr hTwo

end Agafonov

#print axioms Agafonov.t36_caseTwoPolynomial_transfer
#print axioms Agafonov.t36_selected_eigenrow_cases_independent
