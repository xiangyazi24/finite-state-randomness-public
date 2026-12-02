import Agafonov.MatrixNormality.WordRiskCompensation
import Agafonov.MatrixNormality.SupportBottomComponent
import Agafonov.MatrixNormality.StableCapitalGrowth
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open scoped BigOperators

/-!
# Case 2 of Proposition 30: zero risk and the live-capital transfer

Bienvenu, Cifuentes and Gimbert, *Characterizing normality via automata and
random matrix products*, Proposition 30, Case 2. Under superfairness, zero risk
at a nonzero row forces every letter to preserve mass; zero risk along every
reachable direction puts the fixed direction in the immortal cone (stable, mass
one and zero live capital along every word). A stable row dominated by the
observed row bounds its live capital, which is the transfer step of Claim 5.
The packed pseudo-mixing windows of Claim 5 and the Case 2 conclusion are in
a separate module.
-/

namespace Agafonov

/-- Strict equality in the clipped Jensen risk: at a nonzero
nonnegative row, zero risk under superfairness forces every letter
to preserve mass. Bienvenu–Cifuentes–Gimbert, Proposition 30,
Case 2, and Definition 18. -/
theorem caseTwo_riskZero_letter {q m : ℕ}
    (hq : 0 < q)
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (hM : ∀ a i j, 0 ≤ M a i j)
    (hsf : SuperfairRows M)
    (u : Fin m → ℝ) (hu : NonnegRow u)
    (huPos : 0 < RowMass u)
    (hrisk : wordRisk M u = 0) :
    ∀ a : Fin q, RowMass (Matrix.vecMul u (M a)) = RowMass u := by
  classical
  let U : ℝ := RowMass u
  let t : Fin q → ℝ := fun a => RowMass (Matrix.vecMul u (M a))
  have hU : 0 < U := huPos
  have hqR : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have hChildNe (a : Fin q) : t a ≠ 0 := by
    intro ha
    have hdead :
        ∃ b : Fin q, RowMass (Matrix.vecMul u (M b)) = 0 :=
      ⟨a, ha⟩
    have hone : wordRisk M u = 1 := by
      unfold wordRisk
      rw [if_neg huPos.ne', if_pos hdead]
    have : (1 : ℝ) = 0 := hone.symm.trans hrisk
    norm_num at this
  have hChildNonneg (a : Fin q) : 0 ≤ t a := by
    change 0 ≤ ∑ j : Fin m, Matrix.vecMul u (M a) j
    apply Finset.sum_nonneg
    intro j _
    change 0 ≤ ∑ i : Fin m, u i * M a i j
    exact Finset.sum_nonneg
      (fun i _ => mul_nonneg (hu i) (hM a i j))
  have hChildPos (a : Fin q) : 0 < t a :=
    lt_of_le_of_ne (hChildNonneg a) (Ne.symm (hChildNe a))
  have hnotDead :
      ¬ ∃ a : Fin q, RowMass (Matrix.vecMul u (M a)) = 0 := by
    rintro ⟨a, ha⟩
    exact hChildNe a ha
  have hgapZero :
      Real.log U -
        (q : ℝ)⁻¹ * (∑ a : Fin q, Real.log (t a)) = 0 := by
    have hmin :
        min (1 : ℝ)
          (Real.log U -
            (q : ℝ)⁻¹ * (∑ a : Fin q, Real.log (t a))) = 0 := by
      unfold wordRisk at hrisk
      simpa only [if_neg huPos.ne', if_neg hnotDead] using hrisk
    have hge :
        0 ≤ Real.log U -
          (q : ℝ)⁻¹ * (∑ a : Fin q, Real.log (t a)) := by
      calc
        (0 : ℝ) =
            min (1 : ℝ)
              (Real.log U -
                (q : ℝ)⁻¹ * (∑ a : Fin q, Real.log (t a))) :=
          hmin.symm
        _ ≤ Real.log U -
            (q : ℝ)⁻¹ * (∑ a : Fin q, Real.log (t a)) :=
          min_le_right _ _
    have hle :
        Real.log U -
          (q : ℝ)⁻¹ * (∑ a : Fin q, Real.log (t a)) ≤ 0 := by
      by_contra hn
      have hpos :
          0 < Real.log U -
            (q : ℝ)⁻¹ * (∑ a : Fin q, Real.log (t a)) :=
        lt_of_not_ge hn
      have hp :
          0 < min (1 : ℝ)
            (Real.log U -
              (q : ℝ)⁻¹ * (∑ a : Fin q, Real.log (t a))) :=
        lt_min (by norm_num) hpos
      rw [hmin] at hp
      exact (lt_irrefl (0 : ℝ)) hp
    exact le_antisymm hle hge
  have hlogEq :
      (q : ℝ)⁻¹ * (∑ a : Fin q, Real.log (t a)) =
        Real.log U := (sub_eq_zero.mp hgapZero).symm
  have hsumLog :
      (∑ a : Fin q, Real.log (t a)) =
        (q : ℝ) * Real.log U := by
    calc
      (∑ a : Fin q, Real.log (t a)) =
          (q : ℝ) * ((q : ℝ)⁻¹ *
            (∑ a : Fin q, Real.log (t a))) := by
        rw [← mul_assoc, mul_inv_cancel₀ hqR.ne', one_mul]
      _ = (q : ℝ) * Real.log U := by rw [hlogEq]
  have hpoint (a : Fin q) :
      Real.log (t a) ≤
        Real.log U + t a / U - 1 := by
    have hlog :=
      Real.log_le_sub_one_of_pos (div_pos (hChildPos a) hU)
    rw [Real.log_div (hChildPos a).ne' hU.ne'] at hlog
    linarith
  have hsumUpper :
      (∑ a : Fin q, (Real.log U + t a / U - 1)) ≤
        (q : ℝ) * Real.log U := by
    have hdiv :
        (∑ a : Fin q, t a / U) =
          (∑ a : Fin q, t a) / U := by
      simp only [div_eq_mul_inv, Finset.sum_mul]
    have hconst :
        (∑ _a : Fin q, Real.log U) =
          (q : ℝ) * Real.log U := by
      simp [nsmul_eq_mul]
    have hone :
        (∑ _a : Fin q, (1 : ℝ)) = (q : ℝ) := by
      simp
    have hsumMass :
        (∑ a : Fin q, t a) ≤ (q : ℝ) * U := hsf u hu
    have hdivMass :
        (∑ a : Fin q, t a) / U ≤ (q : ℝ) :=
      (div_le_iff₀ hU).2 hsumMass
    calc
      (∑ a : Fin q, (Real.log U + t a / U - 1)) =
          (∑ _a : Fin q, Real.log U) +
            (∑ a : Fin q, t a / U) -
            (∑ _a : Fin q, (1 : ℝ)) := by
        rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
      _ = (q : ℝ) * Real.log U +
          (∑ a : Fin q, t a) / U - (q : ℝ) := by
        rw [hconst, hdiv, hone]
      _ ≤ (q : ℝ) * Real.log U := by linarith
  intro a
  by_contra hne
  have hratioNe : t a / U ≠ 1 := by
    intro heq
    exact hne ((div_eq_one_iff_eq hU.ne').mp heq)
  have hstrict :=
    Real.log_lt_sub_one_of_pos
      (div_pos (hChildPos a) hU) hratioNe
  rw [Real.log_div (hChildPos a).ne' hU.ne'] at hstrict
  have hpointStrict :
      Real.log (t a) < Real.log U + t a / U - 1 := by
    linarith
  have hsumStrict :
      (∑ b : Fin q, Real.log (t b)) <
        ∑ b : Fin q, (Real.log U + t b / U - 1) :=
    Finset.sum_lt_sum
      (fun b _ => hpoint b)
      ⟨a, Finset.mem_univ a, hpointStrict⟩
  have hbad := lt_of_lt_of_le hsumStrict hsumUpper
  rw [hsumLog] at hbad
  exact (lt_irrefl _) hbad

/-- The normalized, reachable-direction Case 2 risk hypothesis
implies an immortal reference row. Every word product has mass
one, belongs to the stable cone, and has zero Live capital.
Bienvenu–Cifuentes–Gimbert, Proposition 30, Case 2, risk-zero
immortal-cone step (25:01–25:15). -/
theorem caseTwo_riskZero_immortal {q m : ℕ}
    (hq : 0 < q)
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (hM : ∀ a i j, 0 ≤ M a i j)
    (hsf : SuperfairRows M)
    (F : Finset (Fin m)) (x : Fin m → ℝ)
    (hxSupport : HasPosSupport F x)
    (hxUnit : RowMass x = 1)
    (hRisk : ∀ w : List (Fin q),
      0 < RowMass (Matrix.vecMul x (wordMatrixList M w)) →
        wordRisk M
          ((RowMass (Matrix.vecMul x (wordMatrixList M w)))⁻¹ •
            Matrix.vecMul x (wordMatrixList M w)) = 0) :
    StableRow M x ∧
      (∀ w : List (Fin q),
        RowMass (Matrix.vecMul x (wordMatrixList M w)) = 1) ∧
      (∀ w : List (Fin q),
        StableRow M (Matrix.vecMul x (wordMatrixList M w)) ∧
          rowLive M (Matrix.vecMul x (wordMatrixList M w)) = 0) := by
  classical
  have hxNonneg : NonnegRow x := by
    intro i
    by_cases hi : i ∈ F
    · exact (hxSupport.1 i hi).le
    · simp only [hxSupport.2 i hi, le_refl]
  have hWordNonneg (w : List (Fin q)) :
      ∀ i j, 0 ≤ wordMatrixList M w i j := by
    intro i j
    have h := wordMatrix_nonneg M hM w.get i j
    simpa only [wordMatrix_eq_wordMatrixList, List.ofFn_get] using h
  have hRowNonneg (w : List (Fin q)) :
      NonnegRow (Matrix.vecMul x (wordMatrixList M w)) := by
    intro j
    change 0 ≤ ∑ i : Fin m, x i * wordMatrixList M w i j
    exact Finset.sum_nonneg
      (fun i _ => mul_nonneg (hxNonneg i) (hWordNonneg w i j))
  have hRawRisk (w : List (Fin q))
      (hw : 0 < RowMass (Matrix.vecMul x (wordMatrixList M w))) :
      wordRisk M (Matrix.vecMul x (wordMatrixList M w)) = 0 := by
    have hh := hRisk w hw
    rw [wordRisk_smul hq M
      (Matrix.vecMul x (wordMatrixList M w))
      (RowMass (Matrix.vecMul x (wordMatrixList M w)))⁻¹
      (inv_pos.mpr hw)] at hh
    exact hh
  have hMassWord (w : List (Fin q)) :
      RowMass (Matrix.vecMul x (wordMatrixList M w)) = 1 := by
    induction w using List.reverseRecOn with
    | nil =>
        simpa [wordMatrixList] using hxUnit
    | append_singleton w a ih =>
        let v : Fin m → ℝ :=
          Matrix.vecMul x (wordMatrixList M w)
        have hvNonneg : NonnegRow v := hRowNonneg w
        have hvUnit : RowMass v = 1 := ih
        have hvPos : 0 < RowMass v := by
          rw [hvUnit]
          norm_num
        have hvRisk : wordRisk M v = 0 :=
          hRawRisk w hvPos
        have hletter :
            RowMass (Matrix.vecMul v (M a)) = RowMass v :=
          caseTwo_riskZero_letter hq M hM hsf v
            hvNonneg hvPos hvRisk a
        have hproduct :
            wordMatrixList M (w ++ [a]) =
              wordMatrixList M w * M a := by
          simp [wordMatrixList]
        calc
          RowMass (Matrix.vecMul x (wordMatrixList M (w ++ [a]))) =
              RowMass (Matrix.vecMul v (M a)) := by
            change
              RowMass (Matrix.vecMul x (wordMatrixList M (w ++ [a]))) =
                RowMass (Matrix.vecMul
                  (Matrix.vecMul x (wordMatrixList M w)) (M a))
            rw [hproduct, Matrix.vecMul_vecMul]
          _ = RowMass v := hletter
          _ = 1 := hvUnit
  have hxStable : StableRow M x := by
    refine ⟨hxNonneg, ?_⟩
    intro N z
    rw [wordMatrix_eq_wordMatrixList]
    exact (hMassWord (List.ofFn z)).trans hxUnit.symm
  have hDescendant (w : List (Fin q)) :
      StableRow M (Matrix.vecMul x (wordMatrixList M w)) ∧
        rowLive M (Matrix.vecMul x (wordMatrixList M w)) = 0 := by
    let v : Fin m → ℝ :=
      Matrix.vecMul x (wordMatrixList M w)
    have hvStable : StableRow M v := by
      refine ⟨hRowNonneg w, ?_⟩
      intro N z
      have hproduct :
          wordMatrixList M (w ++ List.ofFn z) =
            wordMatrixList M w * wordMatrix M z := by
        calc
          wordMatrixList M (w ++ List.ofFn z) =
              wordMatrixList M w *
                wordMatrixList M (List.ofFn z) := by
            simp [wordMatrixList]
          _ = wordMatrixList M w * wordMatrix M z := by
            rw [wordMatrix_eq_wordMatrixList]
      calc
        RowMass (Matrix.vecMul v (wordMatrix M z)) =
            RowMass (Matrix.vecMul x
              (wordMatrixList M (w ++ List.ofFn z))) := by
          change
            RowMass (Matrix.vecMul
              (Matrix.vecMul x (wordMatrixList M w)) (wordMatrix M z)) =
              RowMass (Matrix.vecMul x
                (wordMatrixList M (w ++ List.ofFn z)))
          rw [hproduct, Matrix.vecMul_vecMul]
        _ = 1 := hMassWord _
        _ = RowMass v := (hMassWord w).symm
    exact ⟨hvStable,
      (rowLive_eq_zero_iff M v (hRowNonneg w)).mpr hvStable⟩
  exact ⟨hxStable, hMassWord, hDescendant⟩

/-- Lemma 25 supplies a fixed nonempty closed reference support
and a pseudo-mixing word whenever (★), nonnegative matrices and
the non-null bottom-component hypothesis hold.
Bienvenu–Cifuentes–Gimbert, Lemma 25 and Proposition 30, Case 2. -/
theorem caseTwo_choosePseudoMixer {q m : ℕ}
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (hM : ∀ a i j, 0 ≤ M a i j)
    (hstar : StarCondition M)
    (hnon : ∃ (i : Fin m) (E : Finset (Fin m)),
      (supportSelector M).Reaches {i} E ∧
        (supportSelector M).ClosedState E ∧ E ≠ ∅) :
    ∃ F : Finset (Fin m),
      F.Nonempty ∧ (supportSelector M).ClosedState F ∧
        ∃ w : List (Fin q), ListPseudoMixes M F w := by
  classical
  obtain ⟨F, hFne, hFclosed, _hcover, _hsingle,
      _hreturn, hpseudo⟩ :=
    lemma25_bottom_component M hM hstar hnon
  have hreach : (supportSelector M).Reaches F F :=
    ⟨[], by simp only [Selector.run_nil]⟩
  exact ⟨F, hFne, hFclosed, hpseudo F hreach⟩

/-- A stable subvector bounds the Live capital from above by the
uncovered mass. This is the deterministic last step of Claim 5,
before the probabilistic packed-window estimate.
Bienvenu–Cifuentes–Gimbert, Definition 31 and Proposition 30. -/
theorem caseTwo_live_le_of_stable_domination {q m : ℕ}
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (v y : Fin m → ℝ) (hv : NonnegRow v)
    (hy : StableRow M y)
    (c : ℝ) (hc : 0 ≤ c)
    (hdom : ∀ i, c * y i ≤ v i) :
    rowLive M v ≤ RowMass v - c * RowMass y := by
  let t : Fin m → ℝ := maxStableSubvector M v hv
  have ht :=
    (stableMax_exists M v hv).choose_spec
  have hdom' : ∀ i, (c • y) i ≤ v i := by
    intro i
    change c * y i ≤ v i
    exact hdom i
  have hmax :
      RowMass (c • y) ≤ RowMass t :=
    ht.2.2 (c • y) (stableRow_smul M c hc y hy) hdom'
  have hscaled : RowMass (c • y) = c * RowMass y := by
    simp only [RowMass, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [hscaled] at hmax
  have hlive : rowLive M v = RowMass v - RowMass t := by
    rw [rowLive_eq_residualMass M v hv]
    simp only [RowMass, Finset.sum_sub_distrib]
    rfl
  linarith

/-- The normalized common-support reference estimate implies
small Live capital provided a stable unit-mass reference lies
componentwise below the observed row with multiplier 1 - ε.
This is a conditional Claim 5 transfer, not the packed-window
probability assertion. Bienvenu–Cifuentes–Gimbert,
Proposition 30, Case 2, Claim 5 (27:01–27:07). -/
theorem caseTwo_claimFive_liveTransfer {q m : ℕ}
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (v y : Fin m → ℝ) (hv : NonnegRow v)
    (hy : StableRow M y)
    (hMass : RowMass y = RowMass v)
    (ε : ℝ) (hεOne : ε ≤ 1)
    (hdom : ∀ i, (1 - ε) * y i ≤ v i) :
    rowLive M v ≤ ε * RowMass v := by
  have hbound := caseTwo_live_le_of_stable_domination
    M v y hv hy (1 - ε) (sub_nonneg.mpr hεOne) hdom
  rw [hMass] at hbound
  nlinarith

end Agafonov

#print axioms Agafonov.caseTwo_riskZero_letter
#print axioms Agafonov.caseTwo_riskZero_immortal
#print axioms Agafonov.caseTwo_choosePseudoMixer
#print axioms Agafonov.caseTwo_live_le_of_stable_domination
#print axioms Agafonov.caseTwo_claimFive_liveTransfer
