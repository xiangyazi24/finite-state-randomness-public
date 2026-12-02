import Agafonov.MatrixNormality.CaseZeroProbability
import Agafonov.MatrixNormality.CaseOneConclusion
import Agafonov.MatrixNormality.CaseTwoConclusion
import Agafonov.MatrixNormality.SupportBottomComponent
import Agafonov.MatrixNormality.ProjectiveConvergence
import Agafonov.MatrixNormality.StableCapitalGrowth
import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Proposition 33: uniform live-capital contraction under the star condition

Bienvenu–Cifuentes–Gimbert (2026), Proposition 33 with the case split of
Section 3. If no closed support reachable from a singleton is nonempty,
Case 0 applies. Otherwise Lemma 25 gives the bottom support F and a
pseudo-mixing word, which can be taken nonempty; its attracting direction x
either admits a word of positive risk (Case 1) or has zero risk after every
word (Case 2). Each case gives one exponential rate for the live capital of
all nonnegative rows on a set of words of probability at least `1 - η`.
-/

namespace Agafonov

/-- A pseudo-mixing word on a nonempty closed support can be chosen
nonempty. If the original word is empty, its support is a singleton;
one input letter followed by a return word supplies a nonempty
pseudo-mixer. Bienvenu–Cifuentes–Gimbert (2026), Lemma 25 and
Proposition 33, Case 1–Case 2 setup. -/
theorem listPseudoMixes_positive_word {q m : ℕ}
    (hq : 0 < q)
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (F : Finset (Fin m)) (hF : F.Nonempty)
    (hFc : (supportSelector M).ClosedState F)
    (w : List (Fin q)) (hpseudo : ListPseudoMixes M F w) :
    ∃ w' : List (Fin q), 0 < w'.length ∧
      ListPseudoMixes M F w' := by
  classical
  cases w with
  | cons a t =>
      exact ⟨a :: t, by simp, hpseudo⟩
  | nil =>
      have hcard : F.card = 1 :=
        listPseudoMixes_nil_card M F hF hpseudo
      let a : Fin q := ⟨0, hq⟩
      obtain ⟨u, hu⟩ :=
        hFc ((supportSelector M).run F [a]) ⟨[a], rfl⟩
      have hloop : (supportSelector M).run F (a :: u) = F := by
        change (supportSelector M).run
          ((supportSelector M).step F a) u = F
        exact hu
      refine ⟨a :: u, by simp, ⟨hloop, ?_⟩⟩
      intro i hi
      left
      have hsingle : ({i} : Finset (Fin m)) = F :=
        Finset.eq_of_subset_of_card_le
          (Finset.singleton_subset_iff.mpr hi)
          (by simp [hcard])
      rw [hsingle]
      exact hloop

/-- A nonempty pseudo-mixed support has a unit-mass positive
attracting direction, approached geometrically by every supported
positive row after the first word application.
Bienvenu–Cifuentes–Gimbert (2026), Proposition 27 and the
setup of Proposition 33. -/
theorem listPseudoMixes_attracting_direction {q m : ℕ}
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (hM : ∀ a i j, 0 ≤ M a i j)
    (F : Finset (Fin m)) (hF : F.Nonempty)
    (w : List (Fin q)) (hpseudo : ListPseudoMixes M F w) :
    ∃ x : Fin m → ℝ, HasPosSupport F x ∧
      RowMass x = 1 ∧
      ∃ c τ : ℝ, 0 < τ ∧ τ < 1 ∧
        ∀ u : Fin m → ℝ, HasPosSupport F u →
          ∀ k : ℕ, 1 ≤ k →
            HilbertDist F
              (Matrix.vecMul u ((wordMatrixList M w) ^ k)) x ≤
                c * τ ^ k := by
  have hW : ∀ i j : Fin m, 0 ≤ wordMatrixList M w i j := by
    intro i j
    have h := wordMatrix_nonneg M hM w.get i j
    simpa only [wordMatrix_eq_wordMatrixList, List.ofFn_get] using h
  have hPseudo : PseudoMixes (wordMatrixList M w) F := by
    have hTuple : WordPseudoMixes M F w.get :=
      (wordPseudoMixes_iff_list M hM F w.get).2
        (by simpa only [List.ofFn_get] using hpseudo)
    change PseudoMixes (wordMatrix M w.get) F at hTuple
    rw [wordMatrix_eq_wordMatrixList, List.ofFn_get] at hTuple
    exact hTuple
  obtain ⟨x, hx, hUnit, _hEigen, c, τ, _hc, hτpos, hτlt, hRate⟩ :=
    pseudoMixes_geometric_convergence
      (wordMatrixList M w) hW F hF hPseudo
  exact ⟨x, hx, hUnit, c, τ, hτpos, hτlt, hRate⟩

private theorem stronglyConnected_product_nonneg {q m : ℕ}
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (hM : ∀ a i j, 0 ≤ M a i j)
    (z : List (Fin q)) (i j : Fin m) :
    0 ≤ wordMatrixList M z i j := by
  have h := wordMatrix_nonneg M hM z.get i j
  simpa only [wordMatrix_eq_wordMatrixList, List.ofFn_get] using h

private theorem stronglyConnected_supported_nonneg {m : ℕ}
    (F : Finset (Fin m)) (x : Fin m → ℝ)
    (hx : HasPosSupport F x) : NonnegRow x := by
  intro i
  by_cases hi : i ∈ F
  · exact (hx.1 i hi).le
  · exact le_of_eq (hx.2 i hi).symm

private theorem stronglyConnected_wordRow_nonneg {q m : ℕ}
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (hM : ∀ a i j, 0 ≤ M a i j)
    (x : Fin m → ℝ) (hx : NonnegRow x)
    (z : List (Fin q)) :
    NonnegRow (Matrix.vecMul x (wordMatrixList M z)) := by
  intro j
  change 0 ≤ ∑ i : Fin m, x i * wordMatrixList M z i j
  exact Finset.sum_nonneg (fun i _ =>
    mul_nonneg (hx i) (stronglyConnected_product_nonneg M hM z i j))

/-- At a non-null bottom component the fixed attracting direction
falls into exactly one of the positive-risk and zero-risk cases.
The former uses Proposition 29; the latter uses Claim 9 of
Proposition 30, after removing the positive normalization with
scale invariance of risk.
Bienvenu–Cifuentes–Gimbert (2026), Proposition 33. -/
theorem caseOneOrTwo_conclusion {q m : ℕ}
    (hq : 0 < q)
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (hM : ∀ a i j, 0 ≤ M a i j)
    (hsf : SuperfairRows M)
    (F : Finset (Fin m)) (hF : F.Nonempty)
    (w : List (Fin q)) (hw : 0 < w.length)
    (hpseudo : ListPseudoMixes M F w)
    (x : Fin m → ℝ) (hx : HasPosSupport F x)
    (hxUnit : RowMass x = 1)
    (hgeo : ∃ c τ : ℝ, 0 < τ ∧ τ < 1 ∧
      ∀ u : Fin m → ℝ, HasPosSupport F u →
        ∀ k : ℕ, 1 ≤ k →
          HilbertDist F
            (Matrix.vecMul u ((wordMatrixList M w) ^ k)) x ≤
              c * τ ^ k)
    (hreturn : ∀ (i : Fin m) (E : Finset (Fin m)),
      (supportSelector M).Reaches {i} E →
      (supportSelector M).ClosedState E →
      E ≠ ∅ → (supportSelector M).Reaches E F) :
    ∃ β : ℝ, 0 < β ∧
      ∀ η : ℝ, 0 < η →
        ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
          1 - η ≤ wordProb N
            (fun z : Fin N → Fin q =>
              ∀ v : Fin m → ℝ, NonnegRow v →
                rowLive M (Matrix.vecMul v (wordMatrix M z)) ≤
                  Real.exp (-β * (N : ℝ)) * rowLive M v) := by
  by_cases hpositive :
      ∃ z : List (Fin q),
        0 < wordRisk M (Matrix.vecMul x (wordMatrixList M z))
  · obtain ⟨z, hz⟩ := hpositive
    exact caseOne_conclusion hq M hM hsf F hF w hpseudo
      x hx hgeo z hz hreturn
  · have hxNonneg : NonnegRow x :=
      stronglyConnected_supported_nonneg F x hx
    have hzeroRisk (z : List (Fin q))
        (hMass : 0 < RowMass
          (Matrix.vecMul x (wordMatrixList M z))) :
        wordRisk M
          ((RowMass (Matrix.vecMul x (wordMatrixList M z)))⁻¹ •
            Matrix.vecMul x (wordMatrixList M z)) = 0 := by
      let u : Fin m → ℝ := Matrix.vecMul x (wordMatrixList M z)
      have hu : NonnegRow u :=
        stronglyConnected_wordRow_nonneg M hM x hxNonneg z
      have hrNonneg : 0 ≤ wordRisk M u :=
        wordRisk_nonneg hq M hM hsf u hu
      have hrNonpos : wordRisk M u ≤ 0 := by
        apply le_of_not_gt
        intro hrPos
        exact hpositive ⟨z, hrPos⟩
      have hrZero : wordRisk M u = 0 :=
        le_antisymm hrNonpos hrNonneg
      change wordRisk M ((RowMass u)⁻¹ • u) = 0
      calc
        wordRisk M ((RowMass u)⁻¹ • u) =
            wordRisk M u :=
          wordRisk_smul hq M u (RowMass u)⁻¹
            (inv_pos.mpr hMass)
        _ = 0 := hrZero
    exact caseTwo_claimNine_conclusion hq M hM hsf F hF
      w hw hpseudo x hx hxUnit hzeroRisk hreturn

/-- Under the star condition, a superfair nonnegative family has
a fixed positive exponential rate of Live-to-Live contraction on
uniformly sampled long words with probability tending to one.
The proof splits into the null bottom-component case and the
positive-risk or zero-risk cases on the non-null bottom component.
Bienvenu–Cifuentes–Gimbert (2026), Proposition 33. -/
theorem stronglyConnected_liveContraction {q m : ℕ}
    (hq : 0 < q)
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (hM : ∀ a i j, 0 ≤ M a i j)
    (hsf : SuperfairRows M)
    (hstar : StarCondition M) :
    ∃ β : ℝ, 0 < β ∧
      ∀ η : ℝ, 0 < η →
        ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
          1 - η ≤ wordProb N
            (fun z : Fin N → Fin q =>
              ∀ v : Fin m → ℝ, NonnegRow v →
                rowLive M (Matrix.vecMul v (wordMatrix M z)) ≤
                  Real.exp (-β * (N : ℝ)) * rowLive M v) := by
  classical
  by_cases hnon :
      ∃ (i : Fin m) (E : Finset (Fin m)),
        (supportSelector M).Reaches {i} E ∧
        (supportSelector M).ClosedState E ∧ E ≠ ∅
  · obtain ⟨F, hF, hFc, _hcover, _hsingle, hreturn, hMix⟩ :=
      lemma25_bottom_component M hM hstar hnon
    obtain ⟨w, hpseudo⟩ :=
      hMix F (Selector.Reaches.refl (supportSelector M) F)
    obtain ⟨w', hw', hpseudo'⟩ :=
      listPseudoMixes_positive_word hq M F hF hFc w hpseudo
    obtain ⟨x, hx, hxUnit, hgeo⟩ :=
      listPseudoMixes_attracting_direction
        M hM F hF w' hpseudo'
    exact caseOneOrTwo_conclusion hq M hM hsf
      F hF w' hw' hpseudo' x hx hxUnit hgeo hreturn
  · have hnull : ∀ (i : Fin m) (E : Finset (Fin m)),
        (supportSelector M).Reaches {i} E →
        (supportSelector M).ClosedState E →
        E = ∅ := by
      intro i E hr hc
      by_contra hne
      exact hnon ⟨i, E, hr, hc, hne⟩
    exact caseZero_conclusion hq M hM hnull

end Agafonov

#print axioms Agafonov.listPseudoMixes_positive_word
#print axioms Agafonov.listPseudoMixes_attracting_direction
#print axioms Agafonov.caseOneOrTwo_conclusion
#print axioms Agafonov.stronglyConnected_liveContraction
