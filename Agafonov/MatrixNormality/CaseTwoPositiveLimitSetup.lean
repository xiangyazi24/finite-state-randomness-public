import Agafonov.MatrixNormality.CaseTwoPositiveLimit
import Agafonov.MatrixNormality.SupportBottomComponent
import Agafonov.MatrixNormality.StronglyConnectedCapital

/-!
# Positive limiting mass from the bottom-component setup

A non-null closed support reached from a singleton determines, by
Lemma 25, a nonempty closed bottom support with the return property.
Its pseudo-mixing word yields the positive reference direction of
Proposition 27. If that direction satisfies the zero-risk premise
of Case 2, Proposition 30 gives a positive exponential limit for
every non-extinct trajectory driven by a normal input.
Bienvenu–Cifuentes–Gimbert (2026), Lemma 25, Proposition 27,
and Proposition 30, Case 2 (p. 22, lines 40–43).
-/

namespace Agafonov

open Filter Topology

/-- Under the standing hypotheses, construct the reference support
and unit-mass direction for Proposition 30, Case 2. If the direction
has zero normalized risk after every word, every non-extinct
trajectory driven by a normal input converges exponentially to a
positive mass.
Bienvenu–Cifuentes–Gimbert (2026), Lemma 25, Proposition 27,
and Proposition 30, Case 2 (p. 22, lines 40–43). -/
theorem caseTwo_positive_limit_setup {q m : ℕ}
    (hq : 0 < q)
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (hM : ∀ a i j, 0 ≤ M a i j)
    (hsf : SuperfairRows M)
    (hstar : StarCondition M)
    (hnon : ∃ (i : Fin m) (E : Finset (Fin m)),
      (supportSelector M).Reaches {i} E ∧
      (supportSelector M).ClosedState E ∧ E ≠ ∅) :
    ∃ (F : Finset (Fin m)) (x : Fin m → ℝ),
      F.Nonempty ∧
      (supportSelector M).ClosedState F ∧
      HasPosSupport F x ∧
      RowMass x = 1 ∧
      ((∀ z : List (Fin q),
        0 < RowMass (Matrix.vecMul x (wordMatrixList M z)) →
          wordRisk M
            ((RowMass (Matrix.vecMul x (wordMatrixList M z)))⁻¹ •
              Matrix.vecMul x (wordMatrixList M z)) = 0) →
        ∀ (X : ℕ → Fin q), IsNormal X →
          ∀ (v : Fin m → ℝ), NonnegRow v →
            (¬ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
              Matrix.vecMul v (wordMatrixList M (prefixList X n)) = 0) →
            ∃ ℓ C β : ℝ,
              0 < ℓ ∧ 0 ≤ C ∧ 0 < β ∧
              Tendsto
                (fun n : ℕ =>
                  RowMass (Matrix.vecMul v
                    (wordMatrixList M (prefixList X n))))
                atTop (𝓝 ℓ) ∧
              ∀ n : ℕ,
                |RowMass (Matrix.vecMul v
                    (wordMatrixList M (prefixList X n))) - ℓ| ≤
                  C * Real.exp (-β * (n : ℝ))) := by
  obtain ⟨F, hF, hFc, _hcover, _hsingle, hreturn, hMix⟩ :=
    lemma25_bottom_component M hM hstar hnon
  have hreach : (supportSelector M).Reaches F F :=
    ⟨[], by simp only [Selector.run_nil]⟩
  obtain ⟨w, hpseudo⟩ := hMix F hreach
  obtain ⟨w', _hw', hpseudo'⟩ :=
    listPseudoMixes_positive_word hq M F hF hFc w hpseudo
  obtain ⟨x, hx, hxUnit, _hgeo⟩ :=
    listPseudoMixes_attracting_direction M hM F hF w' hpseudo'
  refine ⟨F, x, hF, hFc, hx, hxUnit, ?_⟩
  intro hRisk
  exact caseTwo_positive_limit_of_nonextinct
    hq M hM hsf F hreturn x hx hxUnit hRisk

end Agafonov

#print axioms Agafonov.caseTwo_positive_limit_setup
