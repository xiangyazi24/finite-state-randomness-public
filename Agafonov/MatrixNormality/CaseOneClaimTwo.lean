import Agafonov.MatrixNormality.ExtendedWordConcentration
import Agafonov.MatrixNormality.WordRiskCompensation
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Concentration of compensated basis-row capital

Bienvenu--Cifuentes--Gimbert (2026), Proposition 29, Case 1, Claim 2.

The capital is the lower-extended logarithm of row mass plus the
strict-prefix clipped-risk compensator. Lemma 20 supplies its lower
word-supermartingale property. The absorbing form of Proposition 16
then yields the required all-length upper-tail estimate.
-/

namespace Agafonov

open Filter Topology
open scoped BigOperators

/-- A canonical basis row in the finite-dimensional row space. -/
def caseOneBasisRow {m : ℕ} (i : Fin m) : Fin m → ℝ :=
  fun j => if j = i then 1 else 0

private theorem caseOneBasisRow_nonneg {m : ℕ} (i : Fin m) :
    NonnegRow (caseOneBasisRow i) := by
  intro j
  change 0 ≤ if j = i then (1 : ℝ) else 0
  split_ifs <;> norm_num

private theorem caseOneBasisRow_mass {m : ℕ} (i : Fin m) :
    RowMass (caseOneBasisRow i) = 1 := by
  classical
  simp [RowMass, caseOneBasisRow]

/-- Logarithmic capital plus accumulated strict-prefix risk, valued in
the real numbers with an absorbing bottom element. -/
noncomputable def caseOneBasisCompensated {q m : ℕ}
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (i : Fin m) (w : List (Fin q)) : WithBot ℝ :=
  logCapital M (caseOneBasisRow i) w +
    (riskCompensator M (caseOneBasisRow i) w : WithBot ℝ)

private theorem caseOneBasisCompensated_root {q m : ℕ}
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (i : Fin m) :
    caseOneBasisCompensated M i [] = (0 : WithBot ℝ) := by
  have hmass : RowMass (caseOneBasisRow i) = 1 :=
    caseOneBasisRow_mass i
  simp [caseOneBasisCompensated, logCapital, logMass,
    wordMatrixList, riskCompensator, hmass]

/-- The compensated basis-row capital is a lower word supermartingale
with root zero. Its upper increment is at most 1 + log q at every
parent, including bottom-valued parents.
Bienvenu--Cifuentes--Gimbert (2026), Proposition 29, Claim 2,
via Lemma 20. -/
theorem caseOne_basis_compensated_bounds {q m : ℕ}
    (hq : 0 < q)
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (hM : ∀ a i j, 0 ≤ M a i j)
    (hsf : SuperfairRows M)
    (i : Fin m) :
    LowerWordSupermartingale (caseOneBasisCompensated M i) ∧
      caseOneBasisCompensated M i [] = (0 : WithBot ℝ) ∧
      (∀ (w : List (Fin q)) (a : Fin q),
        caseOneBasisCompensated M i (w ++ [a]) ≤
          caseOneBasisCompensated M i w +
            ((1 + Real.log (q : ℝ) : ℝ) : WithBot ℝ)) := by
  have hv : NonnegRow (caseOneBasisRow i) :=
    caseOneBasisRow_nonneg i
  refine ⟨?_, caseOneBasisCompensated_root M i, ?_⟩
  · exact compensatedCapital_supermartingale M hM
      (caseOneBasisRow i) hv
  · intro w a
    have h := compensatedCapital_increment_le hq M hM hsf
      (caseOneBasisRow i) hv w a
    change caseOneBasisCompensated M i (w ++ [a]) ≤
      caseOneBasisCompensated M i w +
        ((Real.log (q : ℝ) + 1 : ℝ) : WithBot ℝ) at h
    simpa only [add_comm (Real.log (q : ℝ)) (1 : ℝ)] using h

/-- A finite uniform-word event and its complement have
probabilities summing to one when the alphabet is nonempty. -/
private theorem caseOneClaimTwo_wordProb_not {q N : ℕ}
    (hq : 0 < q) (P : (Fin N → Fin q) → Prop) :
    wordProb N (fun z => ¬ P z) = 1 - wordProb N P := by
  classical
  have hcard :
      (Finset.univ.filter P).card +
        (Finset.univ.filter (fun z => ¬ P z)).card = q ^ N := by
    simpa using (Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin N → Fin q))) P)
  have hcardR :
      ((Finset.univ.filter P).card : ℝ) +
        ((Finset.univ.filter (fun z => ¬ P z)).card : ℝ) =
          (q : ℝ) ^ N := by
    exact_mod_cast hcard
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hden : (q : ℝ) ^ N ≠ 0 := (pow_pos hqR N).ne'
  unfold wordProb
  rw [eq_sub_iff_add_eq, ← add_div, div_eq_one_iff_eq hden, add_comm]
  convert hcardR

private theorem caseOneClaimTwo_exp_decay
    (κ : ℝ) (hκ : 0 < κ) (η : ℝ) (hη : 0 < η) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      Real.exp (-κ * (N : ℝ)) ≤ η := by
  have hscale :
      Tendsto (fun N : ℕ => κ * (N : ℝ)) atTop atTop :=
    (tendsto_const_mul_atTop_of_pos hκ).mpr
      tendsto_natCast_atTop_atTop
  have hlimit :
      Tendsto (fun N : ℕ => Real.exp (-κ * (N : ℝ)))
        atTop (𝓝 (0 : ℝ)) :=
    by simpa only [Function.comp_def, neg_mul] using
      Real.tendsto_exp_neg_atTop_nhds_zero.comp hscale
  exact eventually_atTop.mp
    (hlimit.eventually (eventually_le_nhds hη))

/-- Case 1, Claim 2: compensated capital on every basis row is at
most (α / 2) * N with uniform-word probability at least 1 - η
at all sufficiently large word lengths.
Bienvenu--Cifuentes--Gimbert (2026), Proposition 29, Claim 2. -/
theorem caseOne_claimTwo_concentration {q m : ℕ}
    (hq : 0 < q)
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (hM : ∀ a i j, 0 ≤ M a i j)
    (hsf : SuperfairRows M)
    (α : ℝ) (hα : 0 < α) :
    ∀ η : ℝ, 0 < η →
      ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
        ∀ i : Fin m,
          1 - η ≤ wordProb N (fun z : Fin N → Fin q =>
            caseOneBasisCompensated M i (List.ofFn z) ≤
              (((α / 2) * (N : ℝ) : ℝ) : WithBot ℝ)) := by
  let c₀ : ℝ := 1 + Real.log (q : ℝ)
  let d : ℝ := 2 * (q : ℝ) ^ 2 * (max 1 c₀) ^ 2
  let κ : ℝ := (α / 2) ^ 2 / d
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hC : 0 < max 1 c₀ :=
    lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hd : 0 < d := by
    dsimp [d]
    positivity
  have hκ : 0 < κ := by
    dsimp [κ]
    positivity
  intro η hη
  obtain ⟨Nexp, hNexp⟩ := caseOneClaimTwo_exp_decay κ hκ η hη
  refine ⟨max 1 Nexp, ?_⟩
  intro N hN i
  have hNpos : 0 < N :=
    lt_of_lt_of_le (by decide : 0 < 1)
      ((le_max_left 1 Nexp).trans hN)
  have hNlarge : Nexp ≤ N :=
    (le_max_right 1 Nexp).trans hN
  let θ : ℝ := (α / 2) * (N : ℝ)
  have hθ : 0 < θ := by
    dsimp [θ]
    have hNR : (0 : ℝ) < N := by exact_mod_cast hNpos
    positivity
  let D : List (Fin q) → WithBot ℝ :=
    caseOneBasisCompensated M i
  have hprocess := caseOne_basis_compensated_bounds hq M hM hsf i
  have htail :
      wordProb N (fun z : Fin N → Fin q =>
        (θ : WithBot ℝ) < D (List.ofFn z)) ≤
          Real.exp (-θ ^ 2 / (d * (N : ℝ))) := by
    have hP16 := propositionSixteen_absorbing hq D
      hprocess.1 (0 : ℝ) c₀ θ hprocess.2.1
      (by
        intro w a
        change D (w ++ [a]) ≤ D w +
          ((1 + Real.log (q : ℝ) : ℝ) : WithBot ℝ)
        exact hprocess.2.2 w a)
      hNpos hθ
    simpa only [zero_add, d] using hP16
  have hNR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hNpos
  have hrewrite :
      -θ ^ 2 / (d * (N : ℝ)) = -κ * (N : ℝ) := by
    dsimp [θ, κ]
    field_simp [ne_of_gt hd, ne_of_gt hNR]
  rw [hrewrite] at htail
  have hbad :
      wordProb N (fun z : Fin N → Fin q =>
        (θ : WithBot ℝ) < D (List.ofFn z)) ≤ η :=
    htail.trans (hNexp N hNlarge)
  have hgood :
      1 - η ≤ wordProb N (fun z : Fin N → Fin q =>
        ¬ (θ : WithBot ℝ) < D (List.ofFn z)) := by
    rw [caseOneClaimTwo_wordProb_not hq]
    linarith
  change 1 - η ≤ wordProb N (fun z : Fin N → Fin q =>
    D (List.ofFn z) ≤ (θ : WithBot ℝ))
  simpa only [not_lt] using hgood

end Agafonov

#print axioms Agafonov.caseOne_basis_compensated_bounds
#print axioms Agafonov.caseOne_claimTwo_concentration
