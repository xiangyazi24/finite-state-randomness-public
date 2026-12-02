import Agafonov.MatrixNormality.CaseOneClaimOne
import Agafonov.MatrixNormality.CaseOneClaimTwo
import Agafonov.MatrixNormality.RiskContinuity
import Agafonov.MatrixNormality.CaseOneEndpoint
import Agafonov.MatrixNormality.WordProbBasics
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Case 1: positive risk gives exponential live-capital decay

Bienvenu–Cifuentes–Gimbert (2026), Proposition 29 and Claims 3–4. Lemma 24
and the geometric attraction of a pseudo-mixing word give one test word of
uniformly positive risk; Claims 1 and 2 then bound every basis row, the finite
union bound extends the bound to all nonnegative rows, and the absence of
nonzero stable rows turns mass decay into live-capital decay, in the form
used by Proposition 33.
-/

namespace Agafonov

open scoped BigOperators Classical

private theorem caseOne_pseudoMixes_of_list {q m : ℕ}
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (hM : ∀ a i j, 0 ≤ M a i j)
    (F : Finset (Fin m)) (w : List (Fin q))
    (hw : ListPseudoMixes M F w) :
    PseudoMixes (wordMatrixList M w) F := by
  have htuple : WordPseudoMixes M F w.get :=
    (wordPseudoMixes_iff_list M hM F w.get).2
      (by simpa only [List.ofFn_get] using hw)
  change PseudoMixes (wordMatrix M w.get) F at htuple
  rw [wordMatrix_eq_wordMatrixList, List.ofFn_get] at htuple
  exact htuple

/-- In the positive-risk branch, pseudo-mixing and continuity give one
test word whose risk is uniformly positive on the exact positive support.
Bienvenu–Cifuentes–Gimbert (2026), Proposition 29, Case 1. -/
theorem caseOne_universalRiskWord {q m : ℕ}
    (hq : 0 < q)
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (hM : ∀ a i j, 0 ≤ M a i j)
    (F : Finset (Fin m)) (hF : F.Nonempty)
    (w : List (Fin q)) (hpseudo : ListPseudoMixes M F w)
    (x : Fin m → ℝ) (hx : HasPosSupport F x)
    (hgeo : ∃ c τ : ℝ, 0 < τ ∧ τ < 1 ∧
      ∀ u : Fin m → ℝ, HasPosSupport F u →
        ∀ k : ℕ, 1 ≤ k →
          HilbertDist F
            (Matrix.vecMul u ((wordMatrixList M w) ^ k)) x ≤ c * τ ^ k)
    (z : List (Fin q))
    (hpos : 0 < wordRisk M (Matrix.vecMul x (wordMatrixList M z))) :
    ∃ δ : ℝ, 0 < δ ∧
      ∃ h : List (Fin q),
        ∀ u : Fin m → ℝ, HasPosSupport F u →
          δ < wordRisk M
            (Matrix.vecMul u (wordMatrixList M h)) := by
  exact caseOne_universalRiskWord_of_projectiveNeighbourhood
    M hM F w z (caseOne_pseudoMixes_of_list M hM F w hpseudo)
    x hgeo hpos (fun d hd =>
      riskCont_risk_continuity hq M hM F hF x hx z d hd)

private theorem caseOne_basis_action {q m N : ℕ}
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (z : Fin N → Fin q) (i : Fin m) :
    Matrix.vecMul (caseOneBasisRow i) (wordMatrix M z) =
      (wordMatrix M z) i := by
  classical
  funext j
  simp [caseOneBasisRow, Matrix.vecMul, dotProduct]

private theorem caseOne_row_mass_nonneg {q m N : ℕ}
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (hM : ∀ a i j, 0 ≤ M a i j)
    (z : Fin N → Fin q) (i : Fin m) :
    0 ≤ RowMass ((wordMatrix M z) i) := by
  change 0 ≤ ∑ j : Fin m, wordMatrix M z i j
  exact Finset.sum_nonneg (fun j _ => wordMatrix_nonneg M hM z i j)

private theorem caseOne_row_mass_pos {q m N : ℕ}
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (hM : ∀ a i j, 0 ≤ M a i j)
    (z : Fin N → Fin q) (i : Fin m)
    (hi : (wordMatrix M z) i ≠ 0) :
    0 < RowMass ((wordMatrix M z) i) := by
  have hne : RowMass ((wordMatrix M z) i) ≠ 0 := by
    intro hz
    have hzero :
        ∀ j : Fin m, wordMatrix M z i j = 0 := by
      have hh := (Finset.sum_eq_zero_iff_of_nonneg
        (fun j (_ : j ∈ (Finset.univ : Finset (Fin m))) =>
          wordMatrix_nonneg M hM z i j)).mp hz
      exact fun j => hh j (Finset.mem_univ j)
    apply hi
    funext j
    exact hzero j
  exact lt_of_le_of_ne (caseOne_row_mass_nonneg M hM z i) (Ne.symm hne)

private theorem caseOne_logCapital_basis_of_pos {q m N : ℕ}
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (z : Fin N → Fin q) (i : Fin m)
    (hpos : 0 < RowMass ((wordMatrix M z) i)) :
    logCapital M (caseOneBasisRow i) (List.ofFn z) =
      (Real.log (RowMass ((wordMatrix M z) i)) : WithBot ℝ) := by
  change logMass
      (Matrix.vecMul (caseOneBasisRow i)
        (wordMatrixList M (List.ofFn z))) = _
  rw [← wordMatrix_eq_wordMatrixList M z,
    caseOne_basis_action M z i]
  simp [logMass, hpos.ne']

private theorem caseOne_good_intersection_implies_mass {q m N : ℕ}
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (hM : ∀ a i j, 0 ≤ M a i j)
    (α : ℝ) (z : Fin N → Fin q) (i : Fin m)
    (hrisk :
      (wordMatrix M z) i = 0 ∨
        α * (N : ℝ) ≤
          riskCompensator M (caseOneBasis i) (List.ofFn z))
    (hcomp : caseOneBasisCompensated M i (List.ofFn z) ≤
      (((α / 2) * (N : ℝ) : ℝ) : WithBot ℝ)) :
    RowMass ((wordMatrix M z) i) ≤
      Real.exp (-(α / 2) * (N : ℝ)) := by
  by_cases hzero : (wordMatrix M z) i = 0
  · rw [hzero]
    have hzeroMass : RowMass (0 : Fin m → ℝ) = 0 := by
      simp [RowMass]
    rw [hzeroMass]
    exact (Real.exp_pos _).le
  have hpositive := caseOne_row_mass_pos M hM z i hzero
  have hlog := caseOne_logCapital_basis_of_pos M z i hpositive
  have hbasis : caseOneBasisRow i = caseOneBasis i := rfl
  have hcompEq :
      caseOneBasisCompensated M i (List.ofFn z) =
        ((Real.log (RowMass ((wordMatrix M z) i)) : ℝ) : WithBot ℝ) +
          (riskCompensator M (caseOneBasis i) (List.ofFn z) : WithBot ℝ) := by
    unfold caseOneBasisCompensated
    rw [hlog, hbasis]
  have hreal :
      Real.log (RowMass ((wordMatrix M z) i)) +
          riskCompensator M (caseOneBasis i) (List.ofFn z) ≤
        (α / 2) * (N : ℝ) := by
    rw [hcompEq, ← WithBot.coe_add] at hcomp
    exact WithBot.coe_le_coe.mp hcomp
  have hprogress :
      α * (N : ℝ) ≤
        riskCompensator M (caseOneBasis i) (List.ofFn z) :=
    hrisk.resolve_left hzero
  have hlogLe :
      Real.log (RowMass ((wordMatrix M z) i)) ≤
        -(α / 2) * (N : ℝ) := by
    linarith
  calc
    RowMass ((wordMatrix M z) i) =
        Real.exp (Real.log (RowMass ((wordMatrix M z) i))) :=
      (Real.exp_log hpositive).symm
    _ ≤ Real.exp (-(α / 2) * (N : ℝ)) :=
      Real.exp_monotone hlogLe

/-- Claim 3: with a fixed positive exponent, every basis-row mass
decays exponentially on all sufficiently long uniform words except
for a set of probability at most twice the error tolerance.
Bienvenu–Cifuentes–Gimbert (2026), Proposition 29, Claim 3. -/
theorem caseOne_claimThree {q m : ℕ}
    (hq : 0 < q)
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (hM : ∀ a i j, 0 ≤ M a i j)
    (hsf : SuperfairRows M)
    (F : Finset (Fin m)) (hF : F.Nonempty)
    (w : List (Fin q)) (hpseudo : ListPseudoMixes M F w)
    (x : Fin m → ℝ) (hx : HasPosSupport F x)
    (hgeo : ∃ c τ : ℝ, 0 < τ ∧ τ < 1 ∧
      ∀ u : Fin m → ℝ, HasPosSupport F u →
        ∀ k : ℕ, 1 ≤ k →
          HilbertDist F
            (Matrix.vecMul u ((wordMatrixList M w) ^ k)) x ≤ c * τ ^ k)
    (z : List (Fin q))
    (hpos : 0 < wordRisk M (Matrix.vecMul x (wordMatrixList M z)))
    (hreturn : ∀ (i : Fin m) (E : Finset (Fin m)),
      (supportSelector M).Reaches {i} E →
      (supportSelector M).ClosedState E →
      E ≠ ∅ → (supportSelector M).Reaches E F) :
    ∃ α : ℝ, 0 < α ∧
      ∀ η : ℝ, 0 < η →
        ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
          ∀ i : Fin m,
            1 - 2 * η ≤ wordProb N
              (fun z : Fin N → Fin q =>
                ∑ j, wordMatrix M z i j ≤
                  Real.exp (-(α / 2) * (N : ℝ))) := by
  obtain ⟨δ, hδ, h, hstrong⟩ :=
    caseOne_universalRiskWord hq M hM F hF w hpseudo x hx hgeo z hpos
  have hrisk :
      ∀ u : Fin m → ℝ, HasPosSupport F u →
        δ ≤ wordRisk M (Matrix.vecMul u (wordMatrixList M h)) :=
    fun u hu => (hstrong u hu).le
  obtain ⟨ρ₀, hρ₀, hclaimOne⟩ :=
    caseOne_claimOne_finiteWord_of_universalRisk
      hq M hM hsf F hreturn h δ hδ hrisk
  let α : ℝ := δ * ρ₀ / 2
  have hprod : 0 < δ * ρ₀ := mul_pos hδ hρ₀
  have hα : 0 < α := by dsimp [α]; linarith
  have hαBound : α < δ * ρ₀ := by dsimp [α]; linarith
  refine ⟨α, hα, ?_⟩
  intro η hη
  obtain ⟨N₁, hN₁⟩ := hclaimOne α η hαBound hη
  obtain ⟨N₂, hN₂⟩ :=
    caseOne_claimTwo_concentration hq M hM hsf α hα η hη
  refine ⟨max N₁ N₂, ?_⟩
  intro N hN i
  have hOne :
      1 - η ≤ wordProb N
        (fun zz : Fin N → Fin q =>
          ∀ j : Fin m,
            (wordMatrix M zz) j = 0 ∨
              α * (N : ℝ) ≤
                riskCompensator M (caseOneBasis j) (List.ofFn zz)) :=
    hN₁ N ((le_max_left N₁ N₂).trans hN)
  have hTwo :
      1 - η ≤ wordProb N
        (fun zz : Fin N → Fin q =>
          caseOneBasisCompensated M i (List.ofFn zz) ≤
            (((α / 2) * (N : ℝ) : ℝ) : WithBot ℝ)) :=
    hN₂ N ((le_max_right N₁ N₂).trans hN) i
  have hboth :=
    wordProb_and_ge hq
      (fun zz : Fin N → Fin q =>
        ∀ j : Fin m,
          (wordMatrix M zz) j = 0 ∨
            α * (N : ℝ) ≤
              riskCompensator M (caseOneBasis j) (List.ofFn zz))
      (fun zz : Fin N → Fin q =>
        caseOneBasisCompensated M i (List.ofFn zz) ≤
          (((α / 2) * (N : ℝ) : ℝ) : WithBot ℝ))
      η η hOne hTwo
  have hmono :
      wordProb N
        (fun zz : Fin N → Fin q =>
          (∀ j : Fin m,
            (wordMatrix M zz) j = 0 ∨
              α * (N : ℝ) ≤
                riskCompensator M (caseOneBasis j) (List.ofFn zz)) ∧
          caseOneBasisCompensated M i (List.ofFn zz) ≤
            (((α / 2) * (N : ℝ) : ℝ) : WithBot ℝ)) ≤
      wordProb N
        (fun zz : Fin N → Fin q =>
          RowMass ((wordMatrix M zz) i) ≤
            Real.exp (-(α / 2) * (N : ℝ))) := by
    apply wordProb_mono hq
    intro zz hzz
    exact caseOne_good_intersection_implies_mass M hM α zz i
      (hzz.1 i) hzz.2
  change 1 - 2 * η ≤ wordProb N
    (fun zz : Fin N → Fin q =>
      RowMass ((wordMatrix M zz) i) ≤
        Real.exp (-(α / 2) * (N : ℝ)))
  calc
    1 - 2 * η = 1 - (η + η) := by ring
    _ ≤ wordProb N
        (fun zz : Fin N → Fin q =>
          (∀ j : Fin m,
            (wordMatrix M zz) j = 0 ∨
              α * (N : ℝ) ≤
                riskCompensator M (caseOneBasis j) (List.ofFn zz)) ∧
          caseOneBasisCompensated M i (List.ofFn zz) ≤
            (((α / 2) * (N : ℝ) : ℝ) : WithBot ℝ)) := hboth
    _ ≤ _ := hmono

/-- Claim 4: one exponent works for all nonnegative starting rows
at every sufficiently large length with probability at least one
minus the requested error.
Bienvenu–Cifuentes–Gimbert (2026), Proposition 29, Claim 4. -/
theorem caseOne_claimFour {q m : ℕ}
    (hq : 0 < q)
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (hM : ∀ a i j, 0 ≤ M a i j)
    (hsf : SuperfairRows M)
    (F : Finset (Fin m)) (hF : F.Nonempty)
    (w : List (Fin q)) (hpseudo : ListPseudoMixes M F w)
    (x : Fin m → ℝ) (hx : HasPosSupport F x)
    (hgeo : ∃ c τ : ℝ, 0 < τ ∧ τ < 1 ∧
      ∀ u : Fin m → ℝ, HasPosSupport F u →
        ∀ k : ℕ, 1 ≤ k →
          HilbertDist F
            (Matrix.vecMul u ((wordMatrixList M w) ^ k)) x ≤ c * τ ^ k)
    (z : List (Fin q))
    (hpos : 0 < wordRisk M (Matrix.vecMul x (wordMatrixList M z)))
    (hreturn : ∀ (i : Fin m) (E : Finset (Fin m)),
      (supportSelector M).Reaches {i} E →
      (supportSelector M).ClosedState E →
      E ≠ ∅ → (supportSelector M).Reaches E F) :
    ∃ α : ℝ, 0 < α ∧
      ∀ η : ℝ, 0 < η →
        ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
          1 - η ≤ wordProb N
            (fun zz : Fin N → Fin q =>
              ∀ v : Fin m → ℝ, NonnegRow v →
                RowMass (Matrix.vecMul v (wordMatrix M zz)) ≤
                  Real.exp (-(α / 2) * (N : ℝ)) * RowMass v) := by
  obtain ⟨α, hα, hclaimThree⟩ :=
    caseOne_claimThree hq M hM hsf F hF
      w hpseudo x hx hgeo z hpos hreturn
  refine ⟨α, hα, ?_⟩
  intro η hη
  let t : ℝ := η / (2 * ((m : ℝ) + 1))
  have ht : 0 < t := by
    dsimp [t]
    positivity
  obtain ⟨N₀, hN₀⟩ := hclaimThree t ht
  refine ⟨N₀, ?_⟩
  intro N hN
  let c : ℝ := Real.exp (-(α / 2) * (N : ℝ))
  have hc : 0 ≤ c := (Real.exp_pos _).le
  have hBasis (i : Fin m) :
      1 - 2 * t ≤ wordProb N
        (fun zz : Fin N → Fin q =>
          ∑ j, wordMatrix M zz i j ≤ c) :=
    hN₀ N hN i
  have hUnion :=
    caseOne_all_rows_of_basis hq M hM N c (2 * t) hc hBasis
  have herror : (m : ℝ) * (2 * t) ≤ η := by
    have hidentity : (2 * t) * ((m : ℝ) + 1) = η := by
      have hden : ((m : ℝ) + 1) ≠ 0 := by positivity
      dsimp [t]
      field_simp [hden]
    have hnonneg : 0 ≤ 2 * t := by positivity
    nlinarith
  change 1 - η ≤ wordProb N
    (fun zz : Fin N → Fin q =>
      ∀ v : Fin m → ℝ, NonnegRow v →
        ∑ j, Matrix.vecMul v (wordMatrix M zz) j ≤
          c * ∑ i, v i)
  calc
    1 - η ≤ 1 - (m : ℝ) * (2 * t) := by linarith
    _ ≤ _ := hUnion

/-- Positive uniform-word probability forces a witness word at that
exact length, including the empty word.
Bienvenu–Cifuentes–Gimbert (2026), Proposition 29, Claim 4. -/
theorem caseOne_wordProb_positive_exists {q N : ℕ}
    (P : (Fin N → Fin q) → Prop)
    (hpos : 0 < wordProb N P) :
    ∃ z : Fin N → Fin q, P z := by
  classical
  by_contra hnone
  have hfalse (z : Fin N → Fin q) : ¬ P z := by
    intro hz
    exact hnone ⟨z, hz⟩
  have hzprob : wordProb N P = 0 := by
    simp [wordProb, hfalse]
  linarith

/-- A single word contracting the mass of every nonnegative row by
a strict factor leaves no positive-mass stable row. Consequently,
all nonnegative capital is live capital.
Bienvenu–Cifuentes–Gimbert (2026), Proposition 29, Claim 4. -/
theorem caseOne_stable_mass_zero {q m N : ℕ}
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (z : Fin N → Fin q) (c : ℝ) (hc : c < 1)
    (hcontract :
      ∀ v : Fin m → ℝ, NonnegRow v →
        RowMass (Matrix.vecMul v (wordMatrix M z)) ≤
          c * RowMass v) :
    (∀ s : Fin m → ℝ, StableRow M s → RowMass s = 0) ∧
      (∀ v : Fin m → ℝ, NonnegRow v →
        rowLive M v = RowMass v) := by
  have hstable (s : Fin m → ℝ) (hs : StableRow M s) :
      RowMass s = 0 := by
    have hsMass : 0 ≤ RowMass s :=
      Finset.sum_nonneg (fun i _ => hs.1 i)
    have hsame : RowMass (Matrix.vecMul s (wordMatrix M z)) =
        RowMass s := hs.2 N z
    have hupper := hcontract s hs.1
    rw [hsame] at hupper
    have hfactor : 0 < 1 - c := sub_pos.mpr hc
    have hzero : RowMass s ≤ 0 := by
      by_contra hnot
      have hp : 0 < RowMass s := lt_of_not_ge hnot
      have hm : 0 < (1 - c) * RowMass s := mul_pos hfactor hp
      nlinarith
    exact le_antisymm hzero hsMass
  refine ⟨hstable, ?_⟩
  intro v hv
  have hs : StableRow M (maxStableSubvector M v hv) :=
    ((stableMax_exists M v hv).choose_spec).1
  have hsMass : RowMass (maxStableSubvector M v hv) = 0 :=
    hstable _ hs
  calc
    rowLive M v =
        RowMass (fun i => v i - maxStableSubvector M v hv i) :=
      rowLive_eq_residualMass M v hv
    _ = RowMass v - RowMass (maxStableSubvector M v hv) := by
      simp only [RowMass, Finset.sum_sub_distrib]
    _ = RowMass v := by rw [hsMass, sub_zero]

private theorem caseOne_row_nonneg {q m N : ℕ}
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (hM : ∀ a i j, 0 ≤ M a i j)
    (z : Fin N → Fin q)
    (v : Fin m → ℝ) (hv : NonnegRow v) :
    NonnegRow (Matrix.vecMul v (wordMatrix M z)) := by
  intro j
  change 0 ≤ ∑ i : Fin m, v i * wordMatrix M z i j
  exact Finset.sum_nonneg (fun i _ =>
    mul_nonneg (hv i) (wordMatrix_nonneg M hM z i j))

private theorem caseOne_rowLive_le_mass {q m : ℕ}
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (v : Fin m → ℝ) (hv : NonnegRow v) :
    rowLive M v ≤ RowMass v := by
  let s : Fin m → ℝ := maxStableSubvector M v hv
  have hs : StableRow M s :=
    ((stableMax_exists M v hv).choose_spec).1
  have hsMass : 0 ≤ RowMass s :=
    Finset.sum_nonneg (fun i _ => hs.1 i)
  calc
    rowLive M v = RowMass v - RowMass s := by
      rw [rowLive_eq_residualMass M v hv]
      simp only [RowMass, Finset.sum_sub_distrib]
      rfl
    _ ≤ RowMass v := by linarith

/-- The positive-risk alternative has a fixed exponential bound on
live capital for all nonnegative rows on all sufficiently large
uniform words, at probability at least one minus any positive error.
Bienvenu–Cifuentes–Gimbert (2026), Proposition 29, Case 1. -/
theorem caseOne_conclusion {q m : ℕ}
    (hq : 0 < q)
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (hM : ∀ a i j, 0 ≤ M a i j)
    (hsf : SuperfairRows M)
    (F : Finset (Fin m)) (hF : F.Nonempty)
    (w : List (Fin q)) (hpseudo : ListPseudoMixes M F w)
    (x : Fin m → ℝ) (hx : HasPosSupport F x)
    (hgeo : ∃ c τ : ℝ, 0 < τ ∧ τ < 1 ∧
      ∀ u : Fin m → ℝ, HasPosSupport F u →
        ∀ k : ℕ, 1 ≤ k →
          HilbertDist F
            (Matrix.vecMul u ((wordMatrixList M w) ^ k)) x ≤ c * τ ^ k)
    (z : List (Fin q))
    (hpos : 0 < wordRisk M (Matrix.vecMul x (wordMatrixList M z)))
    (hreturn : ∀ (i : Fin m) (E : Finset (Fin m)),
      (supportSelector M).Reaches {i} E →
      (supportSelector M).ClosedState E →
      E ≠ ∅ → (supportSelector M).Reaches E F) :
    ∃ β : ℝ, 0 < β ∧
      ∀ η : ℝ, 0 < η →
        ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
          1 - η ≤ wordProb N
            (fun zz : Fin N → Fin q =>
              ∀ v : Fin m → ℝ, NonnegRow v →
                rowLive M (Matrix.vecMul v (wordMatrix M zz)) ≤
                  Real.exp (-β * (N : ℝ)) * rowLive M v) := by
  obtain ⟨α, hα, hclaimFour⟩ :=
    caseOne_claimFour hq M hM hsf F hF
      w hpseudo x hx hgeo z hpos hreturn
  let β : ℝ := α / 2
  have hβ : 0 < β := by dsimp [β]; linarith
  obtain ⟨N₀, hN₀⟩ :=
    hclaimFour (1 / 2) (by norm_num : (0 : ℝ) < 1 / 2)
  let T : ℕ := max N₀ 1
  have hT : N₀ ≤ T := le_max_left N₀ 1
  have hTpos : 0 < T :=
    lt_of_lt_of_le (by decide : 0 < 1) (le_max_right N₀ 1)
  have hposProb :
      0 < wordProb T
        (fun zz : Fin T → Fin q =>
          ∀ v : Fin m → ℝ, NonnegRow v →
            RowMass (Matrix.vecMul v (wordMatrix M zz)) ≤
              Real.exp (-(α / 2) * (T : ℝ)) * RowMass v) :=
    lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 - 1 / 2) (hN₀ T hT)
  obtain ⟨good, hgood⟩ :=
    caseOne_wordProb_positive_exists _ hposProb
  have hTreal : (0 : ℝ) < (T : ℝ) := by exact_mod_cast hTpos
  have hexpLt : Real.exp (-(α / 2) * (T : ℝ)) < 1 := by
    have hnegative : -(α / 2) * (T : ℝ) < 0 := by
      have hh : 0 < (α / 2) * (T : ℝ) :=
        mul_pos (by linarith) hTreal
      linarith
    calc
      Real.exp (-(α / 2) * (T : ℝ)) <
          Real.exp 0 := Real.exp_strictMono hnegative
      _ = 1 := Real.exp_zero
  obtain ⟨_hzero, hallLive⟩ :=
    caseOne_stable_mass_zero M good
      (Real.exp (-(α / 2) * (T : ℝ))) hexpLt hgood
  refine ⟨β, hβ, ?_⟩
  intro η hη
  obtain ⟨Nη, hNη⟩ := hclaimFour η hη
  refine ⟨Nη, ?_⟩
  intro N hN
  have hmono :
      wordProb N
        (fun zz : Fin N → Fin q =>
          ∀ v : Fin m → ℝ, NonnegRow v →
            RowMass (Matrix.vecMul v (wordMatrix M zz)) ≤
              Real.exp (-(α / 2) * (N : ℝ)) * RowMass v) ≤
      wordProb N
        (fun zz : Fin N → Fin q =>
          ∀ v : Fin m → ℝ, NonnegRow v →
            rowLive M (Matrix.vecMul v (wordMatrix M zz)) ≤
              Real.exp (-β * (N : ℝ)) * rowLive M v) := by
    apply wordProb_mono hq
    intro zz hzz v hv
    have hafter : NonnegRow (Matrix.vecMul v (wordMatrix M zz)) :=
      caseOne_row_nonneg M hM zz v hv
    calc
      rowLive M (Matrix.vecMul v (wordMatrix M zz)) ≤
          RowMass (Matrix.vecMul v (wordMatrix M zz)) :=
        caseOne_rowLive_le_mass M _ hafter
      _ ≤ Real.exp (-(α / 2) * (N : ℝ)) * RowMass v :=
        hzz v hv
      _ = Real.exp (-β * (N : ℝ)) * rowLive M v := by
        rw [hallLive v hv]
  exact (hNη N hN).trans hmono

end Agafonov

#print axioms Agafonov.caseOne_universalRiskWord
#print axioms Agafonov.caseOne_claimThree
#print axioms Agafonov.caseOne_claimFour
#print axioms Agafonov.caseOne_wordProb_positive_exists
#print axioms Agafonov.caseOne_stable_mass_zero
#print axioms Agafonov.caseOne_conclusion
