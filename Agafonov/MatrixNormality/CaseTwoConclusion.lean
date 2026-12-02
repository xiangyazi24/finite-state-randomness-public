import Agafonov.MatrixNormality.CaseTwoClaimFiveRate
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The Case Two finite-word conclusion

The maximal inequality controls row mass. Intersecting its high-probability
event with the relative Live estimate of Claim 5 gives the absolute
basis-row estimate of Claim 6. The finite basis-to-all-row argument
and absorption of a fixed prefactor then prove Claims 7–9.
-/

namespace Agafonov

open Filter Topology
open scoped BigOperators

private theorem caseTwoConclusion_wordProb_mono {q N : ℕ} (hq : 0 < q)
    {P Q : (Fin N → Fin q) → Prop} (hPQ : ∀ z, P z → Q z) :
    wordProb N P ≤ wordProb N Q := by
  classical
  have hsubset :
      (Finset.univ.filter P) ⊆ (Finset.univ.filter Q) := by
    intro z hz
    exact Finset.mem_filter.mpr
      ⟨(Finset.mem_filter.mp hz).1, hPQ z (Finset.mem_filter.mp hz).2⟩
  have hcard :
      ((Finset.univ.filter P).card : ℝ) ≤
        ((Finset.univ.filter Q).card : ℝ) := by
    exact_mod_cast Finset.card_le_card hsubset
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  unfold wordProb
  exact div_le_div_of_nonneg_right hcard (pow_pos hqR N).le

private theorem caseTwoConclusion_wordProb_complement {q N : ℕ} (hq : 0 < q)
    (P : (Fin N → Fin q) → Prop) :
    wordProb N (fun z => ¬ P z) = 1 - wordProb N P := by
  classical
  have hNat :
      (Finset.univ.filter P).card +
        (Finset.univ.filter fun z => ¬ P z).card = q ^ N := by
    simpa using
      (Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Fin N → Fin q))) P)
  have hcard :
      ((Finset.univ.filter P).card : ℝ) +
        ((Finset.univ.filter fun z => ¬ P z).card : ℝ) =
          (q : ℝ) ^ N := by
    exact_mod_cast hNat
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hden : (q : ℝ) ^ N ≠ 0 := (pow_pos hqR N).ne'
  unfold wordProb
  rw [eq_sub_iff_add_eq, ← add_div, div_eq_one_iff_eq hden, add_comm]
  convert hcard

private theorem caseTwoConclusion_wordProb_inter {q N : ℕ} (hq : 0 < q)
    (P Q : (Fin N → Fin q) → Prop)
    (δ ε : ℝ)
    (hP : 1 - δ ≤ wordProb N P)
    (hQ : 1 - ε ≤ wordProb N Q) :
    1 - (δ + ε) ≤ wordProb N (fun z => P z ∧ Q z) := by
  classical
  let U : Finset (Fin N → Fin q) := Finset.univ
  let S : Finset (Fin N → Fin q) :=
    U.filter (fun z => ¬ (P z ∧ Q z))
  let A : Finset (Fin N → Fin q) := U.filter (fun z => ¬ P z)
  let B : Finset (Fin N → Fin q) := U.filter (fun z => ¬ Q z)
  have hsub : S ⊆ A ∪ B := by
    intro z hz
    have hn := (Finset.mem_filter.mp hz).2
    have hzU := (Finset.mem_filter.mp hz).1
    by_cases hp : P z
    · have hq : ¬ Q z := by
        intro hq
        exact hn ⟨hp, hq⟩
      exact Finset.mem_union_right A
        (Finset.mem_filter.mpr ⟨hzU, hq⟩)
    · exact Finset.mem_union_left B
        (Finset.mem_filter.mpr ⟨hzU, hp⟩)
  have hcard : (S.card : ℝ) ≤ (A.card : ℝ) + (B.card : ℝ) := by
    exact_mod_cast
      ((Finset.card_le_card hsub).trans (Finset.card_union_le A B))
  have hden : (0 : ℝ) < (q : ℝ) ^ N := by
    exact pow_pos (by exact_mod_cast hq) N
  have hbad :
      wordProb N (fun z => ¬ (P z ∧ Q z)) ≤
        wordProb N (fun z => ¬ P z) +
          wordProb N (fun z => ¬ Q z) := by
    unfold wordProb
    rw [← add_div]
    refine div_le_div_of_nonneg_right ?_ hden.le
    refine le_trans (le_of_eq ?_) (hcard.trans (le_of_eq ?_))
    · dsimp only [S, U]
      congr
    · dsimp only [A, B, U]
      congr
  rw [caseTwoConclusion_wordProb_complement hq
        (fun z => P z ∧ Q z),
      caseTwoConclusion_wordProb_complement hq P,
      caseTwoConclusion_wordProb_complement hq Q] at hbad
  linarith

private theorem caseTwoConclusion_listMatrix_snoc {q m : ℕ}
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (w : List (Fin q)) (a : Fin q) :
    wordMatrixList M (w ++ [a]) = wordMatrixList M w * M a := by
  simp [wordMatrixList, List.map_append, List.prod_append]

private theorem caseTwoConclusion_listRow_nonneg {q m : ℕ}
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (hM : ∀ a i j, 0 ≤ M a i j)
    (v : Fin m → ℝ) (hv : NonnegRow v)
    (w : List (Fin q)) :
    NonnegRow (Matrix.vecMul v (wordMatrixList M w)) := by
  have hW : ∀ i j, 0 ≤ wordMatrixList M w i j := by
    intro i j
    have hh := wordMatrix_nonneg M hM w.get i j
    rw [wordMatrix_eq_wordMatrixList, List.ofFn_get] at hh
    exact hh
  intro j
  change 0 ≤ ∑ i : Fin m, v i * wordMatrixList M w i j
  exact Finset.sum_nonneg
    (fun i _ => mul_nonneg (hv i) (hW i j))

/-- The row-mass process of a nonnegative initial row is a
nonnegative uniform-letter supermartingale.
Bienvenu–Cifuentes–Gimbert (2026), Proposition 30, Claim 6. -/
theorem caseTwo_mass_supermartingale {q m : ℕ}
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (hM : ∀ a i j, 0 ≤ M a i j)
    (hsf : SuperfairRows M)
    (v : Fin m → ℝ) (hv : NonnegRow v) :
    IsWordSupermartingale
      (fun w => RowMass (Matrix.vecMul v (wordMatrixList M w))) := by
  intro w
  let u : Fin m → ℝ := Matrix.vecMul v (wordMatrixList M w)
  have hu : NonnegRow u :=
    caseTwoConclusion_listRow_nonneg M hM v hv w
  change (∑ a : Fin q, RowMass
      (Matrix.vecMul v (wordMatrixList M (w ++ [a])))) ≤
    (q : ℝ) * RowMass u
  calc
    (∑ a : Fin q, RowMass
        (Matrix.vecMul v (wordMatrixList M (w ++ [a])))) =
      ∑ a : Fin q, RowMass (Matrix.vecMul u (M a)) := by
        apply Finset.sum_congr rfl
        intro a _
        rw [caseTwoConclusion_listMatrix_snoc,
          ← Matrix.vecMul_vecMul]
    _ ≤ (q : ℝ) * RowMass u := hsf u hu

private theorem caseTwoConclusion_mass_nonneg {q m : ℕ}
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (hM : ∀ a i j, 0 ≤ M a i j)
    (v : Fin m → ℝ) (hv : NonnegRow v) (w : List (Fin q)) :
    0 ≤ RowMass (Matrix.vecMul v (wordMatrixList M w)) := by
  change 0 ≤ ∑ j : Fin m,
    Matrix.vecMul v (wordMatrixList M w) j
  exact Finset.sum_nonneg
    (fun j _ => caseTwoConclusion_listRow_nonneg M hM v hv w j)

/-- Claim 6's row-mass bound: with initial capital one, the
final mass exceeds the reciprocal of η with probability at most η.
Bienvenu–Cifuentes–Gimbert (2026), Proposition 30, Claim 6. -/
theorem caseTwo_claimSix_mass_bound {q m : ℕ} (hq : 0 < q)
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (hM : ∀ a i j, 0 ≤ M a i j)
    (hsf : SuperfairRows M)
    (v : Fin m → ℝ) (hv : NonnegRow v)
    (hvMass : RowMass v = 1)
    (η : ℝ) (hη : 0 < η) (N : ℕ) :
    1 - η ≤ wordProb N
      (fun z : Fin N → Fin q =>
        RowMass (Matrix.vecMul v (wordMatrix M z)) ≤ 1 / η) := by
  classical
  let D : List (Fin q) → ℝ :=
    fun w => RowMass (Matrix.vecMul v (wordMatrixList M w))
  let C : ℝ := η⁻¹
  have hC : 0 < C := inv_pos.mpr hη
  have hsm : IsWordSupermartingale D :=
    caseTwo_mass_supermartingale M hM hsf v hv
  have hnn : ∀ w, 0 ≤ D w :=
    caseTwoConclusion_mass_nonneg M hM v hv
  have hroot : D [] = 1 := by
    simp only [D, wordMatrixList, List.map_nil,
      List.prod_nil, Matrix.vecMul_one, hvMass]
  have hlast (z : Fin N → Fin q) :
      D (wordPrefix z N) =
        RowMass (Matrix.vecMul v (wordMatrix M z)) := by
    change RowMass (Matrix.vecMul v
      (wordMatrixList M ((List.ofFn z).take N))) = _
    rw [show (List.ofFn z).take N = List.ofFn z by simp]
    rw [← wordMatrix_eq_wordMatrixList]
  have hbad :
      wordProb N
        (fun z : Fin N → Fin q =>
          C ≤ RowMass (Matrix.vecMul v (wordMatrix M z))) ≤ η := by
    calc
      _ ≤ wordProb N
        (fun z : Fin N → Fin q =>
          ∃ k ≤ N, C ≤ D (wordPrefix z k)) :=
        caseTwoConclusion_wordProb_mono hq
          (fun z hz => ⟨N, le_rfl, by rw [hlast z]; exact hz⟩)
      _ ≤ min 1 (D [] / C) :=
        wordSupermartingale_maximal hq D hsm hnn C hC N
      _ ≤ D [] / C := min_le_right _ _
      _ = η := by
        rw [hroot]
        simp only [C, one_div, inv_inv]
  have hcomplement :
      1 - η ≤ wordProb N
        (fun z : Fin N → Fin q =>
          ¬ C ≤ RowMass (Matrix.vecMul v (wordMatrix M z))) := by
    rw [caseTwoConclusion_wordProb_complement hq]
    linarith
  have hgood : 1 - η ≤ wordProb N
      (fun z : Fin N → Fin q =>
        RowMass (Matrix.vecMul v (wordMatrix M z)) ≤ C) :=
    hcomplement.trans (caseTwoConclusion_wordProb_mono hq
      (fun z hz => le_of_lt (lt_of_not_ge hz)))
  simpa only [C, one_div] using hgood

private theorem caseTwoConclusion_basis_nonneg {m : ℕ} (i : Fin m) :
    NonnegRow (fun j : Fin m => if j = i then (1 : ℝ) else 0) := by
  intro j
  by_cases h : j = i <;> simp [h]

private theorem caseTwoConclusion_basis_mass {m : ℕ} (i : Fin m) :
    RowMass (fun j : Fin m => if j = i then (1 : ℝ) else 0) = 1 := by
  classical
  simp [RowMass]

private theorem caseTwoConclusion_basis_action {m : ℕ}
    (W : Matrix (Fin m) (Fin m) ℝ) (i : Fin m) :
    Matrix.vecMul (fun j : Fin m => if j = i then (1 : ℝ) else 0) W =
      W i := by
  classical
  funext j
  simp [Matrix.vecMul, dotProduct]

/-- At one fixed word length, Claim 5 and the maximal mass
bound imply the absolute basis-row estimate of Claim 6.
Bienvenu–Cifuentes–Gimbert (2026), Proposition 30, Claim 6. -/
private theorem caseTwoConclusion_basis_bound {q m N : ℕ}
    (hq : 0 < q)
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (hM : ∀ a i j, 0 ≤ M a i j)
    (hsf : SuperfairRows M)
    (α η : ℝ) (hη : 0 < η)
    (hrelative : 1 - η ≤ wordProb N
      (fun z : Fin N → Fin q =>
        ∀ i : Fin m,
          rowLive M ((wordMatrix M z) i) ≤
            Real.exp (-α * (N : ℝ)) *
              RowMass ((wordMatrix M z) i)))
    (i : Fin m) :
    1 - 2 * η ≤ wordProb N
      (fun z : Fin N → Fin q =>
        rowLive M ((wordMatrix M z) i) ≤
          η⁻¹ * Real.exp (-α * (N : ℝ))) := by
  have hmass :
      1 - η ≤ wordProb N (fun z : Fin N → Fin q =>
        RowMass ((wordMatrix M z) i) ≤ η⁻¹) := by
    have h :=
      caseTwo_claimSix_mass_bound hq M hM hsf
        (fun j : Fin m => if j = i then (1 : ℝ) else 0)
        (caseTwoConclusion_basis_nonneg i)
        (caseTwoConclusion_basis_mass i) η hη N
    simpa only [caseTwoConclusion_basis_action, one_div] using h
  have hrelativeI :
      1 - η ≤ wordProb N (fun z : Fin N → Fin q =>
        rowLive M ((wordMatrix M z) i) ≤
          Real.exp (-α * (N : ℝ)) *
            RowMass ((wordMatrix M z) i)) :=
    hrelative.trans (caseTwoConclusion_wordProb_mono hq
      (fun _ hz => hz i))
  have hinter :
      1 - (η + η) ≤ wordProb N (fun z : Fin N → Fin q =>
        RowMass ((wordMatrix M z) i) ≤ η⁻¹ ∧
        rowLive M ((wordMatrix M z) i) ≤
          Real.exp (-α * (N : ℝ)) *
            RowMass ((wordMatrix M z) i)) :=
    caseTwoConclusion_wordProb_inter hq _ _ η η hmass hrelativeI
  have hresult :
      1 - (η + η) ≤ wordProb N (fun z : Fin N → Fin q =>
        rowLive M ((wordMatrix M z) i) ≤
          η⁻¹ * Real.exp (-α * (N : ℝ))) :=
    hinter.trans (caseTwoConclusion_wordProb_mono hq
      (fun z hz => by
        calc
          rowLive M ((wordMatrix M z) i) ≤
              Real.exp (-α * (N : ℝ)) *
                RowMass ((wordMatrix M z) i) := hz.2
          _ ≤ Real.exp (-α * (N : ℝ)) * η⁻¹ :=
            mul_le_mul_of_nonneg_left hz.1 (Real.exp_nonneg _)
          _ = η⁻¹ * Real.exp (-α * (N : ℝ)) := mul_comm _ _))
  simpa only [two_mul] using hresult

/-- Claim 6: at all sufficiently large lengths, each basis row
has small absolute Live capital with probability at least 1-2η.
The required input is the finite-word relative estimate of Claim 5.
Bienvenu–Cifuentes–Gimbert (2026), Proposition 30, Claim 6. -/
theorem caseTwo_claimSix_eventual {q m : ℕ} (hq : 0 < q)
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (hM : ∀ a i j, 0 ≤ M a i j)
    (hsf : SuperfairRows M)
    (α : ℝ)
    (hrelative : ∀ η : ℝ, 0 < η →
      ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
        1 - η ≤ wordProb N
          (fun z : Fin N → Fin q =>
            ∀ i : Fin m,
              rowLive M ((wordMatrix M z) i) ≤
                Real.exp (-α * (N : ℝ)) *
                  RowMass ((wordMatrix M z) i))) :
    ∀ η : ℝ, 0 < η →
      ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
        ∀ i : Fin m,
          1 - 2 * η ≤ wordProb N
            (fun z : Fin N → Fin q =>
              rowLive M ((wordMatrix M z) i) ≤
                η⁻¹ * Real.exp (-α * (N : ℝ))) := by
  intro η hη
  obtain ⟨N₀, hN₀⟩ := hrelative η hη
  refine ⟨N₀, ?_⟩
  intro N hN i
  exact caseTwoConclusion_basis_bound hq M hM hsf α η hη (hN₀ N hN) i



private theorem caseTwoConclusion_absorb_prefactor
    (α : ℝ) (hα : 0 < α) (C : ℝ) :
    ∀ᶠ N : ℕ in atTop,
      C * Real.exp (-α * (N : ℝ)) ≤
        Real.exp (-(α / 2) * (N : ℝ)) := by
  have hhalf : 0 < α / 2 := by positivity
  have hscale :
      Tendsto (fun N : ℕ => (α / 2) * (N : ℝ))
        atTop atTop :=
    (tendsto_const_mul_atTop_of_pos hhalf).mpr
      tendsto_natCast_atTop_atTop
  have hexp :
      Tendsto
        (fun N : ℕ => Real.exp (-((α / 2) * (N : ℝ))))
        atTop (𝓝 (0 : ℝ)) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp hscale
  have hlimit :
      Tendsto
        (fun N : ℕ => C * Real.exp (-(α / 2) * (N : ℝ)))
        atTop (𝓝 (0 : ℝ)) := by
    simpa only [mul_zero, neg_mul] using
      (tendsto_const_nhds (x := C)).mul hexp
  have hsmall :
      ∀ᶠ N : ℕ in atTop,
        C * Real.exp (-(α / 2) * (N : ℝ)) ≤ 1 :=
    hlimit.eventually (eventually_le_nhds (by norm_num : (0 : ℝ) < 1))
  filter_upwards [hsmall] with N hN
  have hsplit :
      Real.exp (-α * (N : ℝ)) =
        Real.exp (-(α / 2) * (N : ℝ)) *
          Real.exp (-(α / 2) * (N : ℝ)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [hsplit]
  calc
    C * (Real.exp (-(α / 2) * (N : ℝ)) *
      Real.exp (-(α / 2) * (N : ℝ))) =
        (C * Real.exp (-(α / 2) * (N : ℝ))) *
          Real.exp (-(α / 2) * (N : ℝ)) := by ring
    _ ≤ 1 * Real.exp (-(α / 2) * (N : ℝ)) :=
      mul_le_mul_of_nonneg_right hN (Real.exp_nonneg _)
    _ = Real.exp (-(α / 2) * (N : ℝ)) := one_mul _

/-- The finite-word relative basis estimate implies a uniform
exponential Live-to-Live estimate with half the original rate.
Bienvenu–Cifuentes–Gimbert (2026), Proposition 30, Claims 7–9. -/
private theorem caseTwoConclusion_of_relative_rate {q m : ℕ}
    (hq : 0 < q)
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (hM : ∀ a i j, 0 ≤ M a i j)
    (hsf : SuperfairRows M)
    (α : ℝ) (hα : 0 < α)
    (hrelative : ∀ η : ℝ, 0 < η →
      ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
        1 - η ≤ wordProb N
          (fun z : Fin N → Fin q =>
            ∀ i : Fin m,
              rowLive M ((wordMatrix M z) i) ≤
                Real.exp (-α * (N : ℝ)) *
                  RowMass ((wordMatrix M z) i))) :
    ∃ β : ℝ, 0 < β ∧
      ∀ η : ℝ, 0 < η →
        ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
          1 - η ≤ wordProb N
            (fun z : Fin N → Fin q =>
              ∀ v : Fin m → ℝ, NonnegRow v →
                rowLive M (Matrix.vecMul v (wordMatrix M z)) ≤
                  Real.exp (-β * (N : ℝ)) * rowLive M v) := by
  let β : ℝ := α / 2
  have hβ : 0 < β := by dsimp [β]; positivity
  refine ⟨β, hβ, ?_⟩
  intro η hη
  let δ : ℝ := η / (4 * ((m : ℝ) + 1))
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hden : 0 < 4 * ((m : ℝ) + 1) := by positivity
  have hδ : 0 < δ := div_pos hη hden
  have hδIdentity :
      δ * (4 * ((m : ℝ) + 1)) = η := by
    dsimp [δ]
    exact div_mul_cancel₀ η hden.ne'
  have herr : (m : ℝ) * (2 * δ) ≤ η := by
    nlinarith [mul_nonneg hm hδ.le]
  obtain ⟨Nrelative, hNrelative⟩ := hrelative δ hδ
  have hEvent :
      ∀ᶠ N : ℕ in atTop,
        δ⁻¹ * Real.exp (-α * (N : ℝ)) ≤
          Real.exp (-β * (N : ℝ)) :=
    caseTwoConclusion_absorb_prefactor α hα δ⁻¹
  obtain ⟨Nexp, hNexp⟩ := eventually_atTop.mp hEvent
  refine ⟨max Nrelative Nexp, ?_⟩
  intro N hN
  have hNrel : Nrelative ≤ N :=
    (le_max_left Nrelative Nexp).trans hN
  have hNlarge : Nexp ≤ N :=
    (le_max_right Nrelative Nexp).trans hN
  let C : ℝ := δ⁻¹ * Real.exp (-α * (N : ℝ))
  have hC : 0 ≤ C := by
    dsimp [C]
    positivity
  have hbasis (i : Fin m) :
      1 - 2 * δ ≤ wordProb N
        (fun z : Fin N → Fin q =>
          rowLive M ((wordMatrix M z) i) ≤ C) :=
    caseTwoConclusion_basis_bound hq M hM hsf α δ hδ
      (hNrelative N hNrel) i
  have hsimultaneous :
      1 - (m : ℝ) * (2 * δ) ≤
        wordProb N (fun z : Fin N → Fin q =>
          ∀ v : Fin m → ℝ, NonnegRow v →
            rowLive M (Matrix.vecMul v (wordMatrix M z)) ≤
              C * rowLive M v) :=
    caseTwo_claimNine_probability_of_basis hq M hM C (2 * δ) hC hbasis
  have hCbound :
      C ≤ Real.exp (-β * (N : ℝ)) :=
    hNexp N hNlarge
  have hmono :
      wordProb N (fun z : Fin N → Fin q =>
        ∀ v : Fin m → ℝ, NonnegRow v →
          rowLive M (Matrix.vecMul v (wordMatrix M z)) ≤
            C * rowLive M v) ≤
      wordProb N (fun z : Fin N → Fin q =>
        ∀ v : Fin m → ℝ, NonnegRow v →
          rowLive M (Matrix.vecMul v (wordMatrix M z)) ≤
            Real.exp (-β * (N : ℝ)) * rowLive M v) :=
    caseTwoConclusion_wordProb_mono hq (fun z hz v hv => by
      calc
        rowLive M (Matrix.vecMul v (wordMatrix M z)) ≤
            C * rowLive M v := hz v hv
        _ ≤ Real.exp (-β * (N : ℝ)) * rowLive M v :=
          mul_le_mul_of_nonneg_right hCbound (rowLive_nonneg M v hv))
  calc
    1 - η ≤ 1 - (m : ℝ) * (2 * δ) := by linarith
    _ ≤ wordProb N (fun z : Fin N → Fin q =>
      ∀ v : Fin m → ℝ, NonnegRow v →
        rowLive M (Matrix.vecMul v (wordMatrix M z)) ≤
          C * rowLive M v) := hsimultaneous
    _ ≤ wordProb N (fun z : Fin N → Fin q =>
      ∀ v : Fin m → ℝ, NonnegRow v →
        rowLive M (Matrix.vecMul v (wordMatrix M z)) ≤
          Real.exp (-β * (N : ℝ)) * rowLive M v) := hmono

/-- Claims 7–9 of Case 2: one fixed positive rate works for every
nonnegative initial row, with probability tending to one as the word
length grows. Bienvenu–Cifuentes–Gimbert (2026), Proposition 30. -/
theorem caseTwo_claimNine_conclusion {q m : ℕ}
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
    ∃ β : ℝ, 0 < β ∧
      ∀ η : ℝ, 0 < η →
        ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
          1 - η ≤ wordProb N
            (fun z : Fin N → Fin q =>
              ∀ v : Fin m → ℝ, NonnegRow v →
                rowLive M (Matrix.vecMul v (wordMatrix M z)) ≤
                  Real.exp (-β * (N : ℝ)) * rowLive M v) := by
  obtain ⟨α, hα, hrate⟩ :=
    caseTwo_claimFive_rate hq M hM hsf F hF w hw
      hpseudo y hy hyUnit hRisk hreturn
  exact caseTwoConclusion_of_relative_rate hq M hM hsf α hα hrate

end Agafonov

#print axioms Agafonov.caseTwo_mass_supermartingale
#print axioms Agafonov.caseTwo_claimSix_mass_bound
#print axioms Agafonov.caseTwo_claimSix_eventual
#print axioms Agafonov.caseTwo_claimNine_conclusion
