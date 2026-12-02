import Agafonov.MatrixNormality.StableCapitalGeometry
import Agafonov.MatrixNormality.SupportBottomComponent
import Agafonov.MatrixNormality.CaseTwoLiveDecay
import Agafonov.MatrixNormality.WordRiskCompensation
import Agafonov.MatrixNormality.HilbertProjectiveMetric
import Mathlib.Data.Matrix.Mul
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Excluding Case 2 for a non-fair family

Bienvenu–Cifuentes–Gimbert, Proposition 34 (p. 32, lines 05–28).
A nonzero stable row under the star condition generates a strictly positive
stable row. Superfairness then forces equality of the average one-letter mass
at every basis row, hence fairness. The zero-risk conclusion of Case 2
produces the nonzero stable row that contradicts non-fairness.
-/

open scoped BigOperators

namespace Agafonov

private theorem prop34_basis_row_nonneg {m : ℕ} (i : Fin m) :
    NonnegRow (Pi.single i (1 : ℝ)) := by
  intro j
  by_cases h : i = j
  · subst j
    simp
  · have h' : j ≠ i := fun hji => h hji.symm
    simp [h']

private theorem prop34_basis_row_vecMul {m : ℕ}
    (i : Fin m) (W : Matrix (Fin m) (Fin m) ℝ) :
    Matrix.vecMul (Pi.single i (1 : ℝ)) W = W i := by
  classical
  funext j
  simp [Matrix.vecMul, dotProduct, Pi.single_apply]

private theorem prop34_rowMass_basis {m : ℕ} (i : Fin m) :
    RowMass (Pi.single i (1 : ℝ)) = 1 := by
  classical
  simp [RowMass, Pi.single_apply]

private theorem prop34_wordMatrix_get {q m : ℕ}
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (w : List (Fin q)) :
    wordMatrix M w.get = (w.map M).prod := by
  unfold wordMatrix
  rw [List.ofFn_comp', List.ofFn_get]

private theorem prop34_stableRow_list_mass {q m : ℕ}
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (s : Fin m → ℝ) (hs : StableRow M s)
    (w : List (Fin q)) :
    RowMass (Matrix.vecMul s (wordMatrixList M w)) = RowMass s := by
  have h := hs.2 w.length w.get
  rw [prop34_wordMatrix_get] at h
  exact h

private theorem prop34_stableRow_list_action {q m : ℕ}
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (hM : ∀ a i j, 0 ≤ M a i j)
    (s : Fin m → ℝ) (hs : StableRow M s)
    (w : List (Fin q)) :
    StableRow M (Matrix.vecMul s (wordMatrixList M w)) := by
  have hrow : NonnegRow (Matrix.vecMul s (wordMatrixList M w)) := by
    intro j
    change 0 ≤ ∑ i : Fin m, s i * wordMatrixList M w i j
    exact Finset.sum_nonneg
      (fun i _ => mul_nonneg (hs.1 i)
        (wordMatrixList_nonneg M hM w i j))
  refine ⟨hrow, ?_⟩
  intro N z
  have hconcat :=
    prop34_stableRow_list_mass M s hs (w ++ List.ofFn z)
  have hproduct :
      wordMatrixList M (w ++ List.ofFn z) =
        wordMatrixList M w * wordMatrix M z := by
    calc
      wordMatrixList M (w ++ List.ofFn z) =
          wordMatrixList M w * wordMatrixList M (List.ofFn z) :=
        wordMatrixList_append M w (List.ofFn z)
      _ = wordMatrixList M w * wordMatrix M z := by
        rw [wordMatrix_eq_wordMatrixList]
  rw [hproduct, ← Matrix.vecMul_vecMul] at hconcat
  exact hconcat.trans (prop34_stableRow_list_mass M s hs w).symm

private theorem prop34_stableRow_finset_sum
    {q m : ℕ} {α : Type*} [DecidableEq α]
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (S : Finset α) (f : α → Fin m → ℝ) :
    (∀ i ∈ S, StableRow M (f i)) →
      StableRow M (S.sum f) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
      intro _
      simpa only [Finset.sum_empty] using stableRow_zero M
  | @insert a S ha ih =>
      intro hf
      have hfa : StableRow M (f a) :=
        hf a (Finset.mem_insert_self a S)
      have hrest : ∀ i ∈ S, StableRow M (f i) := by
        intro i hi
        exact hf i (Finset.mem_insert_of_mem hi)
      have hsum : StableRow M (S.sum f) := ih hrest
      simpa only [Finset.sum_insert ha] using
        (stableRow_add M (f a) (S.sum f) hfa hsum)

private theorem prop34_stableRow_fintype_sum
    {q m : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (f : α → Fin m → ℝ)
    (hf : ∀ i, StableRow M (f i)) :
    StableRow M (∑ i, f i) := by
  classical
  exact prop34_stableRow_finset_sum M Finset.univ f
    (by
      intro i _
      exact hf i)

/-- Under the star condition, a nonzero stable row yields a strictly
positive stable row. The construction sums the descendants obtained from
one positive coordinate, using one reachability word for each target
coordinate. Bienvenu–Cifuentes–Gimbert, Proposition 34. -/
theorem stableRow_positive_of_star {q m : ℕ}
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (hM : ∀ a i j, 0 ≤ M a i j)
    (hstar : StarCondition M)
    (s : Fin m → ℝ) (hs : StableRow M s)
    (hsMass : 0 < RowMass s) :
    ∃ y : Fin m → ℝ, StableRow M y ∧ ∀ j, 0 < y j := by
  classical
  have hpos : ∃ i : Fin m, 0 < s i := by
    by_contra hnone
    have hle : ∀ i : Fin m, s i ≤ 0 := by
      intro i
      exact le_of_not_gt (fun hi => hnone ⟨i, hi⟩)
    have hmass : RowMass s ≤ 0 := by
      change (∑ i : Fin m, s i) ≤ 0
      exact Finset.sum_nonpos (fun i _ => hle i)
    exact (not_lt_of_ge hmass) hsMass
  let i : Fin m := Classical.choose hpos
  have hi : 0 < s i := Classical.choose_spec hpos
  let words : Fin m → List (Fin q) :=
    fun j => Classical.choose (hstar i j)
  have hwords : ∀ j : Fin m, 0 < wordMatrixList M (words j) i j := by
    intro j
    exact Classical.choose_spec (hstar i j)
  let pieces : Fin m → Fin m → ℝ :=
    fun j => Matrix.vecMul s (wordMatrixList M (words j))
  have hpieceStable : ∀ j : Fin m, StableRow M (pieces j) := by
    intro j
    dsimp [pieces]
    exact prop34_stableRow_list_action M hM s hs (words j)
  let y : Fin m → ℝ := fun j => ∑ k : Fin m, pieces k j
  have hySum : y = ∑ k : Fin m, pieces k := by
    funext j
    simp only [y, Finset.sum_apply]
  have hyStable : StableRow M y := by
    rw [hySum]
    exact prop34_stableRow_fintype_sum M pieces hpieceStable
  have hpiecePos (j : Fin m) : 0 < pieces j j := by
    dsimp [pieces]
    change 0 < ∑ k : Fin m, s k * wordMatrixList M (words j) k j
    have hterm : 0 < s i * wordMatrixList M (words j) i j :=
      mul_pos hi (hwords j)
    have hsum :
        s i * wordMatrixList M (words j) i j ≤
          ∑ k : Fin m, s k * wordMatrixList M (words j) k j := by
      exact Finset.single_le_sum
        (fun k _ => mul_nonneg (hs.1 k)
          (wordMatrixList_nonneg M hM (words j) k j))
        (Finset.mem_univ i)
    exact lt_of_lt_of_le hterm hsum
  have hpieceNonneg (k j : Fin m) : 0 ≤ pieces k j := by
    dsimp [pieces]
    change 0 ≤ ∑ l : Fin m, s l * wordMatrixList M (words k) l j
    exact Finset.sum_nonneg
      (fun l _ => mul_nonneg (hs.1 l)
        (wordMatrixList_nonneg M hM (words k) l j))
  refine ⟨y, hyStable, ?_⟩
  intro j
  dsimp [y]
  have hsum : pieces j j ≤ ∑ k : Fin m, pieces k j :=
    Finset.single_le_sum
      (fun k _ => hpieceNonneg k j) (Finset.mem_univ j)
  exact lt_of_lt_of_le (hpiecePos j) hsum

private def prop34_basisLetterMass {q m : ℕ}
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (i : Fin m) : ℝ :=
  ∑ a : Fin q,
    RowMass (Matrix.vecMul (Pi.single i (1 : ℝ)) (M a))

private def prop34_basisDeficit {q m : ℕ}
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (i : Fin m) : ℝ :=
  (q : ℝ) - prop34_basisLetterMass M i

private theorem prop34_rowMass_vecMul_basis_decomp {q m : ℕ}
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (v : Fin m → ℝ) (a : Fin q) :
    RowMass (Matrix.vecMul v (M a)) =
      ∑ i : Fin m, v i *
        RowMass (Matrix.vecMul (Pi.single i (1 : ℝ)) (M a)) := by
  classical
  have hBasis (i : Fin m) :
      RowMass (Matrix.vecMul (Pi.single i (1 : ℝ)) (M a)) =
        ∑ j : Fin m, M a i j := by
    rw [prop34_basis_row_vecMul]
    rfl
  calc
    RowMass (Matrix.vecMul v (M a)) =
        ∑ j : Fin m, ∑ i : Fin m, v i * M a i j := rfl
    _ = ∑ i : Fin m, ∑ j : Fin m, v i * M a i j := by
      rw [Finset.sum_comm]
    _ = ∑ i : Fin m, v i *
        RowMass (Matrix.vecMul (Pi.single i (1 : ℝ)) (M a)) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [hBasis i, ← Finset.mul_sum]

private theorem prop34_totalLetterMass_basis_decomp {q m : ℕ}
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (v : Fin m → ℝ) :
    (∑ a : Fin q, RowMass (Matrix.vecMul v (M a))) =
      ∑ i : Fin m, v i * prop34_basisLetterMass M i := by
  classical
  calc
    (∑ a : Fin q, RowMass (Matrix.vecMul v (M a))) =
        ∑ a : Fin q, ∑ i : Fin m, v i *
          RowMass (Matrix.vecMul (Pi.single i (1 : ℝ)) (M a)) := by
      apply Finset.sum_congr rfl
      intro a _
      exact prop34_rowMass_vecMul_basis_decomp M v a
    _ = ∑ i : Fin m, ∑ a : Fin q, v i *
        RowMass (Matrix.vecMul (Pi.single i (1 : ℝ)) (M a)) := by
      rw [Finset.sum_comm]
    _ = ∑ i : Fin m, v i * prop34_basisLetterMass M i := by
      apply Finset.sum_congr rfl
      intro i _
      dsimp [prop34_basisLetterMass]
      rw [← Finset.mul_sum]

private theorem prop34_basisDeficit_nonneg {q m : ℕ}
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (hsf : SuperfairRows M) (i : Fin m) :
    0 ≤ prop34_basisDeficit M i := by
  have h := hsf (Pi.single i (1 : ℝ)) (prop34_basis_row_nonneg i)
  rw [prop34_rowMass_basis] at h
  dsimp [prop34_basisDeficit, prop34_basisLetterMass]
  linarith

/-- A strictly positive stable row forces a superfair family to be fair.
The one-letter deficit is nonnegative on each basis row and its positive
weighted sum vanishes by stability. Bienvenu–Cifuentes–Gimbert,
Proposition 34. -/
theorem fairRows_of_positive_stableRow {q m : ℕ}
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (hsf : SuperfairRows M)
    (y : Fin m → ℝ) (hyStable : StableRow M y)
    (hyPos : ∀ i, 0 < y i) :
    FairRows M := by
  classical
  have hletter (a : Fin q) :
      RowMass (Matrix.vecMul y (M a)) = RowMass y := by
    have h := prop34_stableRow_list_mass M y hyStable [a]
    simpa [wordMatrixList] using h
  have hsum :
      (∑ i : Fin m, y i * prop34_basisLetterMass M i) =
        (q : ℝ) * RowMass y := by
    calc
      (∑ i : Fin m, y i * prop34_basisLetterMass M i) =
          ∑ a : Fin q, RowMass (Matrix.vecMul y (M a)) :=
        (prop34_totalLetterMass_basis_decomp M y).symm
      _ = ∑ a : Fin q, RowMass y := by
        apply Finset.sum_congr rfl
        intro a _
        exact hletter a
      _ = (q : ℝ) * RowMass y := by
        simp
  have hdefsum :
      (∑ i : Fin m, y i * prop34_basisDeficit M i) = 0 := by
    calc
      (∑ i : Fin m, y i * prop34_basisDeficit M i) =
          (∑ i : Fin m, y i) * (q : ℝ) -
            ∑ i : Fin m, y i * prop34_basisLetterMass M i := by
        dsimp [prop34_basisDeficit]
        calc
          (∑ i : Fin m, y i * ((q : ℝ) -
              prop34_basisLetterMass M i)) =
              ∑ i : Fin m,
                (y i * (q : ℝ) -
                  y i * prop34_basisLetterMass M i) := by
            apply Finset.sum_congr rfl
            intro i _
            ring
          _ = (∑ i : Fin m, y i * (q : ℝ)) -
                ∑ i : Fin m, y i * prop34_basisLetterMass M i := by
            rw [Finset.sum_sub_distrib]
          _ = (∑ i : Fin m, y i) * (q : ℝ) -
                ∑ i : Fin m, y i * prop34_basisLetterMass M i := by
            rw [← Finset.sum_mul]
      _ = RowMass y * (q : ℝ) - (q : ℝ) * RowMass y := by
        rw [hsum, RowMass]
      _ = 0 := by
        ring
  have htermNonneg (i : Fin m) :
      0 ≤ y i * prop34_basisDeficit M i :=
    mul_nonneg (hyPos i).le (prop34_basisDeficit_nonneg M hsf i)
  have htermZero (i : Fin m) :
      y i * prop34_basisDeficit M i = 0 := by
    have hzero := (Finset.sum_eq_zero_iff_of_nonneg
      (fun i (_ : i ∈ (Finset.univ : Finset (Fin m))) =>
        htermNonneg i)).mp hdefsum
    exact hzero i (Finset.mem_univ i)
  have hBasisEq (i : Fin m) :
      prop34_basisLetterMass M i = (q : ℝ) := by
    have hzero : prop34_basisDeficit M i = 0 := by
      rcases mul_eq_zero.mp (htermZero i) with hyzero | hdef
      · exact False.elim ((ne_of_gt (hyPos i)) hyzero)
      · exact hdef
    dsimp [prop34_basisDeficit] at hzero
    linarith
  intro v _hv
  rw [prop34_totalLetterMass_basis_decomp M v]
  calc
    (∑ i : Fin m, v i * prop34_basisLetterMass M i) =
        ∑ i : Fin m, v i * (q : ℝ) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [hBasisEq i]
    _ = (q : ℝ) * RowMass v := by
      calc
        (∑ i : Fin m, v i * (q : ℝ)) =
            (∑ i : Fin m, v i) * (q : ℝ) := by
          rw [← Finset.sum_mul]
        _ = (q : ℝ) * RowMass v := by
          rw [RowMass]
          ring

private theorem prop34_rowMass_pos_of_nonneg_ne_zero {m : ℕ}
    (s : Fin m → ℝ) (hs : NonnegRow s) (hne : s ≠ 0) :
    0 < RowMass s := by
  by_contra hnot
  have hnonneg : 0 ≤ RowMass s := by
    change 0 ≤ ∑ i : Fin m, s i
    exact Finset.sum_nonneg (fun i _ => hs i)
  have hzero : RowMass s = 0 :=
    le_antisymm (le_of_not_gt hnot) hnonneg
  have hcoord : ∀ i : Fin m, s i = 0 := by
    change (∑ i : Fin m, s i) = 0 at hzero
    have hh := (Finset.sum_eq_zero_iff_of_nonneg
      (fun i (_ : i ∈ (Finset.univ : Finset (Fin m))) => hs i)).mp hzero
    exact fun i => hh i (Finset.mem_univ i)
  apply hne
  funext i
  exact hcoord i

/-- Under the star condition, every nonzero stable row forces fairness.
This combines the positive stable-row construction with the fairness
argument. Bienvenu–Cifuentes–Gimbert, Proposition 34. -/
theorem fairRows_of_star_stableRow {q m : ℕ}
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (hM : ∀ a i j, 0 ≤ M a i j)
    (hsf : SuperfairRows M)
    (hstar : StarCondition M)
    (s : Fin m → ℝ) (hs : StableRow M s)
    (hne : s ≠ 0) :
    FairRows M := by
  have hsMass := prop34_rowMass_pos_of_nonneg_ne_zero s hs.1 hne
  obtain ⟨y, hyStable, hyPos⟩ :=
    stableRow_positive_of_star M hM hstar s hs hsMass
  exact fairRows_of_positive_stableRow M hsf y hyStable hyPos

/-- Case 2 is impossible for a superfair non-fair family satisfying the
star condition. The zero-risk Case 2 hypothesis makes its unit-mass
reference row stable; Proposition 34 then forces fairness.
Bienvenu–Cifuentes–Gimbert, Proposition 34. -/
theorem caseTwo_impossible_of_not_fair {q m : ℕ}
    (hq : 0 < q)
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (hM : ∀ a i j, 0 ≤ M a i j)
    (hsf : SuperfairRows M)
    (hstar : StarCondition M)
    (hnotFair : ¬ FairRows M)
    (F : Finset (Fin m)) (x : Fin m → ℝ)
    (hxSupport : HasPosSupport F x)
    (hxUnit : RowMass x = 1)
    (hRisk : ∀ w : List (Fin q),
      0 < RowMass (Matrix.vecMul x (wordMatrixList M w)) →
        wordRisk M
          ((RowMass (Matrix.vecMul x (wordMatrixList M w)))⁻¹ •
            Matrix.vecMul x (wordMatrixList M w)) = 0) :
    False := by
  obtain ⟨hxStable, _, _⟩ :=
    caseTwo_riskZero_immortal hq M hM hsf F x hxSupport hxUnit hRisk
  have hxne : x ≠ 0 := by
    intro hx
    have hzero : RowMass x = 0 := by
      rw [hx]
      simp [RowMass]
    rw [hxUnit] at hzero
    linarith
  exact hnotFair
    (fairRows_of_star_stableRow M hM hsf hstar x hxStable hxne)

#print axioms Agafonov.stableRow_add
#print axioms Agafonov.stableRow_smul
#print axioms Agafonov.stableRow_positive_of_star
#print axioms Agafonov.fairRows_of_positive_stableRow
#print axioms Agafonov.fairRows_of_star_stableRow
#print axioms Agafonov.caseTwo_impossible_of_not_fair
