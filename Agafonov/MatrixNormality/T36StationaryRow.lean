import Agafonov.MatrixNormality.SupportBottomComponent
import Agafonov.MatrixNormality.StableCapitalGrowth
import Agafonov.MatrixNormality.WordRiskCompensation
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# Stationary rows and Case 2 of Theorem 36

For the finite nonnegative, superfair matrix families of
Bienvenu--Cifuentes--Gimbert, Theorem 36, a signed stationary
row of total mass one is automatically strictly positive under
the star condition. The argument compares the absolute-value
row with the substochastic averaged matrix and propagates
positivity along the positive-entry graph.
-/

namespace Agafonov

open scoped BigOperators

/-- The average letter matrix, with the alphabet-size normalization
used in the linear Case 2 criterion of Theorem 36. -/
noncomputable def t36AverageMatrix {q m : ℕ}
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ) :
    Matrix (Fin m) (Fin m) ℝ :=
  ((q : ℝ)⁻¹) • ∑ a : Fin q, M a

/-- A row whose total mass is preserved by every finite word. This
condition does not assume the row is initially nonnegative. -/
def MassStableRow {q m : ℕ}
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (s : Fin m → ℝ) : Prop :=
  ∀ (N : ℕ) (z : Fin N → Fin q),
    RowMass (Matrix.vecMul s (wordMatrix M z)) = RowMass s

/-- The stable-row cone is the intersection of nonnegativity and
mass preservation at all finite words (Theorem 36, Case 2). -/
theorem stableRow_iff_massStable {q m : ℕ}
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (s : Fin m → ℝ) :
    StableRow M s ↔ NonnegRow s ∧ MassStableRow M s :=
  Iff.rfl

/-- The averaged entry is the normalized sum of letter entries. -/
private theorem t36_average_apply {q m : ℕ}
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (i j : Fin m) :
    t36AverageMatrix M i j =
      (q : ℝ)⁻¹ * ∑ a : Fin q, M a i j := by
  simp only [t36AverageMatrix, Matrix.smul_apply,
    Matrix.sum_apply, smul_eq_mul]

/-- Nonnegative letter matrices have nonnegative average entries. -/
private theorem t36_average_nonneg {q m : ℕ}
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (hM : ∀ a i j, 0 ≤ M a i j) (i j : Fin m) :
    0 ≤ t36AverageMatrix M i j := by
  rw [t36_average_apply]
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg q))
    (Finset.sum_nonneg (fun a _ => hM a i j))

/-- Every strictly positive letter edge is a strictly positive
edge of the averaged matrix. -/
private theorem t36_average_letter_pos {q m : ℕ}
    (hq : 0 < q)
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (hM : ∀ a i j, 0 ≤ M a i j)
    (a : Fin q) (i j : Fin m) (hij : 0 < M a i j) :
    0 < t36AverageMatrix M i j := by
  rw [t36_average_apply]
  have hsum : 0 < ∑ b : Fin q, M b i j :=
    lt_of_lt_of_le hij
      (Finset.single_le_sum
        (fun b _ => hM b i j) (Finset.mem_univ a))
  have hqreal : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  exact mul_pos (inv_pos.mpr hqreal) hsum

/-- Averaging the letter matrices commutes with the action on
one row, pointwise in the output coordinate. -/
private theorem t36_average_vecMul_apply {q m : ℕ}
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (u : Fin m → ℝ) (j : Fin m) :
    (Matrix.vecMul u (t36AverageMatrix M)) j =
      (q : ℝ)⁻¹ *
        ∑ a : Fin q, (Matrix.vecMul u (M a)) j := by
  change
    (∑ i : Fin m, u i * t36AverageMatrix M i j) =
      (q : ℝ)⁻¹ *
        (∑ a : Fin q, ∑ i : Fin m, u i * M a i j)
  simp_rw [t36_average_apply]
  calc
    (∑ i : Fin m, u i * ((q : ℝ)⁻¹ *
        ∑ a : Fin q, M a i j)) =
        ∑ i : Fin m, (q : ℝ)⁻¹ *
          (u i * ∑ a : Fin q, M a i j) := by
            apply Finset.sum_congr rfl
            intro i _
            ring
    _ = (q : ℝ)⁻¹ *
        (∑ i : Fin m, u i * ∑ a : Fin q, M a i j) := by
          rw [Finset.mul_sum]
    _ = (q : ℝ)⁻¹ *
        (∑ i : Fin m, ∑ a : Fin q, u i * M a i j) := by
          congr 1
          apply Finset.sum_congr rfl
          intro i _
          rw [Finset.mul_sum]
    _ = (q : ℝ)⁻¹ *
        (∑ a : Fin q, ∑ i : Fin m, u i * M a i j) := by
          rw [Finset.sum_comm]

/-- Superfairness makes the averaged matrix substochastic on
the cone of nonnegative rows. -/
private theorem t36_average_mass_le {q m : ℕ}
    (hq : 0 < q)
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (hsf : SuperfairRows M)
    (u : Fin m → ℝ) (hu : NonnegRow u) :
    RowMass (Matrix.vecMul u (t36AverageMatrix M)) ≤ RowMass u := by
  have hqreal : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hmass :
      RowMass (Matrix.vecMul u (t36AverageMatrix M)) =
        (q : ℝ)⁻¹ *
          ∑ a : Fin q, RowMass (Matrix.vecMul u (M a)) := by
    calc
      RowMass (Matrix.vecMul u (t36AverageMatrix M)) =
          ∑ j : Fin m, ((q : ℝ)⁻¹ *
            ∑ a : Fin q, (Matrix.vecMul u (M a)) j) := by
              unfold RowMass
              exact Finset.sum_congr rfl
                (fun j _ => t36_average_vecMul_apply M u j)
      _ = (q : ℝ)⁻¹ *
          ∑ j : Fin m, ∑ a : Fin q, (Matrix.vecMul u (M a)) j := by
            rw [Finset.mul_sum]
      _ = (q : ℝ)⁻¹ *
          ∑ a : Fin q, ∑ j : Fin m, (Matrix.vecMul u (M a)) j := by
            rw [Finset.sum_comm]
      _ = (q : ℝ)⁻¹ *
          ∑ a : Fin q, RowMass (Matrix.vecMul u (M a)) := rfl
  calc
    RowMass (Matrix.vecMul u (t36AverageMatrix M)) =
        (q : ℝ)⁻¹ *
          ∑ a : Fin q, RowMass (Matrix.vecMul u (M a)) := hmass
    _ ≤ (q : ℝ)⁻¹ * ((q : ℝ) * RowMass u) :=
      mul_le_mul_of_nonneg_left (hsf u hu)
        (le_of_lt (inv_pos.mpr hqreal))
    _ = RowMass u := by
      rw [← mul_assoc, inv_mul_cancel₀ (ne_of_gt hqreal), one_mul]

/-- A positive coordinate of a stationary nonnegative row
propagates along a positive letter edge. -/
private theorem t36_stationary_letter_pos {q m : ℕ}
    (hq : 0 < q)
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (hM : ∀ a i j, 0 ≤ M a i j)
    (y : Fin m → ℝ) (hy : NonnegRow y)
    (hfix : Matrix.vecMul y (t36AverageMatrix M) = y)
    (i j : Fin m) (a : Fin q)
    (hi : 0 < y i) (hij : 0 < M a i j) :
    0 < y j := by
  have hpos : 0 < y i * t36AverageMatrix M i j :=
    mul_pos hi (t36_average_letter_pos hq M hM a i j hij)
  have hbound :
      y i * t36AverageMatrix M i j ≤
        ∑ k : Fin m, y k * t36AverageMatrix M k j :=
    Finset.single_le_sum
      (fun k _ => mul_nonneg (hy k) (t36_average_nonneg M hM k j))
      (Finset.mem_univ i)
  have hpoint :
      y j = ∑ k : Fin m, y k * t36AverageMatrix M k j := by
    simpa only [Matrix.vecMul, dotProduct] using
      (congrFun hfix j).symm
  rw [hpoint]
  exact lt_of_lt_of_le hpos hbound

/-- Positive matrix-word entries propagate positivity
of a stationary nonnegative row along the corresponding word. -/
private theorem t36_stationary_word_pos {q m : ℕ}
    (hq : 0 < q)
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (hM : ∀ a i j, 0 ≤ M a i j)
    (y : Fin m → ℝ) (hy : NonnegRow y)
    (hfix : Matrix.vecMul y (t36AverageMatrix M) = y)
    (w : List (Fin q)) (i j : Fin m)
    (hi : 0 < y i)
    (hword : 0 < wordMatrixList M w i j) :
    0 < y j := by
  induction w generalizing i with
  | nil =>
      have hij : i = j := by
        by_contra hne
        have hzero : wordMatrixList M [] i j = 0 := by
          simp [wordMatrixList, hne]
        rw [hzero] at hword
        exact (lt_irrefl (0 : ℝ)) hword
      subst j
      exact hi
  | cons a w ih =>
      have hsum :
          0 < ∑ k : Fin m, M a i k * wordMatrixList M w k j := by
        simpa [wordMatrixList, Matrix.mul_apply] using hword
      obtain ⟨k, _hk, hterm⟩ :=
        (Finset.sum_pos_iff_of_nonneg
          (fun k _ => mul_nonneg (hM a i k)
            (wordMatrixList_nonneg M hM w k j))).mp hsum
      rcases (mul_pos_iff.mp hterm) with ⟨hleft, hright⟩ | ⟨hleft, _hright⟩
      · exact ih k
          (t36_stationary_letter_pos hq M hM y hy hfix i k a hi hleft)
          hright
      · exact False.elim ((not_lt_of_ge (hM a i k)) hleft)

/-- Under the star condition, a nonzero nonnegative stationary
row of the average is strictly positive everywhere. This
positive-support propagation is reusable in the Case 2 analysis. -/
theorem t36_nonneg_stationary_positive {q m : ℕ}
    (hq : 0 < q)
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (hM : ∀ a i j, 0 ≤ M a i j)
    (hstar : StarCondition M)
    (y : Fin m → ℝ) (hy : NonnegRow y)
    (hfix : Matrix.vecMul y (t36AverageMatrix M) = y)
    (hypos : ∃ i : Fin m, 0 < y i) :
    ∀ j : Fin m, 0 < y j := by
  obtain ⟨i, hi⟩ := hypos
  intro j
  obtain ⟨w, hword⟩ := hstar i j
  exact t36_stationary_word_pos hq M hM y hy hfix w i j hi hword

/-- A stationary signed row has stationary coordinatewise absolute
value when the average is nonnegative and substochastic. -/
private theorem t36_stationary_abs {q m : ℕ}
    (hq : 0 < q)
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (hM : ∀ a i j, 0 ≤ M a i j)
    (hsf : SuperfairRows M)
    (pi : Fin m → ℝ)
    (hfix : Matrix.vecMul pi (t36AverageMatrix M) = pi) :
    Matrix.vecMul (fun i => |pi i|) (t36AverageMatrix M) =
      (fun i => |pi i|) := by
  let z : Fin m → ℝ := fun i => |pi i|
  have hzNonneg : NonnegRow z := fun i => abs_nonneg (pi i)
  have hcomp (j : Fin m) :
      z j ≤ (Matrix.vecMul z (t36AverageMatrix M)) j := by
    calc
      z j = |∑ i : Fin m, pi i * t36AverageMatrix M i j| := by
        simpa only [Matrix.vecMul, dotProduct, z] using
          congrArg abs (congrFun hfix j).symm
      _ ≤ ∑ i : Fin m, |pi i * t36AverageMatrix M i j| :=
        Finset.abs_sum_le_sum_abs
          (fun i : Fin m => pi i * t36AverageMatrix M i j)
          Finset.univ
      _ = ∑ i : Fin m, |pi i| * t36AverageMatrix M i j := by
        apply Finset.sum_congr rfl
        intro i _
        rw [abs_mul, abs_of_nonneg (t36_average_nonneg M hM i j)]
      _ = (Matrix.vecMul z (t36AverageMatrix M)) j := by
        simp only [Matrix.vecMul, dotProduct, z]
  have hMassLower :
      RowMass z ≤ RowMass (Matrix.vecMul z (t36AverageMatrix M)) := by
    unfold RowMass
    exact Finset.sum_le_sum (fun j _ => hcomp j)
  have hMassUpper :
      RowMass (Matrix.vecMul z (t36AverageMatrix M)) ≤ RowMass z :=
    t36_average_mass_le hq M hsf z hzNonneg
  have hMassEq :
      RowMass (Matrix.vecMul z (t36AverageMatrix M)) = RowMass z :=
    le_antisymm hMassUpper hMassLower
  have hZero :
      (∑ j : Fin m,
        ((Matrix.vecMul z (t36AverageMatrix M)) j - z j)) = 0 := by
    rw [Finset.sum_sub_distrib]
    change RowMass (Matrix.vecMul z (t36AverageMatrix M)) - RowMass z = 0
    exact sub_eq_zero.mpr hMassEq
  have hzeq : Matrix.vecMul z (t36AverageMatrix M) = z := by
    funext j
    have hj :
        (Matrix.vecMul z (t36AverageMatrix M)) j - z j = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg
        (fun k (_ : k ∈ (Finset.univ : Finset (Fin m))) =>
          sub_nonneg.mpr (hcomp k))).mp hZero j (Finset.mem_univ j)
    exact sub_eq_zero.mp hj
  exact hzeq

/-- A signed stationary row of mass one, whose mass is preserved
along every word, is a strictly positive stable row under
nonnegativity, superfairness, and the star condition (Theorem 36,
Case 2: consistency implies a positive stable row). -/
theorem t36_stationary_mass_stable_positive {q m : ℕ}
    (hq : 0 < q)
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (hM : ∀ a i j, 0 ≤ M a i j)
    (hsf : SuperfairRows M)
    (hstar : StarCondition M)
    (pi : Fin m → ℝ)
    (hP : Matrix.vecMul pi (t36AverageMatrix M) = pi)
    (hmass : RowMass pi = 1)
    (hstab : MassStableRow M pi) :
    StableRow M pi ∧ ∀ i, 0 < pi i := by
  have hzFix :=
    t36_stationary_abs hq M hM hsf pi hP
  let y : Fin m → ℝ := fun i => |pi i| + pi i
  have hyNonneg : NonnegRow y := by
    intro i
    change 0 ≤ |pi i| + pi i
    rcases le_total 0 (pi i) with hi | hi
    · rw [abs_of_nonneg hi]
      linarith
    · simp [abs_of_nonpos hi]
  have hzAt (j : Fin m) :
      (∑ i : Fin m, |pi i| * t36AverageMatrix M i j) = |pi j| := by
    simpa only [Matrix.vecMul, dotProduct] using
      congrFun hzFix j
  have hpiAt (j : Fin m) :
      (∑ i : Fin m, pi i * t36AverageMatrix M i j) = pi j := by
    simpa only [Matrix.vecMul, dotProduct] using
      congrFun hP j
  have hyFix : Matrix.vecMul y (t36AverageMatrix M) = y := by
    funext j
    change (∑ i : Fin m, (|pi i| + pi i) * t36AverageMatrix M i j) =
      |pi j| + pi j
    simp_rw [add_mul]
    rw [Finset.sum_add_distrib, hzAt j, hpiAt j]
  have hposindex : ∃ i : Fin m, 0 < pi i := by
    by_contra hno
    have hnonpos (i : Fin m) : pi i ≤ 0 := by
      apply le_of_not_gt
      intro h
      exact hno ⟨i, h⟩
    have hsum : RowMass pi ≤ 0 := by
      unfold RowMass
      exact Finset.sum_nonpos (fun i _ => hnonpos i)
    linarith
  have hyPos : ∃ i : Fin m, 0 < y i := by
    obtain ⟨i, hi⟩ := hposindex
    refine ⟨i, ?_⟩
    change 0 < |pi i| + pi i
    rw [abs_of_pos hi]
    linarith
  have hyAllPos :=
    t36_nonneg_stationary_positive hq M hM hstar y hyNonneg hyFix hyPos
  have hpiPos (j : Fin m) : 0 < pi j := by
    by_contra hnot
    have hj : pi j ≤ 0 := le_of_not_gt hnot
    have hyzero : y j = 0 := by
      change |pi j| + pi j = 0
      rw [abs_of_nonpos hj]
      ring
    have hyj := hyAllPos j
    rw [hyzero] at hyj
    exact (lt_irrefl (0 : ℝ)) hyj
  exact ⟨(stableRow_iff_massStable M pi).2
    ⟨fun i => le_of_lt (hpiPos i), hstab⟩, hpiPos⟩

end Agafonov

#print axioms Agafonov.stableRow_iff_massStable
#print axioms Agafonov.t36_nonneg_stationary_positive
#print axioms Agafonov.t36_stationary_mass_stable_positive
