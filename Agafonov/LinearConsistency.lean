import Mathlib.Data.Matrix.Mul
import Mathlib.Data.List.OfFn
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring

/-!
# Executable linear consistency for Theorem 36

Bienvenu, Cifuentes, and Gimbert, Theorem 36
(arXiv:2604.12457v1): after the finite support test and the
stationary-row reduction, the remaining question is consistency
of a finite system of linear equations over the entry field.

The decision below is Gaussian elimination by structural recursion
on the number of columns. Its rows are a list of coefficient functions
and right-hand sides, not a noncomputable rank. At each column it
selects a nonzero pivot if one exists, subtracts a multiple of that
pivot from every row, and discards the pivot column. In a column with
no pivot, the leading variable is free and the column is discarded.
After the last column, the right-hand sides must all vanish.

The code is executable for fields with decidable equality. As a
rational smoke test, the one-by-one system [1] x = [1] is accepted
and the one-by-one system [0] x = [1] is rejected over Rat.
-/

namespace Agafonov
namespace LinearConsistency

private structure Equation (F : Type*) (n : ℕ) where
  coeff : Fin n → F
  rhs : F

variable {F : Type*} [Field F] [DecidableEq F]

private theorem cons_succ_eq_self {n : ℕ} {F : Type*}
    (x : Fin (n + 1) → F) :
    (Fin.cons (x 0) (fun i : Fin n => x i.succ) : Fin (n + 1) → F) = x :=
  Fin.cons_self_tail x

private def rowEvalDiff {n : ℕ} (e : Equation F n)
    (x : Fin n → F) : F :=
  (∑ i : Fin n, (e.coeff i * x i)) - e.rhs

private def solvesRows {n : ℕ} (rows : List (Equation F n))
    (x : Fin n → F) : Prop :=
  ∀ e ∈ rows, rowEvalDiff e x = 0

private def rowTail {n : ℕ} (e : Equation F (n + 1)) :
    Equation F n :=
  ⟨fun j => e.coeff j.succ, e.rhs⟩

private def rowFactor {n : ℕ} (pivot e : Equation F (n + 1)) : F :=
  e.coeff 0 * (pivot.coeff 0)⁻¹

private def rowEliminate {n : ℕ} (pivot e : Equation F (n + 1)) :
    Equation F n :=
  ⟨fun j =>
      e.coeff j.succ - rowFactor pivot e * pivot.coeff j.succ,
    e.rhs - rowFactor pivot e * pivot.rhs⟩

private def rowPivotHead {n : ℕ} (pivot : Equation F (n + 1))
    (y : Fin n → F) : F :=
  (pivot.rhs - (∑ j : Fin n, (pivot.coeff j.succ * y j))) *
    (pivot.coeff 0)⁻¹

omit [DecidableEq F] in
private theorem rowEvalDiff_cons {n : ℕ} (e : Equation F (n + 1))
    (a : F) (y : Fin n → F) :
    rowEvalDiff e (Fin.cons a y) =
      e.coeff 0 * a +
        (∑ j : Fin n, (e.coeff j.succ * y j)) - e.rhs := by
  simp [rowEvalDiff, Fin.sum_univ_succ]

omit [DecidableEq F] in
private theorem rowTail_evalDiff {n : ℕ}
    (e : Equation F (n + 1)) (a : F) (y : Fin n → F)
    (hz : e.coeff 0 = 0) :
    rowEvalDiff (rowTail e) y =
      rowEvalDiff e (Fin.cons a y) := by
  rw [rowEvalDiff_cons]
  simp [rowEvalDiff, rowTail, hz]

omit [DecidableEq F] in
private theorem rowFactor_mul {n : ℕ}
    (pivot e : Equation F (n + 1)) (hp : pivot.coeff 0 ≠ 0) :
    rowFactor pivot e * pivot.coeff 0 = e.coeff 0 := by
  unfold rowFactor
  calc
    e.coeff 0 * (pivot.coeff 0)⁻¹ * pivot.coeff 0 =
        e.coeff 0 * ((pivot.coeff 0)⁻¹ * pivot.coeff 0) := by
          rw [mul_assoc]
    _ = e.coeff 0 := by rw [inv_mul_cancel₀ hp, mul_one]

omit [DecidableEq F] in
private theorem rowEliminate_evalDiff {n : ℕ}
    (pivot e : Equation F (n + 1))
    (hp : pivot.coeff 0 ≠ 0) (a : F) (y : Fin n → F) :
    rowEvalDiff (rowEliminate pivot e) y =
      rowEvalDiff e (Fin.cons a y) -
        rowFactor pivot e * rowEvalDiff pivot (Fin.cons a y) := by
  rw [rowEvalDiff_cons e a y, rowEvalDiff_cons pivot a y]
  simp only [rowEvalDiff, rowEliminate]
  simp_rw [sub_mul]
  rw [Finset.sum_sub_distrib]
  have hsum :
      (∑ j : Fin n,
        ((rowFactor pivot e * pivot.coeff j.succ) * y j)) =
        rowFactor pivot e *
          (∑ j : Fin n, (pivot.coeff j.succ * y j)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [hsum]
  rw [← rowFactor_mul pivot e hp]
  ring

omit [DecidableEq F] in
private theorem rowPivotHead_evalDiff_zero {n : ℕ}
    (pivot : Equation F (n + 1)) (hp : pivot.coeff 0 ≠ 0)
    (y : Fin n → F) :
    rowEvalDiff pivot (Fin.cons (rowPivotHead pivot y) y) = 0 := by
  rw [rowEvalDiff_cons]
  dsimp only [rowPivotHead]
  calc
    _ = (pivot.coeff 0 * (pivot.coeff 0)⁻¹) *
          (pivot.rhs - (∑ j : Fin n, (pivot.coeff j.succ * y j))) +
          (∑ j : Fin n, (pivot.coeff j.succ * y j)) - pivot.rhs := by
            ring
    _ = 0 := by
      rw [mul_inv_cancel₀ hp]
      ring

private def findPivot {n : ℕ} :
    List (Equation F (n + 1)) → Option (Equation F (n + 1))
  | [] => none
  | e :: es =>
      if e.coeff 0 = 0 then findPivot es else some e

private theorem findPivot_none {n : ℕ} :
    ∀ (rows : List (Equation F (n + 1))),
      findPivot rows = none →
        ∀ e ∈ rows, e.coeff 0 = 0 := by
  intro rows
  induction rows with
  | nil =>
      intro _ e he
      cases he
  | cons e es ih =>
      intro h f hf
      have he : e.coeff 0 = 0 := by
        by_contra hne
        simp [findPivot, hne] at h
      have htail : findPivot es = none := by
        simpa [findPivot, he] using h
      rcases List.mem_cons.mp hf with rfl | hf
      · exact he
      · exact ih htail f hf

private theorem findPivot_some {n : ℕ} :
    ∀ (rows : List (Equation F (n + 1))) (pivot : Equation F (n + 1)),
      findPivot rows = some pivot →
        pivot ∈ rows ∧ pivot.coeff 0 ≠ 0 := by
  intro rows
  induction rows with
  | nil =>
      intro pivot h
      cases h
  | cons e es ih =>
      intro pivot h
      by_cases he : e.coeff 0 = 0
      · have htail : findPivot es = some pivot := by
          simpa [findPivot, he] using h
        obtain ⟨hmem, hne⟩ := ih pivot htail
        exact ⟨by simp [hmem], hne⟩
      · have hEq : e = pivot := by
          have hSome : some e = some pivot := by
            simpa [findPivot, he] using h
          exact Option.some.inj hSome
        subst pivot
        exact ⟨by simp, he⟩

omit [DecidableEq F] in
private theorem exists_tail_iff {n : ℕ}
    (rows : List (Equation F (n + 1)))
    (hz : ∀ e ∈ rows, e.coeff 0 = 0) :
    (∃ x : Fin (n + 1) → F, solvesRows rows x) ↔
      ∃ y : Fin n → F, solvesRows (rows.map rowTail) y := by
  constructor
  · rintro ⟨x, hx⟩
    refine ⟨fun i => x i.succ, ?_⟩
    intro f hf
    obtain ⟨e, he, hfe⟩ := List.mem_map.mp hf
    subst f
    have hres :=
      rowTail_evalDiff e (x 0) (fun i => x i.succ) (hz e he)
    rw [cons_succ_eq_self x] at hres
    exact hres.trans (hx e he)
  · rintro ⟨y, hy⟩
    refine ⟨Fin.cons 0 y, ?_⟩
    intro e he
    have hres := rowTail_evalDiff e (0 : F) y (hz e he)
    exact hres.symm.trans
      (hy (rowTail e) (List.mem_map.mpr ⟨e, he, rfl⟩))

omit [DecidableEq F] in
private theorem exists_eliminate_iff {n : ℕ}
    (rows : List (Equation F (n + 1)))
    (pivot : Equation F (n + 1))
    (hpMem : pivot ∈ rows) (hp : pivot.coeff 0 ≠ 0) :
    (∃ x : Fin (n + 1) → F, solvesRows rows x) ↔
      ∃ y : Fin n → F, solvesRows (rows.map (rowEliminate pivot)) y := by
  constructor
  · rintro ⟨x, hx⟩
    refine ⟨fun i => x i.succ, ?_⟩
    intro f hf
    obtain ⟨e, he, hfe⟩ := List.mem_map.mp hf
    subst f
    have hres :=
      rowEliminate_evalDiff pivot e hp (x 0) (fun i => x i.succ)
    rw [cons_succ_eq_self x] at hres
    rw [hres, hx e he, hx pivot hpMem]
    simp
  · rintro ⟨y, hy⟩
    refine ⟨Fin.cons (rowPivotHead pivot y) y, ?_⟩
    intro e he
    have hres :=
      rowEliminate_evalDiff pivot e hp (rowPivotHead pivot y) y
    have heq : rowEvalDiff (rowEliminate pivot e) y = 0 :=
      hy _ (List.mem_map.mpr ⟨e, he, rfl⟩)
    have hpEq :
        rowEvalDiff pivot (Fin.cons (rowPivotHead pivot y) y) = 0 :=
      rowPivotHead_evalDiff_zero pivot hp y
    rw [hpEq, mul_zero, sub_zero] at hres
    exact hres.symm.trans heq

private def allZeroRhs : List (Equation F 0) → Bool
  | [] => true
  | e :: es => decide (e.rhs = 0) && allZeroRhs es

private theorem allZeroRhs_iff :
    ∀ (rows : List (Equation F 0)),
      allZeroRhs rows = true ↔
        ∀ e ∈ rows, e.rhs = 0 := by
  intro rows
  induction rows with
  | nil =>
      simp [allZeroRhs]
  | cons e es ih =>
      simp only [allZeroRhs, Bool.and_eq_true, decide_eq_true_eq]
      constructor
      · rintro ⟨he, hes⟩ f hf
        rcases List.mem_cons.mp hf with rfl | hf
        · exact he
        · exact ih.mp hes f hf
      · intro h
        refine ⟨h e (by simp), ih.mpr ?_⟩
        intro f hf
        exact h f (by simp [hf])

private theorem allZeroRhs_correct (rows : List (Equation F 0)) :
    allZeroRhs rows = true ↔
      ∃ x : Fin 0 → F, solvesRows rows x := by
  rw [allZeroRhs_iff]
  constructor
  · intro h
    refine ⟨fun i => Fin.elim0 i, ?_⟩
    intro e he
    simp [rowEvalDiff, h e he]
  · rintro ⟨x, hx⟩ e he
    simpa [rowEvalDiff] using hx e he

private def consistentRows : (n : ℕ) → List (Equation F n) → Bool
  | 0, rows => allZeroRhs rows
  | n + 1, rows =>
      match findPivot rows with
      | none => consistentRows n (rows.map rowTail)
      | some pivot => consistentRows n (rows.map (rowEliminate pivot))

private theorem consistentRows_iff :
    ∀ (n : ℕ) (rows : List (Equation F n)),
      consistentRows n rows = true ↔
        ∃ x : Fin n → F, solvesRows rows x := by
  intro n
  induction n with
  | zero =>
      intro rows
      exact allZeroRhs_correct rows
  | succ n ih =>
      intro rows
      cases hp : findPivot rows with
      | none =>
          simpa only [consistentRows, hp] using
            ((ih (rows.map rowTail)).trans
              (exists_tail_iff rows (findPivot_none rows hp)).symm)
      | some pivot =>
          obtain ⟨hmem, hne⟩ := findPivot_some rows pivot hp
          simpa only [consistentRows, hp] using
            ((ih (rows.map (rowEliminate pivot))).trans
              (exists_eliminate_iff rows pivot hmem hne).symm)

omit [DecidableEq F] in
private theorem rows_iff_mulVec {r c : ℕ}
    (A : Matrix (Fin r) (Fin c) F) (b : Fin r → F)
    (x : Fin c → F) :
    solvesRows
        (List.ofFn (fun i : Fin r => (⟨A i, b i⟩ : Equation F c))) x ↔
      A.mulVec x = b := by
  unfold solvesRows
  rw [List.forall_mem_ofFn_iff]
  constructor
  · intro h
    funext i
    have hi := h i
    change (∑ j : Fin c, (A i j * x j)) - b i = 0 at hi
    change (∑ j : Fin c, (A i j * x j)) = b i
    exact sub_eq_zero.mp hi
  · intro h i
    change (∑ j : Fin c, (A i j * x j)) - b i = 0
    exact sub_eq_zero.mpr (congrFun h i)

end LinearConsistency

/-- A computable Gaussian-elimination consistency test for an arbitrary
finite matrix over a field with decidable equality. The recursion fuel
is the number of remaining columns. -/
def linearConsistentBool {F : Type*} [Field F] [DecidableEq F]
    {r c : ℕ} (A : Matrix (Fin r) (Fin c) F)
    (b : Fin r → F) : Bool :=
  LinearConsistency.consistentRows c
    (List.ofFn (fun i : Fin r =>
      (⟨A i, b i⟩ : LinearConsistency.Equation F c)))

/-- Gaussian elimination returns true exactly when the linear system
has a solution, including empty and rectangular systems. This is the
finite-field-arithmetic consistency test required by the stationary
alternative of Bienvenu--Cifuentes--Gimbert, Theorem 36. -/
theorem linearConsistentBool_iff {F : Type*} [Field F] [DecidableEq F]
    {r c : ℕ} (A : Matrix (Fin r) (Fin c) F)
    (b : Fin r → F) :
    linearConsistentBool A b = true ↔
      ∃ x : Fin c → F, A.mulVec x = b := by
  unfold linearConsistentBool
  rw [LinearConsistency.consistentRows_iff]
  exact exists_congr (fun x =>
    LinearConsistency.rows_iff_mulVec A b x)

end Agafonov

#print axioms Agafonov.linearConsistentBool_iff
