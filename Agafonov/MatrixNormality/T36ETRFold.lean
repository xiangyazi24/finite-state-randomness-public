import Agafonov.MatrixNormality.T36Poly
import Agafonov.MatrixNormality.T36ETRSyntax
import Agafonov.MatrixNormality.T36FiniteDecisionSpec
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.Nodup

/-!
# Finite folds and algebraic entry encodings

This module gives computable conjunctions, disjunctions, and a
duplicate-free enumeration of algebraic matrix-entry constraints.
The constructions implement the finite existential-real encoding
in Theorem 36 of Bienvenu, Cifuentes, and Gimbert,
arXiv:2604.12457v1, pp. 33--35.
-/

namespace Agafonov

/-- The true formula is the negation of the impossible strict
inequality zero < zero, as used in Theorem 36. -/
def t36ConstTrue (n : ℕ) : T36ETRFormula n :=
  .not (.ltZero (.const 0))

/-- The false formula is the impossible strict inequality
zero < zero, as used in Theorem 36. -/
def t36ConstFalse (n : ℕ) : T36ETRFormula n :=
  .ltZero (.const 0)

/-- The constant true formula holds at every valuation. -/
theorem t36ConstTrue_eval {n : ℕ} (v : Fin n → ℝ) :
    T36ETREval (t36ConstTrue n) v := by
  simp [t36ConstTrue, T36ETREval, T36Poly.eval]

/-- The constant false formula fails at every valuation. -/
theorem t36ConstFalse_eval {n : ℕ} (v : Fin n → ℝ) :
    ¬ T36ETREval (t36ConstFalse n) v := by
  simp [t36ConstFalse, T36ETREval, T36Poly.eval]

/-- The finite conjunction, with true as the empty conjunction
(Theorem 36, finite algebraic tests). -/
def t36AndList {n : ℕ} (xs : List (T36ETRFormula n)) :
    T36ETRFormula n :=
  xs.foldr (.and) (t36ConstTrue n)

/-- A conjunction fold holds exactly when every member holds. -/
theorem t36AndList_eval {n : ℕ} (xs : List (T36ETRFormula n))
    (v : Fin n → ℝ) :
    T36ETREval (t36AndList xs) v ↔
      ∀ φ ∈ xs, T36ETREval φ v := by
  induction xs with
  | nil =>
      simp [t36AndList, t36ConstTrue_eval]
  | cons φ xs ih =>
      change (T36ETREval φ v ∧ T36ETREval (t36AndList xs) v) ↔
        ∀ ψ ∈ φ :: xs, T36ETREval ψ v
      rw [ih]
      simp

/-- The finite disjunction, with false as the empty disjunction
(Theorem 36, finite algebraic tests). -/
def t36OrList {n : ℕ} (xs : List (T36ETRFormula n)) :
    T36ETRFormula n :=
  xs.foldr (.or) (t36ConstFalse n)

/-- A disjunction fold holds exactly when some member holds. -/
theorem t36OrList_eval {n : ℕ} (xs : List (T36ETRFormula n))
    (v : Fin n → ℝ) :
    T36ETREval (t36OrList xs) v ↔
      ∃ φ ∈ xs, T36ETREval φ v := by
  induction xs with
  | nil =>
      simp [t36OrList, t36ConstFalse_eval]
  | cons φ xs ih =>
      change (T36ETREval φ v ∨ T36ETREval (t36OrList xs) v) ↔
        ∃ ψ ∈ φ :: xs, T36ETREval ψ v
      rw [ih]
      simp

/-- A triple indexing one letter and two matrix coordinates. -/
abbrev T36EntryTriple (q m : ℕ) :=
  Fin q × (Fin m × Fin m)

/-- The flattened variable index for the entry (a,i,j), in
letter-major, then row-major order. -/
def t36EntryIndex {q m : ℕ} (a : Fin q) (i j : Fin m) :
    Fin (q * m * m) :=
  ⟨a.val * (m * m) + i.val * m + j.val, by
    have hj : j.val < m := j.isLt
    have hi : i.val < m := i.isLt
    have ha : a.val < q := a.isLt
    have hInner : i.val * m + j.val < m * m := by
      calc
        i.val * m + j.val < i.val * m + m :=
          Nat.add_lt_add_left hj _
        _ = (i.val + 1) * m := by
          rw [Nat.add_mul]
          simp
        _ ≤ m * m :=
          Nat.mul_le_mul_right m (Nat.succ_le_of_lt hi)
    have hOuter :
        a.val * (m * m) + (i.val * m + j.val) <
          (a.val + 1) * (m * m) := by
      calc
        _ < a.val * (m * m) + (m * m) :=
          Nat.add_lt_add_left hInner _
        _ = (a.val + 1) * (m * m) := by
          rw [Nat.add_mul]
          simp
    have hBound : (a.val + 1) * (m * m) ≤ q * (m * m) :=
      Nat.mul_le_mul_right (m * m) (Nat.succ_le_of_lt ha)
    have hIndexLt :
        a.val * (m * m) + (i.val * m + j.val) < q * m * m := by
      calc
        _ < q * (m * m) := lt_of_lt_of_le hOuter hBound
        _ = q * m * m := by rw [← Nat.mul_assoc]
    omega⟩

/-- Enumerate every matrix entry in a fixed, executable order,
using three finite ranges rather than a classical Finset list. -/
def t36EntryIndices (q m : ℕ) : List (T36EntryTriple q m) :=
  (List.finRange q).flatMap fun a =>
    (List.finRange m).flatMap fun i =>
      (List.finRange m).map fun j => (a, (i, j))

/-- Rows with a fixed letter have no repeated coordinate pairs. -/
private theorem t36EntryRows_nodup (q m : ℕ) (a : Fin q) :
    ((List.finRange m).flatMap fun i =>
      (List.finRange m).map fun j => (a, (i, j))).Nodup := by
  apply List.nodup_flatMap.mpr
  constructor
  · intro i _hi
    exact (List.nodup_finRange m).map
      (fun j k h =>
        congrArg (fun t : T36EntryTriple q m => t.2.2) h)
  · exact (List.nodup_finRange m).imp
      (fun {i k} hik z hz hz' => by
        rcases List.mem_map.mp hz with ⟨j, _hj, hjz⟩
        rcases List.mem_map.mp hz' with ⟨l, _hl, hlz⟩
        apply hik
        exact congrArg
          (fun t : T36EntryTriple q m => t.2.1)
          (hjz.trans hlz.symm))

/-- The computable enumeration is duplicate-free and contains
every letter/row/column triple (Theorem 36, entry layer). -/
theorem t36EntryIndices_spec (q m : ℕ) :
    (t36EntryIndices q m).Nodup ∧
      ∀ a : Fin q, ∀ i : Fin m, ∀ j : Fin m,
        (a, (i, j)) ∈ t36EntryIndices q m := by
  constructor
  · unfold t36EntryIndices
    apply List.nodup_flatMap.mpr
    constructor
    · intro a _ha
      exact t36EntryRows_nodup q m a
    · exact (List.nodup_finRange q).imp
        (fun {a b} hab z hz hz' => by
          rcases List.mem_flatMap.mp hz with ⟨i, _hi, hzi⟩
          rcases List.mem_map.mp hzi with ⟨j, _hj, hjz⟩
          rcases List.mem_flatMap.mp hz' with ⟨k, _hk, hzk⟩
          rcases List.mem_map.mp hzk with ⟨l, _hl, hlz⟩
          apply hab
          exact congrArg
            (fun t : T36EntryTriple q m => t.1)
            (hjz.trans hlz.symm))
  · intro a i j
    unfold t36EntryIndices
    apply List.mem_flatMap.mpr
    refine ⟨a, by simp, ?_⟩
    apply List.mem_flatMap.mpr
    refine ⟨i, by simp, ?_⟩
    exact List.mem_map.mpr ⟨j, by simp, rfl⟩

/-- The executable list of algebraic entry constraints, one
per letter/row/column triple in the finite enumeration. -/
def t36EntryEncodingList {q m : ℕ}
    (I : T36InputCode q m) :
    List (T36ETRFormula (T36MatrixEntryVars q m)) :=
  (t36EntryIndices q m).map fun t =>
    t36EntryEncoding (I.entries.entries t.1 t.2.1 t.2.2)
      (t36EntryIndex t.1 t.2.1 t.2.2)

/-- The entry conjunction holds exactly at the decoded algebraic
matrix values (Theorem 36, algebraic-input reduction). -/
theorem t36EntryEncodingList_eval {q m : ℕ}
    (I : T36InputCode q m)
    (v : Fin (T36MatrixEntryVars q m) → ℝ) :
    T36ETREval (t36AndList (t36EntryEncodingList I)) v ↔
      ∀ a : Fin q, ∀ i : Fin m, ∀ j : Fin m,
        v (t36EntryVar (t36EntryIndex a i j)) =
          (I.entries.entries a i j).decode := by
  rw [t36AndList_eval]
  constructor
  · intro hall a i j
    let t : T36EntryTriple q m := (a, (i, j))
    have ht : t ∈ t36EntryIndices q m :=
      (t36EntryIndices_spec q m).2 a i j
    have hmem :
        t36EntryEncoding (I.entries.entries a i j)
          (t36EntryIndex a i j) ∈ t36EntryEncodingList I := by
      unfold t36EntryEncodingList
      exact List.mem_map.mpr ⟨t, ht, rfl⟩
    exact t36EntryEncoding_sound (I.entries.entries a i j)
      (t36EntryIndex a i j) v (hall _ hmem)
  · intro hall φ hφ
    unfold t36EntryEncodingList at hφ
    rcases List.mem_map.mp hφ with ⟨t, _ht, hEq⟩
    rw [← hEq]
    exact t36EntryEncoding_complete
      (I.entries.entries t.1 t.2.1 t.2.2)
      (t36EntryIndex t.1 t.2.1 t.2.2) v
      (hall t.1 t.2.1 t.2.2)

end Agafonov

#print axioms Agafonov.t36ConstTrue_eval
#print axioms Agafonov.t36ConstFalse_eval
#print axioms Agafonov.t36AndList_eval
#print axioms Agafonov.t36OrList_eval
#print axioms Agafonov.t36EntryIndices_spec
#print axioms Agafonov.t36EntryEncodingList_eval
