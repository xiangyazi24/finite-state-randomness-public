import Agafonov.MatrixNormality.T36ETRExistentialSentences
import Agafonov.MatrixNormality.T36ETRSentenceAt

/-!
# Polynomial stationary-subspace sentence for Theorem 36

Bienvenu, Cifuentes, and Gimbert, Theorem 36
(arXiv:2604.12457v1). The entry block is preserved and four
blocks of real variables are appended: a row, a spanning matrix,
letter action matrices, and defect coordinate columns. Every
constraint is an exact rational-polynomial expression tree.
-/

namespace Agafonov

/-- The four new blocks have sizes m, m*m, q*m*m, and q*m. -/
def t36StationaryExtraVars (q m : ℕ) : ℕ :=
  m + (m * m + (q * m * m + q * m))

/-- The original entry/eigenrow/eigenvalue block plus four new blocks. -/
def t36StationaryVars (q m : ℕ) : ℕ :=
  T36MatrixEntryVars q m + t36StationaryExtraVars q m

/-- The exact number of variables in the closed stationary sentence. -/
theorem t36StationaryVars_count (q m : ℕ) :
    t36StationaryVars q m =
      q * m * m + m + 1 +
        (m + (m * m + (q * m * m + q * m))) := rfl

/-- A rectangular row-major index, including empty rectangles. -/
private def t36StationaryRectIndex {r c : ℕ}
    (i : Fin r) (j : Fin c) : Fin (r * c) :=
  ⟨i.val * c + j.val, by
    calc
      i.val * c + j.val < i.val * c + c :=
        Nat.add_lt_add_left j.isLt _
      _ = (i.val + 1) * c := by simp [Nat.add_mul]
      _ ≤ r * c := Nat.mul_le_mul_right c (Nat.succ_le_of_lt i.isLt)⟩

/-- An original matrix-entry coordinate in the enlarged space. -/
def t36StationaryEntryVar {q m : ℕ}
    (a : Fin q) (i j : Fin m) : Fin (t36StationaryVars q m) :=
  Fin.castAdd (t36StationaryExtraVars q m)
    (t36EntryVar (t36EntryIndex a i j))

/-- Coordinates of the stationary row. -/
def t36StationaryPiVar {q m : ℕ}
    (i : Fin m) : Fin (t36StationaryVars q m) :=
  Fin.natAdd (T36MatrixEntryVars q m)
    (Fin.castAdd (m * m + (q * m * m + q * m)) i)

/-- Coordinates of the spanning matrix B. -/
def t36StationaryBVar {q m : ℕ}
    (i j : Fin m) : Fin (t36StationaryVars q m) :=
  Fin.natAdd (T36MatrixEntryVars q m)
    (Fin.natAdd m
      (Fin.castAdd (q * m * m + q * m)
        (t36StationaryRectIndex i j)))

/-- Coordinates of the induced action C_a. -/
def t36StationaryCVar {q m : ℕ}
    (a : Fin q) (i j : Fin m) :
    Fin (t36StationaryVars q m) :=
  Fin.natAdd (T36MatrixEntryVars q m)
    (Fin.natAdd m
      (Fin.natAdd (m * m)
        (Fin.castAdd (q * m) (t36EntryIndex a i j))))

/-- Coordinates of the defect-column coefficients d_a. -/
def t36StationaryDVar {q m : ℕ}
    (a : Fin q) (i : Fin m) : Fin (t36StationaryVars q m) :=
  Fin.natAdd (T36MatrixEntryVars q m)
    (Fin.natAdd m
      (Fin.natAdd (m * m)
        (Fin.natAdd (q * m * m)
          (t36StationaryRectIndex a i))))

/-- A finite conjunction indexed by a Fin type, using a computable list. -/
def t36StationaryAndFin {n k : ℕ}
    (f : Fin k → T36ETRFormula n) : T36ETRFormula n :=
  t36AndList ((List.finRange k).map f)

/-- Evaluation of a finite indexed conjunction. -/
theorem t36StationaryAndFin_eval {n k : ℕ}
    (f : Fin k → T36ETRFormula n) (v : Fin n → ℝ) :
    T36ETREval (t36StationaryAndFin f) v ↔
      ∀ i : Fin k, T36ETREval (f i) v := by
  unfold t36StationaryAndFin
  rw [t36AndList_eval]
  constructor
  · intro h i
    exact h (f i) (List.mem_map.mpr ⟨i, by simp, rfl⟩)
  · intro h φ hφ
    rcases List.mem_map.mp hφ with ⟨i, _hi, rfl⟩
    exact h i

/-- Indexed conjunctions preserve the quantifier-free fragment. -/
theorem t36StationaryAndFin_quantifierFree {n k : ℕ}
    (f : Fin k → T36ETRFormula n)
    (hf : ∀ i, T36ETRQuantifierFree (f i)) :
    T36ETRQuantifierFree (t36StationaryAndFin f) := by
  unfold t36StationaryAndFin
  apply t36AndList_quantifierFree
  intro φ hφ
  rcases List.mem_map.mp hφ with ⟨i, _hi, rfl⟩
  exact hf i

/-- The three isolated-root atoms for one enlarged entry variable. -/
def t36StationaryEntryAtom {q m : ℕ}
    (C : AlgebraicRealCode) (a : Fin q) (i j : Fin m) :
    T36ETRFormula (t36StationaryVars q m) :=
  let k := t36StationaryEntryVar a i j
  .and
    (.and
      (.eqZero (t36IntegerPolynomialPoly C.polynomial k))
      (.ltZero (T36Poly.sub (.const C.lower) (.var k))))
    (.ltZero (T36Poly.sub (.var k) (.const C.upper)))

/-- The entry atoms use no real quantifiers. -/
theorem t36StationaryEntryAtom_quantifierFree {q m : ℕ}
    (C : AlgebraicRealCode) (a : Fin q) (i j : Fin m) :
    T36ETRQuantifierFree (t36StationaryEntryAtom C a i j) := by
  unfold t36StationaryEntryAtom
  exact .conj (.conj (.eqZero _) (.ltZero _)) (.ltZero _)

/-- An enlarged entry atom fixes precisely its encoded isolated root. -/
theorem t36StationaryEntryAtom_eval_iff {q m : ℕ}
    (C : AlgebraicRealCode) (a : Fin q) (i j : Fin m)
    (v : Fin (t36StationaryVars q m) → ℝ) :
    T36ETREval (t36StationaryEntryAtom C a i j) v ↔
      v (t36StationaryEntryVar a i j) = C.decode := by
  let k := t36StationaryEntryVar a i j
  change
    ((t36IntegerPolynomialPoly C.polynomial k).eval v = 0 ∧
      (T36Poly.sub (.const C.lower) (.var k)).eval v < 0) ∧
      (T36Poly.sub (.var k) (.const C.upper)).eval v < 0 ↔
        v k = C.decode
  rw [t36IntegerPolynomialPoly_eval]
  simp only [T36Poly.eval_sub, T36Poly.eval_const, T36Poly.eval_var]
  constructor
  · rintro ⟨⟨hroot, hlower⟩, hupper⟩
    exact C.root_eq_decode
      ⟨sub_lt_zero.mp hlower, sub_lt_zero.mp hupper, hroot⟩
  · intro h
    rw [h]
    exact ⟨⟨C.decode_isRoot.2.2,
      sub_lt_zero.mpr C.decode_isRoot.1⟩,
      sub_lt_zero.mpr C.decode_isRoot.2.1⟩

/-- All algebraic entries are pinned to their isolated decoded roots. -/
def t36StationaryEntries {q m : ℕ} (I : T36InputCode q m) :
    T36ETRFormula (t36StationaryVars q m) :=
  t36StationaryAndFin (fun a : Fin q =>
    t36StationaryAndFin (fun i : Fin m =>
      t36StationaryAndFin (fun j : Fin m =>
        t36StationaryEntryAtom (I.entries.entries a i j) a i j)))

/-- The enlarged entry constraints have the committed assignment semantics. -/
theorem t36StationaryEntries_eval_iff {q m : ℕ}
    (I : T36InputCode q m)
    (v : Fin (t36StationaryVars q m) → ℝ) :
    T36ETREval (t36StationaryEntries I) v ↔
      T36EntryVariableAssignment I.entries.entries
        (fun k => v (Fin.castAdd (t36StationaryExtraVars q m) k)) := by
  unfold t36StationaryEntries
  simp only [t36StationaryAndFin_eval,
    t36StationaryEntryAtom_eval_iff,
    T36EntryVariableAssignment, t36StationaryEntryVar]

/-- The enlarged entry conjunction is semantically the old entry formula. -/
theorem t36StationaryEntries_restrictedEval {q m : ℕ}
    (I : T36InputCode q m)
    (v : Fin (t36StationaryVars q m) → ℝ) :
    T36ETREval (t36StationaryEntries I) v ↔
      T36ETREval (t36EntryEncodingFormula I)
        (fun k => v (Fin.castAdd (t36StationaryExtraVars q m) k)) :=
  (t36StationaryEntries_eval_iff I v).trans
    (t36EntryEncodingFormula_eval_iff I
      (fun k => v (Fin.castAdd (t36StationaryExtraVars q m) k))).symm

/-- The polynomial q*pi_j minus the unnormalized averaged action. -/
def t36StationaryRowPoly {q m : ℕ} (j : Fin m) :
    T36Poly (t36StationaryVars q m) :=
  T36Poly.sub
    (.mul (.const (q : ℚ)) (.var (t36StationaryPiVar j)))
    (T36Poly.sumFin q (fun a =>
      T36Poly.sumFin m (fun i =>
        .mul (.var (t36StationaryPiVar i))
          (.var (t36StationaryEntryVar a i j)))))

/-- The polynomial requiring total row mass one. -/
def t36StationaryMassPoly {q m : ℕ} :
    T36Poly (t36StationaryVars q m) :=
  T36Poly.sub
    (T36Poly.sumFin m (fun i => .var (t36StationaryPiVar i)))
    (.const 1)

/-- The (i,j) entry of M_a B minus B C_a. -/
def t36StationaryInvariantPoly {q m : ℕ}
    (a : Fin q) (i j : Fin m) :
    T36Poly (t36StationaryVars q m) :=
  T36Poly.sub
    (T36Poly.sumFin m (fun k =>
      .mul (.var (t36StationaryEntryVar a i k))
        (.var (t36StationaryBVar k j))))
    (T36Poly.sumFin m (fun k =>
      .mul (.var (t36StationaryBVar i k))
        (.var (t36StationaryCVar a k j))))

/-- The i-th component of (I-M_a)1 minus B*d_a. -/
def t36StationaryDefectPoly {q m : ℕ}
    (a : Fin q) (i : Fin m) :
    T36Poly (t36StationaryVars q m) :=
  T36Poly.sub
    (T36Poly.sub (.const 1)
      (T36Poly.sumFin m (fun j =>
        .var (t36StationaryEntryVar a i j))))
    (T36Poly.sumFin m (fun k =>
      .mul (.var (t36StationaryBVar i k))
        (.var (t36StationaryDVar a k))))

/-- The j-th component of the annihilating row pi*B. -/
def t36StationaryAnnihilatorPoly {q m : ℕ} (j : Fin m) :
    T36Poly (t36StationaryVars q m) :=
  T36Poly.sumFin m (fun i =>
    .mul (.var (t36StationaryPiVar i))
      (.var (t36StationaryBVar i j)))

/-- The stationary average equations. -/
def t36StationaryRowEquations (q m : ℕ) :
    T36ETRFormula (t36StationaryVars q m) :=
  t36StationaryAndFin (fun j : Fin m =>
    .eqZero (t36StationaryRowPoly j))

/-- The unit-mass equation. -/
def t36StationaryMassEquation (q m : ℕ) :
    T36ETRFormula (t36StationaryVars q m) :=
  .eqZero t36StationaryMassPoly

/-- The invariant-subspace equations M_a B = B C_a. -/
def t36StationaryInvariantEquations (q m : ℕ) :
    T36ETRFormula (t36StationaryVars q m) :=
  t36StationaryAndFin (fun a : Fin q =>
    t36StationaryAndFin (fun i : Fin m =>
      t36StationaryAndFin (fun j : Fin m =>
        .eqZero (t36StationaryInvariantPoly a i j))))

/-- The defect membership equations (I-M_a)1 = B*d_a. -/
def t36StationaryDefectEquations (q m : ℕ) :
    T36ETRFormula (t36StationaryVars q m) :=
  t36StationaryAndFin (fun a : Fin q =>
    t36StationaryAndFin (fun i : Fin m =>
      .eqZero (t36StationaryDefectPoly a i)))

/-- The row-annihilator equations pi*B = 0. -/
def t36StationaryAnnihilatorEquations (q m : ℕ) :
    T36ETRFormula (t36StationaryVars q m) :=
  t36StationaryAndFin (fun j : Fin m =>
    .eqZero (t36StationaryAnnihilatorPoly j))

/-- All quantifier-free certificate clauses in one variable space. -/
def t36StationaryOpenETR {q m : ℕ} (I : T36InputCode q m) :
    T36ETRFormula (t36StationaryVars q m) :=
  t36AndList
    [t36StationaryEntries I,
      t36StationaryRowEquations q m,
      t36StationaryMassEquation q m,
      t36StationaryInvariantEquations q m,
      t36StationaryDefectEquations q m,
      t36StationaryAnnihilatorEquations q m]

/-- An ordinary executable formula builder, with all variables bound. -/
def t36StationaryETR {q m : ℕ} (I : T36InputCode q m) :
    T36ETRFormula 0 :=
  t36CloseFormula (t36StationaryVars q m) (t36StationaryOpenETR I)

/-- Every atom in the open body is quantifier-free. -/
theorem t36StationaryOpenETR_quantifierFree {q m : ℕ}
    (I : T36InputCode q m) :
    T36ETRQuantifierFree (t36StationaryOpenETR I) := by
  unfold t36StationaryOpenETR
  apply t36AndList_quantifierFree
  intro φ hφ
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hφ
  rcases hφ with rfl | rfl | rfl | rfl | rfl | rfl
  · unfold t36StationaryEntries
    apply t36StationaryAndFin_quantifierFree
    intro a
    apply t36StationaryAndFin_quantifierFree
    intro i
    apply t36StationaryAndFin_quantifierFree
    intro j
    exact t36StationaryEntryAtom_quantifierFree _ a i j
  · unfold t36StationaryRowEquations
    apply t36StationaryAndFin_quantifierFree
    intro j
    exact .eqZero _
  · unfold t36StationaryMassEquation
    exact .eqZero _
  · unfold t36StationaryInvariantEquations
    apply t36StationaryAndFin_quantifierFree
    intro a
    apply t36StationaryAndFin_quantifierFree
    intro i
    apply t36StationaryAndFin_quantifierFree
    intro j
    exact .eqZero _
  · unfold t36StationaryDefectEquations
    apply t36StationaryAndFin_quantifierFree
    intro a
    apply t36StationaryAndFin_quantifierFree
    intro i
    exact .eqZero _
  · unfold t36StationaryAnnihilatorEquations
    apply t36StationaryAndFin_quantifierFree
    intro j
    exact .eqZero _

/-- The closed stationary sentence is existential-positive. -/
theorem t36StationaryETR_existentialPositive {q m : ℕ}
    (I : T36InputCode q m) :
    T36ETRExistentialPositive (t36StationaryETR I) := by
  unfold t36StationaryETR
  exact t36CloseFormula_quantifierFree _ _
    (t36StationaryOpenETR_quantifierFree I)

/-- Closing the stationary formula is precisely existential valuation. -/
theorem t36StationaryETR_satisfiable_iff_open {q m : ℕ}
    (I : T36InputCode q m) :
    T36ETRSatisfiable (t36StationaryETR I) ↔
      ∃ v : Fin (t36StationaryVars q m) → ℝ,
        T36ETREval (t36StationaryOpenETR I) v := by
  unfold t36StationaryETR
  exact t36CloseFormula_satisfiable_iff _

end Agafonov

#print axioms Agafonov.t36StationaryVars_count
#print axioms Agafonov.t36StationaryAndFin_eval
#print axioms Agafonov.t36StationaryAndFin_quantifierFree
#print axioms Agafonov.t36StationaryEntryAtom_quantifierFree
#print axioms Agafonov.t36StationaryEntryAtom_eval_iff
#print axioms Agafonov.t36StationaryEntries_eval_iff
#print axioms Agafonov.t36StationaryEntries_restrictedEval
#print axioms Agafonov.t36StationaryOpenETR_quantifierFree
#print axioms Agafonov.t36StationaryETR_existentialPositive
#print axioms Agafonov.t36StationaryETR_satisfiable_iff_open
