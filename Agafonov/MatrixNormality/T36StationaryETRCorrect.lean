import Agafonov.MatrixNormality.T36StationaryETR
import Agafonov.MatrixNormality.T36InvariantSubspaceCertificate
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.Ring

/-!
# Semantic correctness of the stationary ETR sentence for Theorem 36

For Bienvenu, Cifuentes, and Gimbert, Theorem 36
(arXiv:2604.12457v1), the existential-real sentence for a
stationary mass-stable row is equivalent to a real matrix
certificate. The proof uses the exact entry encoding and the
invariant-subspace characterization of mass preservation.
-/

namespace Agafonov

open scoped BigOperators

private def t36ReadEntries {q m : ℕ}
    (v : Fin (t36StationaryVars q m) → ℝ) :
    Fin q → Matrix (Fin m) (Fin m) ℝ :=
  fun a i j => v (t36StationaryEntryVar a i j)

private def t36ReadPi {q m : ℕ}
    (v : Fin (t36StationaryVars q m) → ℝ) : Fin m → ℝ :=
  fun i => v (t36StationaryPiVar i)

private def t36ReadB {q m : ℕ}
    (v : Fin (t36StationaryVars q m) → ℝ) :
    Matrix (Fin m) (Fin m) ℝ :=
  fun i j => v (t36StationaryBVar i j)

private def t36ReadC {q m : ℕ}
    (v : Fin (t36StationaryVars q m) → ℝ) :
    Fin q → Matrix (Fin m) (Fin m) ℝ :=
  fun a i j => v (t36StationaryCVar a i j)

private def t36ReadD {q m : ℕ}
    (v : Fin (t36StationaryVars q m) → ℝ) :
    Fin q → (Fin m → ℝ) :=
  fun a i => v (t36StationaryDVar a i)

/-- The row equation is the real, unnormalized average action. -/
private theorem t36StationaryRows_eval {q m : ℕ}
    (v : Fin (t36StationaryVars q m) → ℝ) :
    T36ETREval (t36StationaryRowEquations q m) v ↔
      ∀ j : Fin m, (q : ℝ) * t36ReadPi v j =
        ∑ a : Fin q, ∑ i : Fin m,
          (t36ReadPi v i * t36ReadEntries v a i j) := by
  simp [t36StationaryRowEquations, t36StationaryAndFin_eval,
    t36StationaryRowPoly, T36ETREval, T36Poly.eval_sumFin,
    t36ReadPi, t36ReadEntries, sub_eq_zero]

/-- The mass atom evaluates to unit row mass. -/
private theorem t36StationaryMass_eval {q m : ℕ}
    (v : Fin (t36StationaryVars q m) → ℝ) :
    T36ETREval (t36StationaryMassEquation q m) v ↔
      RowMass (t36ReadPi v) = 1 := by
  simp [t36StationaryMassEquation, t36StationaryMassPoly,
    T36ETREval, T36Poly.eval_sumFin, t36ReadPi,
    RowMass, sub_eq_zero]

/-- The two matrix products in the invariance atom have their usual semantics. -/
private theorem t36StationaryInvariant_eval {q m : ℕ}
    (v : Fin (t36StationaryVars q m) → ℝ) :
    T36ETREval (t36StationaryInvariantEquations q m) v ↔
      ∀ a : Fin q,
        t36ReadEntries v a * t36ReadB v =
          t36ReadB v * t36ReadC v a := by
  simp [t36StationaryInvariantEquations, t36StationaryAndFin_eval,
    t36StationaryInvariantPoly, T36ETREval, T36Poly.eval_sumFin,
    Matrix.ext_iff, sub_eq_zero]
  constructor
  · intro h a
    ext i j
    exact congrFun (congrFun (h a) i) j
  · intro h a
    funext i j
    exact congrFun (congrFun (h a) i) j

/-- The one-letter mass defects are in the range of B. -/
private theorem t36StationaryDefects_eval {q m : ℕ}
    (v : Fin (t36StationaryVars q m) → ℝ) :
    T36ETREval (t36StationaryDefectEquations q m) v ↔
      ∀ a : Fin q,
        riskDefectVector (t36ReadEntries v) a =
          (t36ReadB v).mulVec (t36ReadD v a) := by
  simp [t36StationaryDefectEquations, t36StationaryAndFin_eval,
    t36StationaryDefectPoly, T36ETREval, T36Poly.eval_sumFin,
    t36ReadEntries, t36ReadB, t36ReadD, riskDefectVector,
    Matrix.mulVec, dotProduct, funext_iff, sub_eq_zero]

/-- The annihilator atoms mean that pi B is the zero row. -/
private theorem t36StationaryAnnihilator_eval {q m : ℕ}
    (v : Fin (t36StationaryVars q m) → ℝ) :
    T36ETREval (t36StationaryAnnihilatorEquations q m) v ↔
      Matrix.vecMul (t36ReadPi v) (t36ReadB v) = 0 := by
  simp [t36StationaryAnnihilatorEquations, t36StationaryAndFin_eval,
    t36StationaryAnnihilatorPoly, T36ETREval,
    T36Poly.eval_sumFin, t36ReadPi, t36ReadB,
    Matrix.vecMul, dotProduct, funext_iff]

/-- A six-clause conjunction has exactly its six conjuncts. -/
private theorem t36StationarySix_eval {n : ℕ}
    (a b c d e f : T36ETRFormula n) (v : Fin n → ℝ) :
    T36ETREval (t36AndList [a, b, c, d, e, f]) v ↔
      T36ETREval a v ∧ T36ETREval b v ∧
        T36ETREval c v ∧ T36ETREval d v ∧
          T36ETREval e v ∧ T36ETREval f v := by
  rw [t36AndList_eval]
  simp

/-- The open formula is exactly an encoded matrix/subspace certificate. -/
private theorem t36StationaryOpen_eval {q m : ℕ}
    (I : T36InputCode q m)
    (v : Fin (t36StationaryVars q m) → ℝ) :
    T36ETREval (t36StationaryOpenETR I) v ↔
      t36ReadEntries v =
          decodeAlgebraicMatrixFamily I.entries.entries ∧
        (∀ j : Fin m, (q : ℝ) * t36ReadPi v j =
          ∑ a : Fin q, ∑ i : Fin m,
            (t36ReadPi v i * t36ReadEntries v a i j)) ∧
        RowMass (t36ReadPi v) = 1 ∧
        (∀ a, t36ReadEntries v a * t36ReadB v =
          t36ReadB v * t36ReadC v a) ∧
        (∀ a, riskDefectVector (t36ReadEntries v) a =
          (t36ReadB v).mulVec (t36ReadD v a)) ∧
        Matrix.vecMul (t36ReadPi v) (t36ReadB v) = 0 := by
  change T36ETREval
    (t36AndList
      [t36StationaryEntries I,
       t36StationaryRowEquations q m,
       t36StationaryMassEquation q m,
       t36StationaryInvariantEquations q m,
       t36StationaryDefectEquations q m,
       t36StationaryAnnihilatorEquations q m]) v ↔ _
  rw [t36StationarySix_eval, t36StationaryRows_eval,
    t36StationaryMass_eval, t36StationaryInvariant_eval,
    t36StationaryDefects_eval, t36StationaryAnnihilator_eval,
    t36StationaryEntries_eval_iff]
  have hentries :
      T36EntryVariableAssignment I.entries.entries
          (fun k => v (Fin.castAdd (t36StationaryExtraVars q m) k)) ↔
        t36ReadEntries v =
          decodeAlgebraicMatrixFamily I.entries.entries := by
    change (∀ a i j,
      v (t36StationaryEntryVar a i j) =
        (I.entries.entries a i j).decode) ↔ _
    constructor
    · intro h
      funext a i j
      exact h a i j
    · intro h a i j
      exact congrFun (congrFun (congrFun h a) i) j
  rw [hentries]

/-- A coordinate form of average stationarity, without division by q. -/
private theorem t36StationaryAverage_iff {q m : ℕ}
    (hq : 0 < q) (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (pi : Fin m → ℝ) :
    (∀ j : Fin m, (q : ℝ) * pi j =
      ∑ a : Fin q, ∑ i : Fin m, (pi i * M a i j)) ↔
      Matrix.vecMul pi (t36AverageMatrix M) = pi := by
  have hqne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  have hmul (j : Fin m) :
      (q : ℝ) * (Matrix.vecMul pi (t36AverageMatrix M)) j =
        ∑ a : Fin q, ∑ i : Fin m, (pi i * M a i j) := by
    change (q : ℝ) *
        (∑ i : Fin m, pi i * t36AverageMatrix M i j) = _
    simp only [t36AverageMatrix, Matrix.smul_apply,
      Matrix.sum_apply, smul_eq_mul]
    rw [Finset.mul_sum]
    calc
      (∑ i : Fin m,
          (q : ℝ) * (pi i * ((q : ℝ)⁻¹ *
            ∑ a : Fin q, M a i j))) =
          ∑ i : Fin m, pi i * ∑ a : Fin q, M a i j := by
        apply Finset.sum_congr rfl
        intro i _
        calc
          (q : ℝ) * (pi i * ((q : ℝ)⁻¹ *
              ∑ a : Fin q, M a i j)) =
              ((q : ℝ) * (q : ℝ)⁻¹) *
                (pi i * ∑ a : Fin q, M a i j) := by ring
          _ = pi i * ∑ a : Fin q, M a i j := by
            rw [mul_inv_cancel₀ hqne, one_mul]
      _ = ∑ i : Fin m, ∑ a : Fin q, (pi i * M a i j) := by
        simp only [Finset.mul_sum]
      _ = ∑ a : Fin q, ∑ i : Fin m, (pi i * M a i j) := by
        rw [Finset.sum_comm]
  constructor
  · intro h
    funext j
    apply (mul_left_cancel₀ hqne)
    exact (hmul j).trans (h j).symm
  · intro h j
    rw [← hmul j, congrFun h j]

/-- Flatten a square real matrix in the canonical product order. -/
private def t36FlatB {m : ℕ} (B : Matrix (Fin m) (Fin m) ℝ) :
    Fin (m * m) → ℝ :=
  fun t =>
    let ij : Fin m × Fin m := finProdFinEquiv.symm t
    B ij.1 ij.2

/-- Flatten a letter-indexed family of square real matrices. -/
private def t36FlatC {q m : ℕ}
    (C : Fin q → Matrix (Fin m) (Fin m) ℝ) :
    Fin (q * m * m) → ℝ :=
  fun t =>
    let ij : Fin (q * m) × Fin m := finProdFinEquiv.symm t
    let ai : Fin q × Fin m := finProdFinEquiv.symm ij.1
    C ai.1 ai.2 ij.2

/-- Flatten a family of defect coefficient columns. -/
private def t36FlatD {q m : ℕ}
    (d : Fin q → Fin m → ℝ) : Fin (q * m) → ℝ :=
  fun t =>
    let ai : Fin q × Fin m := finProdFinEquiv.symm t
    d ai.1 ai.2

/-- The B block's row-major index agrees with Fin's product index. -/
private theorem t36StationaryBVar_flat {q m : ℕ} (i j : Fin m) :
    t36StationaryBVar (q := q) i j =
      Fin.natAdd (T36MatrixEntryVars q m)
        (Fin.natAdd m
          (Fin.castAdd (q * m * m + q * m)
            (finProdFinEquiv (i, j)))) := by
  apply Fin.ext
  change T36MatrixEntryVars q m + (m + (i.val * m + j.val)) =
    T36MatrixEntryVars q m + (m + (j.val + m * i.val))
  ring

/-- The C block uses the committed letter-major indexing. -/
private theorem t36StationaryCVar_flat {q m : ℕ}
    (a : Fin q) (i j : Fin m) :
    t36StationaryCVar a i j =
      Fin.natAdd (T36MatrixEntryVars q m)
        (Fin.natAdd m (Fin.natAdd (m * m)
          (Fin.castAdd (q * m)
            (finProdFinEquiv (finProdFinEquiv (a, i), j))))) := by
  apply Fin.ext
  change
    T36MatrixEntryVars q m +
      (m + (m * m + (a.val * (m * m) + i.val * m + j.val))) =
    T36MatrixEntryVars q m +
      (m + (m * m + (j.val + m * (i.val + m * a.val))))
  ring

/-- The d block's row-major index agrees with Fin's product index. -/
private theorem t36StationaryDVar_flat {q m : ℕ}
    (a : Fin q) (i : Fin m) :
    t36StationaryDVar a i =
      Fin.natAdd (T36MatrixEntryVars q m)
        (Fin.natAdd m (Fin.natAdd (m * m)
          (Fin.natAdd (q * m * m)
            (finProdFinEquiv (a, i))))) := by
  apply Fin.ext
  change
    T36MatrixEntryVars q m +
      (m + (m * m + (q * m * m + (a.val * m + i.val)))) =
    T36MatrixEntryVars q m +
      (m + (m * m + (q * m * m + (i.val + m * a.val))))
  ring

/-- A real valuation assembled blockwise, including decoded entries. -/
private noncomputable def t36StationaryWitness {q m : ℕ}
    (I : T36InputCode q m)
    (pi : Fin m → ℝ)
    (B : Matrix (Fin m) (Fin m) ℝ)
    (C : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (d : Fin q → Fin m → ℝ) :
    Fin (t36StationaryVars q m) → ℝ :=
  Fin.append
    (t36WitnessValuation I.entries.entries (fun _ => 0) 0)
    (Fin.append pi
      (Fin.append (t36FlatB B)
        (Fin.append (t36FlatC C) (t36FlatD d))))

private theorem t36Witness_entries {q m : ℕ}
    (I : T36InputCode q m)
    (pi : Fin m → ℝ) (B : Matrix (Fin m) (Fin m) ℝ)
    (C : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (d : Fin q → Fin m → ℝ)
    (a : Fin q) (i j : Fin m) :
    t36StationaryWitness I pi B C d (t36StationaryEntryVar a i j) =
      (I.entries.entries a i j).decode := by
  simpa only [t36StationaryWitness, t36StationaryEntryVar,
    Fin.append_left] using
      (t36WitnessValuation_entries I.entries.entries
        (fun _ => 0) 0 a i j)

private theorem t36Witness_pi {q m : ℕ}
    (I : T36InputCode q m)
    (pi : Fin m → ℝ) (B : Matrix (Fin m) (Fin m) ℝ)
    (C : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (d : Fin q → Fin m → ℝ) (i : Fin m) :
    t36StationaryWitness I pi B C d (t36StationaryPiVar i) =
      pi i := by
  simp only [t36StationaryWitness, t36StationaryPiVar,
    Fin.append_right, Fin.append_left]

private theorem t36Witness_B {q m : ℕ}
    (I : T36InputCode q m)
    (pi : Fin m → ℝ) (B : Matrix (Fin m) (Fin m) ℝ)
    (C : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (d : Fin q → Fin m → ℝ) (i j : Fin m) :
    t36StationaryWitness I pi B C d (t36StationaryBVar i j) =
      B i j := by
  rw [t36StationaryBVar_flat]
  unfold t36StationaryWitness
  erw [Fin.append_right]
  erw [Fin.append_right]
  erw [Fin.append_left]
  simp [t36FlatB]

private theorem t36Witness_C {q m : ℕ}
    (I : T36InputCode q m)
    (pi : Fin m → ℝ) (B : Matrix (Fin m) (Fin m) ℝ)
    (C : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (d : Fin q → Fin m → ℝ)
    (a : Fin q) (i j : Fin m) :
    t36StationaryWitness I pi B C d (t36StationaryCVar a i j) =
      C a i j := by
  rw [t36StationaryCVar_flat]
  unfold t36StationaryWitness
  erw [Fin.append_right]
  erw [Fin.append_right]
  erw [Fin.append_right]
  erw [Fin.append_left]
  simp [t36FlatC]

private theorem t36Witness_D {q m : ℕ}
    (I : T36InputCode q m)
    (pi : Fin m → ℝ) (B : Matrix (Fin m) (Fin m) ℝ)
    (C : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (d : Fin q → Fin m → ℝ) (a : Fin q) (i : Fin m) :
    t36StationaryWitness I pi B C d (t36StationaryDVar a i) =
      d a i := by
  rw [t36StationaryDVar_flat]
  unfold t36StationaryWitness
  erw [Fin.append_right]
  erw [Fin.append_right]
  erw [Fin.append_right]
  erw [Fin.append_right]
  simp [t36FlatD]

/-- Every block of the explicit witness valuation has its intended value. -/
private theorem t36Witness_values {q m : ℕ}
    (I : T36InputCode q m)
    (pi : Fin m → ℝ) (B : Matrix (Fin m) (Fin m) ℝ)
    (C : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (d : Fin q → Fin m → ℝ) :
    let v := t36StationaryWitness I pi B C d
    t36ReadEntries v = decodeAlgebraicMatrixFamily I.entries.entries ∧
      t36ReadPi v = pi ∧ t36ReadB v = B ∧
        t36ReadC v = C ∧ t36ReadD v = d := by
  change
    t36ReadEntries (t36StationaryWitness I pi B C d) =
        decodeAlgebraicMatrixFamily I.entries.entries ∧
      t36ReadPi (t36StationaryWitness I pi B C d) = pi ∧
        t36ReadB (t36StationaryWitness I pi B C d) = B ∧
        t36ReadC (t36StationaryWitness I pi B C d) = C ∧
        t36ReadD (t36StationaryWitness I pi B C d) = d
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · funext a i j
    exact t36Witness_entries I pi B C d a i j
  · funext i
    exact t36Witness_pi I pi B C d i
  · ext i j
    exact t36Witness_B I pi B C d i j
  · funext a
    ext i j
    exact t36Witness_C I pi B C d a i j
  · funext a i
    exact t36Witness_D I pi B C d a i

/-- Theorem 36 stationary ETR is satisfiable exactly for a unit-mass
stationary row preserving mass along every finite word. -/
theorem t36StationaryETR_correct {q m : ℕ}
    (I : T36InputCode q m) :
    T36ETRSatisfiable (t36StationaryETR I) ↔
      ∃ pi : Fin m → ℝ,
        Matrix.vecMul pi
          (t36AverageMatrix
            (decodeAlgebraicMatrixFamily I.entries.entries)) = pi ∧
        RowMass pi = 1 ∧
        MassStableRow
          (decodeAlgebraicMatrixFamily I.entries.entries) pi := by
  let M : Fin q → Matrix (Fin m) (Fin m) ℝ :=
    decodeAlgebraicMatrixFamily I.entries.entries
  rw [t36StationaryETR_satisfiable_iff_open]
  constructor
  · rintro ⟨v, hv⟩
    obtain ⟨hentry, hrow, hmass, hC, hd, hzero⟩ :=
      (t36StationaryOpen_eval I v).mp hv
    let pi := t36ReadPi v
    let B := t36ReadB v
    let C := t36ReadC v
    let d := t36ReadD v
    have hrow' : ∀ j : Fin m, (q : ℝ) * pi j =
        ∑ a : Fin q, ∑ i : Fin m, (pi i * M a i j) := by
      simpa only [hentry] using hrow
    have hfix : Matrix.vecMul pi (t36AverageMatrix M) = pi :=
      (t36StationaryAverage_iff I.alphabet_pos M pi).mp hrow'
    have hstable : MassStableRow M pi := by
      apply (massStableRow_iff_invariantSubspaceCertificate M pi).mpr
      refine ⟨B, C, d, ?_, ?_, hzero⟩
      · simpa only [hentry] using hC
      · simpa only [hentry] using hd
    exact ⟨pi, hfix, hmass, hstable⟩
  · rintro ⟨pi, hfix, hmass, hstable⟩
    obtain ⟨B, C, d, hC, hd, hzero⟩ :=
      (massStableRow_iff_invariantSubspaceCertificate M pi).mp hstable
    let v := t36StationaryWitness I pi B C d
    have hvalues :
        t36ReadEntries v = M ∧ t36ReadPi v = pi ∧
          t36ReadB v = B ∧ t36ReadC v = C ∧ t36ReadD v = d := by
      change
        t36ReadEntries (t36StationaryWitness I pi B C d) = M ∧
          t36ReadPi (t36StationaryWitness I pi B C d) = pi ∧
            t36ReadB (t36StationaryWitness I pi B C d) = B ∧
              t36ReadC (t36StationaryWitness I pi B C d) = C ∧
                t36ReadD (t36StationaryWitness I pi B C d) = d
      exact t36Witness_values I pi B C d
    obtain ⟨hentry, hpi, hB, hC', hd'⟩ := hvalues
    refine ⟨v, (t36StationaryOpen_eval I v).mpr ?_⟩
    have hrows : ∀ j : Fin m, (q : ℝ) * pi j =
        ∑ a : Fin q, ∑ i : Fin m, (pi i * M a i j) :=
      (t36StationaryAverage_iff I.alphabet_pos M pi).mpr hfix
    refine ⟨hentry, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hentry, hpi]
      exact hrows
    · rw [hpi]
      exact hmass
    · rw [hentry, hB, hC']
      exact hC
    · rw [hentry, hB, hd']
      exact hd
    · rw [hpi, hB]
      exact hzero

/-- The stationary ETR sentence is equivalent to Case 2 of Theorem 36. -/
theorem t36StationaryETR_iff_caseTwoSentence {q m : ℕ}
    (I : T36InputCode q m) :
    T36ETRSatisfiable (t36StationaryETR I) ↔
      T36CaseTwoSentence I :=
  (t36StationaryETR_correct I).trans
    (t36_caseTwoSentence_iff_stationary I).symm

end Agafonov

#print axioms Agafonov.t36StationaryETR_correct
#print axioms Agafonov.t36StationaryETR_iff_caseTwoSentence
