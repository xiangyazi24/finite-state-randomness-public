import Agafonov.MatrixNormality.RiskDefectIdentity
import Mathlib.Tactic.Ring

/-!
# Exact algebraic-real input specifications

An algebraic real is represented by integer-polynomial syntax, a
rational isolating interval, uniqueness of the root in that interval,
and a certified sign. The decoder selects the unique represented root.
The sign and equality reflection theorems connect this exact
specification to real inequalities and equality.

The matrix-family layer records entrywise nonnegativity and the finite
row-sum inequalities equivalent to superfairness. These are the
algebraic input specifications used before Lemma 35 and in the
finite-input discussion of Bienvenu, Cifuentes, and Gimbert,
arXiv:2604.12457v1, pp. 32--33.
-/

namespace Agafonov

open scoped BigOperators

/-- Syntax for a polynomial with integer coefficients. -/
inductive IntegerPolynomial where
  | constant : ℤ → IntegerPolynomial
  | indeterminate : IntegerPolynomial
  | add : IntegerPolynomial → IntegerPolynomial → IntegerPolynomial
  | multiply : IntegerPolynomial → IntegerPolynomial → IntegerPolynomial
  | negate : IntegerPolynomial → IntegerPolynomial

/-- Evaluation of integer-polynomial syntax at a real number. -/
def IntegerPolynomial.eval : IntegerPolynomial → ℝ → ℝ
  | .constant c, _ => (c : ℝ)
  | .indeterminate, x => x
  | .add p r, x => p.eval x + r.eval x
  | .multiply p r, x => p.eval x * r.eval x
  | .negate p, x => -p.eval x

/-- The three possible exact signs of an algebraic real. -/
inductive AlgebraicRealSign where
  | negative
  | zero
  | positive
  deriving DecidableEq, Repr

/-- The proposition certified by a sign tag. -/
def AlgebraicRealSign.HasSign : AlgebraicRealSign → ℝ → Prop
  | .negative, x => x < 0
  | .zero, x => x = 0
  | .positive, x => 0 < x

/-- A real root lying in a rational interval. -/
def IsRootIn (p : IntegerPolynomial) (lower upper : ℚ) (x : ℝ) : Prop :=
  (lower : ℝ) < x ∧ x < (upper : ℝ) ∧ p.eval x = 0

/-- An exact algebraic-real specification: an integer polynomial and a
rational interval isolate one real root, and the sign field certifies
the sign of that root. This is the algebraic-number input format used
in the discussion preceding Lemma 35, pp. 32--33. -/
structure AlgebraicRealCode where
  polynomial : IntegerPolynomial
  lower : ℚ
  upper : ℚ
  interval_nonempty : lower < upper
  root_exists : ∃ x : ℝ, IsRootIn polynomial lower upper x
  root_unique : ∀ x y : ℝ,
    IsRootIn polynomial lower upper x →
    IsRootIn polynomial lower upper y → x = y
  sign : AlgebraicRealSign
  sign_correct : ∀ x : ℝ, IsRootIn polynomial lower upper x →
    sign.HasSign x

namespace AlgebraicRealCode

/-- The selected real root of an algebraic-real specification. -/
noncomputable def decode (c : AlgebraicRealCode) : ℝ :=
  Classical.choose c.root_exists

/-- The decoded value satisfies its polynomial and isolating interval. -/
theorem decode_isRoot (c : AlgebraicRealCode) :
    IsRootIn c.polynomial c.lower c.upper c.decode :=
  Classical.choose_spec c.root_exists

/-- The isolating interval makes the decoded root the only represented
root in that interval. -/
theorem root_eq_decode (c : AlgebraicRealCode) {x : ℝ}
    (hx : IsRootIn c.polynomial c.lower c.upper x) :
    x = c.decode :=
  c.root_unique x c.decode hx c.decode_isRoot

/-- The certified sign is the actual sign of the decoded root. -/
theorem decode_sign (c : AlgebraicRealCode) :
    c.sign.HasSign c.decode :=
  c.sign_correct c.decode c.decode_isRoot

/-- Positivity of the decoded real is reflected exactly by its sign tag. -/
theorem decode_pos_iff_sign_positive (c : AlgebraicRealCode) :
    0 < c.decode ↔ c.sign = AlgebraicRealSign.positive := by
  cases hs : c.sign with
  | negative =>
      have hneg : c.decode < 0 := by
        simpa [AlgebraicRealSign.HasSign, hs] using c.decode_sign
      constructor
      · intro hpos
        exact False.elim ((not_lt_of_ge (le_of_lt hneg)) hpos)
      · intro heq
        cases heq
  | zero =>
      have hzero : c.decode = 0 := by
        simpa [AlgebraicRealSign.HasSign, hs] using c.decode_sign
      constructor
      · intro hpos
        rw [hzero] at hpos
        exact False.elim ((lt_irrefl (0 : ℝ)) hpos)
      · intro heq
        cases heq
  | positive =>
      have hpos : 0 < c.decode := by
        simpa [AlgebraicRealSign.HasSign, hs] using c.decode_sign
      constructor
      · intro _
        rfl
      · intro _
        exact hpos

/-- Vanishing of the decoded real is reflected exactly by its sign tag. -/
theorem decode_zero_iff_sign_zero (c : AlgebraicRealCode) :
    c.decode = 0 ↔ c.sign = AlgebraicRealSign.zero := by
  cases hs : c.sign with
  | negative =>
      have hneg : c.decode < 0 := by
        simpa [AlgebraicRealSign.HasSign, hs] using c.decode_sign
      constructor
      · intro hzero
        rw [hzero] at hneg
        exact False.elim ((lt_irrefl (0 : ℝ)) hneg)
      · intro heq
        cases heq
  | zero =>
      have hzero : c.decode = 0 := by
        simpa [AlgebraicRealSign.HasSign, hs] using c.decode_sign
      constructor
      · intro _
        rfl
      · intro _
        exact hzero
  | positive =>
      have hpos : 0 < c.decode := by
        simpa [AlgebraicRealSign.HasSign, hs] using c.decode_sign
      constructor
      · intro hzero
        rw [hzero] at hpos
        exact False.elim ((lt_irrefl (0 : ℝ)) hpos)
      · intro heq
        cases heq

/-- Negativity of the decoded real is reflected exactly by its sign tag. -/
theorem decode_neg_iff_sign_negative (c : AlgebraicRealCode) :
    c.decode < 0 ↔ c.sign = AlgebraicRealSign.negative := by
  cases hs : c.sign with
  | negative =>
      have hneg : c.decode < 0 := by
        simpa [AlgebraicRealSign.HasSign, hs] using c.decode_sign
      constructor
      · intro _
        rfl
      · intro _
        exact hneg
  | zero =>
      have hzero : c.decode = 0 := by
        simpa [AlgebraicRealSign.HasSign, hs] using c.decode_sign
      constructor
      · intro hneg
        rw [hzero] at hneg
        exact False.elim ((lt_irrefl (0 : ℝ)) hneg)
      · intro heq
        cases heq
  | positive =>
      have hpos : 0 < c.decode := by
        simpa [AlgebraicRealSign.HasSign, hs] using c.decode_sign
      constructor
      · intro hneg
        exact False.elim ((not_lt_of_ge (le_of_lt hpos)) hneg)
      · intro heq
        cases heq

/-- Two algebraic-real codes represent the same real when their
isolated-root specifications have a common root. -/
def SameValue (c d : AlgebraicRealCode) : Prop :=
  ∃ x : ℝ,
    IsRootIn c.polynomial c.lower c.upper x ∧
    IsRootIn d.polynomial d.lower d.upper x

/-- Equality of represented algebraic reals is exactly equality of their
decoded values. The polynomial and interval need not be canonical. -/
theorem sameValue_iff_decode_eq (c d : AlgebraicRealCode) :
    SameValue c d ↔ c.decode = d.decode := by
  constructor
  · rintro ⟨x, hx, hd⟩
    have hcx : x = c.decode := c.root_eq_decode hx
    have hdx : x = d.decode := d.root_eq_decode hd
    calc
      c.decode = x := hcx.symm
      _ = d.decode := hdx
  · intro h
    refine ⟨c.decode, c.decode_isRoot, ?_⟩
    rw [h]
    exact d.decode_isRoot

end AlgebraicRealCode

/-- A family of exact algebraic codes for the entries of a matrix family. -/
abbrev AlgebraicMatrixFamilyCode (q m : ℕ) :=
  Fin q → Matrix (Fin m) (Fin m) AlgebraicRealCode

/-- A square matrix of exact algebraic-real entry codes. -/
abbrev AlgebraicSquareMatrixCode (m : ℕ) :=
  Matrix (Fin m) (Fin m) AlgebraicRealCode

/-- Decode a family of algebraic matrix-entry specifications. -/
noncomputable def decodeAlgebraicMatrixFamily {q m : ℕ}
    (C : AlgebraicMatrixFamilyCode q m) :
    Fin q → Matrix (Fin m) (Fin m) ℝ :=
  fun a i j => (C a i j).decode

/-- Decode a square matrix of algebraic-real entry specifications. -/
noncomputable def decodeAlgebraicSquareMatrix {m : ℕ}
    (C : AlgebraicSquareMatrixCode m) :
    Matrix (Fin m) (Fin m) ℝ :=
  fun i j => (C i j).decode

/-- Entrywise nonnegativity of an algebraic matrix family is recorded
by the zero-or-positive sign tags. -/
def NonnegativeAlgebraicMatrixFamilyCode {q m : ℕ}
    (C : AlgebraicMatrixFamilyCode q m) : Prop :=
  ∀ a i j,
    (C a i j).sign = AlgebraicRealSign.zero ∨
      (C a i j).sign = AlgebraicRealSign.positive

/-- Strict positivity of an algebraic square matrix is recorded by
positive sign tags on all entries. -/
def StrictPositiveAlgebraicSquareMatrixCode {m : ℕ}
    (C : AlgebraicSquareMatrixCode m) : Prop :=
  ∀ i j, (C i j).sign = AlgebraicRealSign.positive

/-- Entrywise nonnegativity of a real matrix family. -/
def NonnegativeEntryCondition {q m : ℕ}
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ) : Prop :=
  ∀ a i j, 0 ≤ M a i j

/-- Decode of zero-or-positive algebraic sign tags gives nonnegative
real matrix entries. -/
theorem decodeAlgebraicMatrixFamily_nonnegative {q m : ℕ}
    (C : AlgebraicMatrixFamilyCode q m)
    (hC : NonnegativeAlgebraicMatrixFamilyCode C) :
    NonnegativeEntryCondition (decodeAlgebraicMatrixFamily C) := by
  intro a i j
  change 0 ≤ (C a i j).decode
  rcases hC a i j with hz | hp
  · have hzero :=
      (AlgebraicRealCode.decode_zero_iff_sign_zero (C a i j)).2 hz
    rw [hzero]
  · exact le_of_lt
      ((AlgebraicRealCode.decode_pos_iff_sign_positive (C a i j)).2 hp)

/-- Decode of positive algebraic sign tags gives a strictly positive
real matrix. -/
theorem decodeAlgebraicSquareMatrix_positive {m : ℕ}
    (C : AlgebraicSquareMatrixCode m)
    (hC : StrictPositiveAlgebraicSquareMatrixCode C) :
    ∀ i j, 0 < decodeAlgebraicSquareMatrix C i j := by
  intro i j
  change 0 < (C i j).decode
  exact
    (AlgebraicRealCode.decode_pos_iff_sign_positive (C i j)).2 (hC i j)

/-- The superfair hypothesis is a finite family of linear inequalities
on the matrix entries: for each row, the sum of all letter-row sums
is at most the alphabet size. -/
def SuperfairEntryCondition {q m : ℕ}
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ) : Prop :=
  ∀ i : Fin m,
    (∑ a : Fin q, (∑ j : Fin m, M a i j)) ≤ (q : ℝ)

/-- Reordering the finite sums expresses the mass after one matrix
application as a weighted sum of the matrix row sums. -/
private theorem t36_rowMass_vecMul_eq_rowSum {m : ℕ}
    (v : Fin m → ℝ) (A : Matrix (Fin m) (Fin m) ℝ) :
    RowMass (Matrix.vecMul v A) =
      ∑ i : Fin m, v i * (∑ j : Fin m, A i j) := by
  change
    (∑ j : Fin m, ∑ i : Fin m, v i * A i j) =
      ∑ i : Fin m, v i * (∑ j : Fin m, A i j)
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]

/-- Sum of child masses is the weighted sum of the total row sums
across letters. -/
private theorem t36_totalChildMass_eq_weightedRowSums {q m : ℕ}
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ) (v : Fin m → ℝ) :
    (∑ a : Fin q, RowMass (Matrix.vecMul v (M a))) =
      ∑ i : Fin m, v i * (∑ a : Fin q, (∑ j : Fin m, M a i j)) := by
  calc
    (∑ a : Fin q, RowMass (Matrix.vecMul v (M a))) =
        ∑ a : Fin q, ∑ i : Fin m, v i * (∑ j : Fin m, M a i j) := by
      apply Finset.sum_congr rfl
      intro a _
      exact t36_rowMass_vecMul_eq_rowSum v (M a)
    _ = ∑ i : Fin m, ∑ a : Fin q, v i * (∑ j : Fin m, M a i j) := by
      rw [Finset.sum_comm]
    _ = ∑ i : Fin m, v i * (∑ a : Fin q, (∑ j : Fin m, M a i j)) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.mul_sum]

/-- Scalar multiplication distributes over the finite row-mass sum. -/
private theorem t36_scaledRowMass_eq {m : ℕ} (q : ℕ)
    (v : Fin m → ℝ) :
    (q : ℝ) * RowMass v = ∑ i : Fin m, v i * (q : ℝ) := by
  simp only [RowMass]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- The row-wise superfair inequalities are equivalent to the original
superfair condition on every nonnegative row. This gives the finite
polynomial input constraints used in Theorem 36. -/
theorem superfairRows_iff_superfairEntryCondition {q m : ℕ}
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ) :
    SuperfairRows M ↔ SuperfairEntryCondition M := by
  constructor
  · intro hsf i
    let e : Fin m → ℝ := fun j => if j = i then 1 else 0
    have he : NonnegRow e := by
      intro j
      by_cases hji : j = i <;> simp [e, hji]
    have hmass : RowMass e = 1 := by
      simp [RowMass, e]
    have hrow (a : Fin q) :
        RowMass (Matrix.vecMul e (M a)) =
          ∑ j : Fin m, M a i j := by
      simp [RowMass, e, Matrix.vecMul, dotProduct]
    calc
      (∑ a : Fin q, (∑ j : Fin m, M a i j)) =
          ∑ a : Fin q, RowMass (Matrix.vecMul e (M a)) := by
        apply Finset.sum_congr rfl
        intro a _
        rw [hrow a]
      _ ≤ (q : ℝ) * RowMass e := hsf e he
      _ = (q : ℝ) := by
        rw [hmass]
        simp
  · intro hEntry v hv
    calc
      (∑ a : Fin q, RowMass (Matrix.vecMul v (M a))) =
          ∑ i : Fin m, v i * (∑ a : Fin q, (∑ j : Fin m, M a i j)) :=
        t36_totalChildMass_eq_weightedRowSums M v
      _ ≤ ∑ i : Fin m, v i * (q : ℝ) :=
        Finset.sum_le_sum
          (fun i _ => mul_le_mul_of_nonneg_left (hEntry i) (hv i))
      _ = (q : ℝ) * RowMass v :=
        (t36_scaledRowMass_eq q v).symm

/-- An algebraic superfair input consists of exact algebraic entry
codes, nonnegative sign certificates, and the finite row-sum
inequalities equivalent to superfairness. -/
structure AlgebraicSuperfairMatrixFamilyCode (q m : ℕ) where
  entries : AlgebraicMatrixFamilyCode q m
  entries_nonnegative : NonnegativeAlgebraicMatrixFamilyCode entries
  superfair_entries :
    SuperfairEntryCondition (decodeAlgebraicMatrixFamily entries)

/-- Decoding an algebraic superfair input yields a nonnegative,
superfair real matrix family. -/
theorem algebraicSuperfairMatrixFamilyCode_decoded_spec
    {q m : ℕ} (C : AlgebraicSuperfairMatrixFamilyCode q m) :
    NonnegativeEntryCondition (decodeAlgebraicMatrixFamily C.entries) ∧
      SuperfairRows (decodeAlgebraicMatrixFamily C.entries) := by
  constructor
  · exact decodeAlgebraicMatrixFamily_nonnegative
      C.entries C.entries_nonnegative
  · exact
      (superfairRows_iff_superfairEntryCondition
        (decodeAlgebraicMatrixFamily C.entries)).2 C.superfair_entries


end Agafonov

#print axioms Agafonov.AlgebraicRealCode.decode_isRoot
#print axioms Agafonov.AlgebraicRealCode.root_eq_decode
#print axioms Agafonov.AlgebraicRealCode.decode_sign
#print axioms Agafonov.AlgebraicRealCode.decode_pos_iff_sign_positive
#print axioms Agafonov.AlgebraicRealCode.decode_zero_iff_sign_zero
#print axioms Agafonov.AlgebraicRealCode.decode_neg_iff_sign_negative
#print axioms Agafonov.AlgebraicRealCode.sameValue_iff_decode_eq
#print axioms Agafonov.decodeAlgebraicMatrixFamily_nonnegative
#print axioms Agafonov.decodeAlgebraicSquareMatrix_positive
#print axioms Agafonov.superfairRows_iff_superfairEntryCondition
#print axioms Agafonov.algebraicSuperfairMatrixFamilyCode_decoded_spec

