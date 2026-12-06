module
public import Agafonov.MatrixNormality.ClassifierQueries.InputEncoding
public import Agafonov.MatrixNormality.ClassifierMachine.InputHeader
@[expose] public section

/-! # Field-level shape of the finite binary input

The mathematical projection exposes the polynomial, rational bounds and
sign fields of the existing encoder. The original bit representation,
including row-major indexing and the placement of every tag, is unchanged.
-/
namespace Agafonov.MatrixNormality.ClassifierMachine

open Agafonov.MatrixNormality.ClassifierQueries
open Agafonov.MatrixNormality.ClassifierQueries.Canny Agafonov.MatrixNormality.ClassifierQueries.Canny.ETR.Codec

/-- Mathematical shape of the integer-polynomial field, independent of the
private encoder implementation. -/
inductive EncodedPolynomialField : IntegerPolynomial → Data → Prop where
  | constant (c : ℤ) :
      EncodedPolynomialField (.constant c) (.l [unary 0, integer c])
  | indeterminate :
      EncodedPolynomialField .indeterminate (.l [unary 1])
  | add {p q : IntegerPolynomial} {x y : Data}
      (hp : EncodedPolynomialField p x) (hq : EncodedPolynomialField q y) :
      EncodedPolynomialField (.add p q) (.l [unary 2, x, y])
  | multiply {p q : IntegerPolynomial} {x y : Data}
      (hp : EncodedPolynomialField p x) (hq : EncodedPolynomialField q y) :
      EncodedPolynomialField (.multiply p q) (.l [unary 3, x, y])
  | negate {p : IntegerPolynomial} {x : Data}
      (hp : EncodedPolynomialField p x) :
      EncodedPolynomialField (.negate p) (.l [unary 4, x])

private theorem polynomialData_field (p : IntegerPolynomial) :
    EncodedPolynomialField p (polynomialData p) := by
  induction p with
  | constant c => exact .constant c
  | indeterminate => exact .indeterminate
  | add p q hp hq => exact .add hp hq
  | multiply p q hp hq => exact .multiply hp hq
  | negate p hp => exact .negate hp

/-- The entire entry layout and the exact polynomial and rational payload
shapes, with the existing codec construction unchanged. -/
theorem inputBits_entryPayloadTree {q m : ℕ} (I : T36InputCode q m) :
    ∃ (p : Fin q → Fin m → Fin m → Data),
      (∀ a i j, EncodedPolynomialField (I.entries.entries a i j).polynomial (p a i j)) ∧
      inputBits I =
        (Data.l [unary q, unary m,
          Data.l (List.ofFn fun a : Fin q =>
            Data.l (List.ofFn fun i : Fin m =>
              Data.l (List.ofFn fun j : Fin m =>
                let e := I.entries.entries a i j
                Data.l [p a i j,
                  .l [integer e.lower.num, natural e.lower.den],
                  .l [integer e.upper.num, natural e.upper.den],
                  unary (match e.sign with
                    | .negative => 0 | .zero => 1 | .positive => 2)])))]).toBits := by
  refine ⟨fun a i j => polynomialData (I.entries.entries a i j).polynomial,
    fun a i j => polynomialData_field _, ?_⟩
  simp only [inputBits, InputPayload.encode, InputPayload.ofCode, listData, List.map_ofFn,
    Function.comp_def, entryData, EntryPayload.ofCode, rationalData]
  have h (s : AlgebraicRealSign) : signData s =
      unary (match s with | .negative => 0 | .zero => 1 | .positive => 2) := by
    cases s <;> rfl
  simp only [h]

/-- A projection retaining only the sign leaves; the first three fields are
opaque to consumers that need only the support pattern. -/
theorem inputBits_entryTree {q m : ℕ} (I : T36InputCode q m) :
    ∃ (p l u : Fin q → Fin m → Fin m → Data),
      inputBits I =
        (Data.l [unary q, unary m,
          Data.l (List.ofFn fun a : Fin q =>
            Data.l (List.ofFn fun i : Fin m =>
              Data.l (List.ofFn fun j : Fin m =>
                Data.l [p a i j, l a i j, u a i j,
                  unary (match (I.entries.entries a i j).sign with
                    | .negative => 0 | .zero => 1 | .positive => 2)])))]).toBits := by
  obtain ⟨p, _, h⟩ := inputBits_entryPayloadTree I
  exact ⟨p,
    fun a i j => .l [integer (I.entries.entries a i j).lower.num,
      natural (I.entries.entries a i j).lower.den],
    fun a i j => .l [integer (I.entries.entries a i j).upper.num,
      natural (I.entries.entries a i j).upper.den], h⟩

/-- The physical first-header-field reader returns the actual alphabet size. -/
@[simp] theorem letterCount_inputBits {q m : ℕ} (I : T36InputCode q m) :
    letterCount (inputBits I) = q := by
  unfold inputBits InputPayload.encode
  exact letterCount_header q m _

/-- The physical second-header-field reader returns the actual matrix dimension. -/
@[simp] theorem matrixDimension_inputBits {q m : ℕ} (I : T36InputCode q m) :
    matrixDimension (inputBits I) = m := by
  unfold inputBits InputPayload.encode
  exact matrixDimension_header q m _

theorem canonicalHeader_inputBits {q m : ℕ} (I : T36InputCode q m) :
    CanonicalHeader (inputBits I) := by
  unfold inputBits InputPayload.encode
  exact canonicalHeader_header q m _

end Agafonov.MatrixNormality.ClassifierMachine
