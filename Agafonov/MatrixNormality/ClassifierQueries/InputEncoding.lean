module
public import Agafonov.MatrixNormality.ClassifierQueries.Canny.Encoding
public import Agafonov.MatrixNormality.Classifier.StationaryQuerySize
public import Init.Data.Nat.ToString
@[expose] public section

/-!
# Binary inputs for the certified algebraic classifier

Theorem 36 of Bienvenu, Cifuentes and Gimbert (arXiv:2604.12457v1)
uses algebraic matrix entries. The bit representation stores dimensions
and the finite data of each entry. Its parser recovers these fields without
having to construct real roots or proofs of the input promises.
-/

namespace Agafonov.MatrixNormality.ClassifierQueries

open scoped BigOperators
open Canny Canny.ETR.Codec

/-- The stored fields of a single algebraic matrix entry. -/
structure EntryPayload where
  polynomial : IntegerPolynomial
  lower : ℚ
  upper : ℚ
  sign : AlgebraicRealSign

/-- The finite part of a certified algebraic entry. -/
def EntryPayload.ofCode (c : AlgebraicRealCode) : EntryPayload :=
  ⟨c.polynomial, c.lower, c.upper, c.sign⟩

/-- Dimensions and row-major entry data, in letter order. -/
structure InputPayload where
  letters : ℕ
  dimension : ℕ
  entries : List (List (List EntryPayload))

/-- Extract the serialized fields from an input satisfying the promises of Theorem 36. -/
def InputPayload.ofCode {q m : ℕ} (I : T36InputCode q m) : InputPayload :=
  ⟨q, m, List.ofFn fun a : Fin q =>
    List.ofFn fun i : Fin m =>
      List.ofFn fun j : Fin m => EntryPayload.ofCode (I.entries.entries a i j)⟩

def polynomialData : IntegerPolynomial → Data
  | .constant c => .l [unary 0, integer c]
  | .indeterminate => .l [unary 1]
  | .add p q => .l [unary 2, polynomialData p, polynomialData q]
  | .multiply p q => .l [unary 3, polynomialData p, polynomialData q]
  | .negate p => .l [unary 4, polynomialData p]

def readPolynomial : Data → Option IntegerPolynomial
  | .l [tag] =>
    if readUnary tag = some 1 then some .indeterminate else none
  | .l [tag, x] => do
    match ← readUnary tag with
    | 0 => .constant <$> readInteger x
    | 4 => .negate <$> readPolynomial x
    | _ => none
  | .l [tag, x, y] => do
    let p ← readPolynomial x
    let q ← readPolynomial y
    match ← readUnary tag with
    | 2 => some (.add p q)
    | 3 => some (.multiply p q)
    | _ => none
  | _ => none

@[simp] private theorem readPolynomial_polynomialData (p : IntegerPolynomial) :
    readPolynomial (polynomialData p) = some p := by
  induction p <;> simp [polynomialData, readPolynomial, *]

def rationalData (r : ℚ) : Data :=
  .l [integer r.num, natural r.den]

def readRational : Data → Option ℚ
  | .l [num, den] => do
    let n ← readInteger num
    let d ← readNatural den
    if d = 0 then none else some (Rat.divInt n (d : ℤ))
  | _ => none

@[simp] private theorem readRational_rationalData (r : ℚ) :
    readRational (rationalData r) = some r := by
  simp [readRational, rationalData, r.den_nz, Rat.mkRat_self]

def signData : AlgebraicRealSign → Data
  | .negative => unary 0
  | .zero => unary 1
  | .positive => unary 2

def readSign (d : Data) : Option AlgebraicRealSign := do
  match ← readUnary d with
  | 0 => some .negative
  | 1 => some .zero
  | 2 => some .positive
  | _ => none

@[simp] private theorem readSign_signData (s : AlgebraicRealSign) :
    readSign (signData s) = some s := by
  cases s <;> simp [readSign, signData]

def entryData (e : EntryPayload) : Data :=
  .l [polynomialData e.polynomial, rationalData e.lower, rationalData e.upper, signData e.sign]

def readEntry : Data → Option EntryPayload
  | .l [p, l, u, s] => do
    let polynomial ← readPolynomial p
    let lower ← readRational l
    let upper ← readRational u
    let sign ← readSign s
    return ⟨polynomial, lower, upper, sign⟩
  | _ => none

@[simp] private theorem readEntry_entryData (e : EntryPayload) :
    readEntry (entryData e) = some e := by
  cases e
  simp [entryData, readEntry]

def listData {α : Type} (encode : α → Data) (xs : List α) : Data :=
  .l (xs.map encode)

def readList {α : Type} (decode : Data → Option α) : Data → Option (List α)
  | .l xs => xs.mapM decode

@[simp] private theorem readList_listData {α : Type} {encode : α → Data}
    {decode : Data → Option α} (h : ∀ x, decode (encode x) = some x) (xs : List α) :
    readList decode (listData encode xs) = some xs := by
  simp only [listData, readList]
  induction xs <;> simp_all

/-- Encode both dimensions in unary, followed by the finite entry payloads. -/
def InputPayload.encode (x : InputPayload) : List Bool :=
  (Data.l [unary x.letters, unary x.dimension, listData (listData (listData entryData)) x.entries]).toBits

def readInputPayload : Data → Option InputPayload
  | .l [q, m, xs] => do
    let letters ← readUnary q
    let dimension ← readUnary m
    let entries ← readList (readList (readList readEntry)) xs
    return ⟨letters, dimension, entries⟩
  | _ => none

/-- Parse the finite fields of a binary input. -/
def InputPayload.decode (bits : List Bool) : Option InputPayload :=
  (Data.fromBits bits).bind readInputPayload

/-- Every encoded finite input round trips exactly. -/
@[simp] theorem InputPayload.decode_encode (x : InputPayload) :
    InputPayload.decode x.encode = some x := by
  cases x
  simp [InputPayload.decode, InputPayload.encode, readInputPayload,
    readList_listData (readList_listData (readList_listData readEntry_entryData))]

/-- The executable input representation uses only the finite fields of the code. -/
def inputBits {q m : ℕ} (I : T36InputCode q m) : List Bool :=
  (InputPayload.ofCode I).encode

/-- Decoding an input's bits retrieves exactly its dimensions and entry payloads. -/
theorem inputBits_decode {q m : ℕ} (I : T36InputCode q m) :
    InputPayload.decode (inputBits I) = some (InputPayload.ofCode I) :=
  InputPayload.decode_encode _

/-- Retrieve the finite entry at a specified letter, row and column. -/
def InputPayload.entry? (x : InputPayload) (a i j : ℕ) : Option EntryPayload := do
  let matrix ← x.entries[a]?
  let row ← matrix[i]?
  row[j]?

/-- The finite entries of a certified input are recovered at all valid coordinates. -/
@[simp] theorem InputPayload.entry?_ofCode {q m : ℕ} (I : T36InputCode q m)
    (a : Fin q) (i j : Fin m) :
    (InputPayload.ofCode I).entry? a.val i.val j.val =
      some (EntryPayload.ofCode (I.entries.entries a i j)) := by
  simp [InputPayload.ofCode, InputPayload.entry?, a.isLt, i.isLt, j.isLt]

private theorem digits_length_le (n : ℕ) :
    (Classifier.naturalBytes (n + 1)).length ≤ n.bits.length + 2 := by
  have hn : n < 2 ^ n.bits.length := by
    rw [Nat.size_eq_bits_len]
    exact Nat.lt_size_self _
  have hp : 0 < (2 : ℕ) ^ n.bits.length := Nat.two_pow_pos _
  have hbound : n + 1 < 2 ^ (n.bits.length + 1) := by
    rw [pow_succ]
    omega
  have h := (Nat.length_toDigits_le_iff (b := 2) (by omega) (by omega)).mpr hbound
  simpa [Classifier.naturalBytes] using Nat.succ_le_succ h

private theorem naturalBytes_le (n : ℕ) :
    (Classifier.naturalBytes n).length ≤ n.bits.length + 2 := by
  have hn : n < 2 ^ n.bits.length := by
    rw [Nat.size_eq_bits_len]
    exact Nat.lt_size_self _
  have hbound : n < 2 ^ (n.bits.length + 1) :=
    hn.trans_le (Nat.pow_le_pow_right (by omega) (Nat.le_succ _))
  have h := (Nat.length_toDigits_le_iff (b := 2) (by omega) (by omega)).mpr hbound
  simpa [Classifier.naturalBytes] using Nat.succ_le_succ h

private theorem natural_size_lower (n : ℕ) : n.bits.length + 2 ≤ (natural n).size := by
  have aux (xs : List Bool) : xs.length ≤ ((xs.map bit).map Data.size).sum := by
    induction xs with
    | nil => simp
    | cons b xs ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      have hb : 1 ≤ (bit b).size := by
        cases b <;> simp [bit]
      omega
  rw [natural, Data.size]
  have h := aux n.bits
  omega

private theorem integer_size_lower (z : ℤ) :
    (Classifier.naturalBytes z.natAbs).length + 4 ≤ (integer z).size := by
  cases z with
  | ofNat n =>
    have h := natural_size_lower n
    have hb := naturalBytes_le n
    rw [show (Int.ofNat n).natAbs = n by rfl]
    simp only [integer, Data.cons_size, Data.size_empty]
    have hs : (unary 0).size = 2 := by simp [unary]
    omega
  | negSucc n =>
    have h := natural_size_lower n
    have hb := digits_length_le n
    rw [show (Int.negSucc n).natAbs = n + 1 by rfl]
    simp only [integer, Data.cons_size, Data.size_empty]
    have hs : (unary 1).size = 4 := by simp [unary]
    omega

private theorem rational_size_lower (r : ℚ) : (Classifier.rationalBytes r).length ≤ (rationalData r).size := by
  have hn := integer_size_lower r.num
  have hd := (naturalBytes_le r.den).trans (natural_size_lower r.den)
  simp only [rationalData, Data.cons_size, Data.size_empty, Classifier.rationalBytes,
    List.length_cons, List.length_append]
  omega

private theorem polynomial_size_lower (p : IntegerPolynomial) :
    (Classifier.integerPolynomialBytes p).length ≤ (polynomialData p).size := by
  induction p with
  | constant c =>
    have hc := integer_size_lower c
    simp only [polynomialData, Data.cons_size, Data.size_empty, Classifier.integerPolynomialBytes,
      Classifier.rationalBytes, List.length_cons, List.length_append, Rat.num_intCast, Rat.den_intCast]
    have h1 : (Classifier.naturalBytes 1).length = 2 := by
      simp [Classifier.naturalBytes, Nat.toDigits_of_lt_base (show 1 < 2 by decide)]
    omega
  | indeterminate =>
    simp [polynomialData, unary, Classifier.integerPolynomialBytes]
  | add p q hp hq | multiply p q hp hq =>
    simp only [polynomialData, Data.cons_size, Data.size_empty, Classifier.integerPolynomialBytes,
      List.length_cons, List.length_append]
    omega
  | negate p hp =>
    simp only [polynomialData, Data.cons_size, Data.size_empty, Classifier.integerPolynomialBytes,
      List.length_cons]
    omega

private theorem entry_size_lower (c : AlgebraicRealCode) :
    (Classifier.entryBytes c).length ≤ (entryData (EntryPayload.ofCode c)).size := by
  have hp := polynomial_size_lower c.polynomial
  have hl := rational_size_lower c.lower
  have hu := rational_size_lower c.upper
  simp only [entryData, EntryPayload.ofCode, Data.cons_size, Data.size_empty, Classifier.entryBytes,
    List.length_cons, List.length_append]
  omega

private theorem listData_ofFn_size {α : Type} (enc : α → Data) {n : ℕ} (f : Fin n → α) :
    (listData enc (List.ofFn f)).size = 2 + ∑ j, (enc (f j)).size := by
  simp [listData, Data.size, List.map_ofFn, List.sum_ofFn, Function.comp_def]

/-- The stationary frontend's input budget is bounded by the actual input bit length. -/
theorem inputByteBudget_le_inputBits {q m : ℕ} (I : T36InputCode q m) :
    Classifier.inputByteBudget I ≤ (inputBits I).length + 16 := by
  have hq : (Classifier.rationalBytes (q : ℚ)).length ≤ q + 5 := by
    have h := naturalBytes_le q
    have hsize : q.bits.length ≤ q := by
      rw [Nat.size_eq_bits_len, Nat.size_le]
      exact Nat.lt_two_pow_self
    have h1 : (Classifier.naturalBytes 1).length = 2 := by
      simp [Classifier.naturalBytes, Nat.toDigits_of_lt_base (show 1 < 2 by decide)]
    simp only [Classifier.rationalBytes, List.length_cons, List.length_append,
      Rat.num_natCast, Rat.den_natCast, Int.natAbs_natCast]
    omega
  have hunary (n : ℕ) : (unary n).size = 2 + 2 * n := by
    simp [unary, Data.size, List.map_replicate, List.sum_replicate, Nat.mul_comm]
  have hall :
      (∑ a : Fin q, ∑ i : Fin m, ∑ j : Fin m, (Classifier.entryBytes (I.entries.entries a i j)).length) ≤
        (listData (listData (listData entryData)) (InputPayload.ofCode I).entries).size := by
    simp only [InputPayload.ofCode, listData_ofFn_size]
    refine (Finset.sum_le_sum fun a _ => ?_).trans (Nat.le_add_left _ _)
    refine (Finset.sum_le_sum fun i _ => ?_).trans (Nat.le_add_left _ _)
    exact (Finset.sum_le_sum fun j _ => entry_size_lower _).trans (Nat.le_add_left _ _)
  simp only [inputBits, InputPayload.encode, Data.length_toBits, Data.cons_size, Data.size_empty,
    Classifier.inputByteBudget, hunary]
  change _ ≤ 2 + 2 * q + (2 + 2 * m +
    ((listData (listData (listData entryData)) (InputPayload.ofCode I).entries).size + 2)) + 16
  omega

end Agafonov.MatrixNormality.ClassifierQueries
