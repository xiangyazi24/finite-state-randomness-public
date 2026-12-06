module
public import Agafonov.MatrixNormality.T36StationaryETR
public import Mathlib.Tactic.GCongr
@[expose] public section

/-!
# Byte size of the stationary query

The stationary formulation of Case 2 in Bienvenu, Cifuentes, and Gimbert,
Theorem 36 (arXiv:2604.12457v1), has a polynomial-size real-feasibility
query on exact algebraic input. Count constructor tags, integer payloads,
rational interval endpoints, variable indices, and existential binders.
-/

namespace Agafonov.MatrixNormality.Classifier

open scoped BigOperators

/-- A base-two natural payload followed by its field delimiter. -/
def naturalBytes (k : ℕ) : List UInt8 :=
  ((Nat.toDigits 2 k).map fun d => if d = '1' then 1 else 0) ++ [2]

/-- Sign, numerator magnitude and positive denominator of a rational. -/
def rationalBytes (r : ℚ) : List UInt8 :=
  (if r.num < 0 then 1 else 0) :: (naturalBytes r.num.natAbs ++ naturalBytes r.den)

/-- Prefix byte serialization of a rational expression tree. -/
def polynomialBytes {n : ℕ} : T36Poly n → List UInt8
  | .const r => 20 :: rationalBytes r
  | .var i => 21 :: (List.replicate i.val 1 ++ [2])
  | .add p r => 22 :: (polynomialBytes p ++ polynomialBytes r)
  | .mul p r => 23 :: (polynomialBytes p ++ polynomialBytes r)
  | .neg p => 24 :: polynomialBytes p

/-- Prefix byte serialization of an indexed real formula. -/
def formulaBytes : {n : ℕ} → T36ETRFormula n → List UInt8
  | _, .eqZero p => 30 :: polynomialBytes p
  | _, .ltZero p => 31 :: polynomialBytes p
  | _, .and φ ψ => 32 :: (formulaBytes φ ++ formulaBytes ψ)
  | _, .or φ ψ => 33 :: (formulaBytes φ ++ formulaBytes ψ)
  | _, .not φ => 34 :: formulaBytes φ
  | _, .exists φ => 35 :: formulaBytes φ

/-- Prefix byte serialization of an integer polynomial expression. -/
def integerPolynomialBytes : IntegerPolynomial → List UInt8
  | .constant c => 20 :: rationalBytes (c : ℚ)
  | .indeterminate => [21]
  | .add p r => 22 :: (integerPolynomialBytes p ++ integerPolynomialBytes r)
  | .multiply p r => 23 :: (integerPolynomialBytes p ++ integerPolynomialBytes r)
  | .negate p => 24 :: integerPolynomialBytes p

/-- Finite sign, integer polynomial and isolating interval of an algebraic entry. -/
def entryBytes (C : AlgebraicRealCode) : List UInt8 :=
  let sign : UInt8 := match C.sign with
    | .negative => 3
    | .zero => 4
    | .positive => 5
  sign :: (integerPolynomialBytes C.polynomial ++ rationalBytes C.lower ++ rationalBytes C.upper)

/-- Byte budget for the certified input of Theorem 36, including the unary
dimensions, the scalar alphabet size, and the payload of every signed root code. -/
def inputByteBudget {q m : ℕ} (I : T36InputCode q m) : ℕ :=
  16 + q + m + (rationalBytes (q : ℚ)).length +
    ∑ a : Fin q, ∑ i : Fin m, ∑ j : Fin m, (entryBytes (I.entries.entries a i j)).length

/-- Prefix serialization of the closed stationary query of Theorem 36. -/
def stationaryQueryBytes {q m : ℕ} (I : T36InputCode q m) : List UInt8 :=
  formulaBytes (t36StationaryETR I)

def sumBudget (k b : ℕ) : ℕ := 6 + k * (1 + b)
def conjunctionBudget (k b : ℕ) : ℕ := 8 + k * (1 + b)

/-- An explicit polynomial in the dimensions and byte budget for all six
blocks and the existential prefix of the stationary query. -/
def stationaryQueryBound (q m inputBytes : ℕ) : ℕ :=
  let v := t36StationaryVars q m
  let w := v + inputBytes + 16
  let p := 1 + 2 * w
  let s := sumBudget
  let c := conjunctionBudget
  v + 8 +
    (1 + c q (c m (c m (15 + w * w + 4 * w)))) +
    (1 + c m (3 + p + s q (s m p))) +
    (1 + (3 + s m w + w)) +
    (1 + c q (c m (c m (3 + 2 * s m p)))) +
    (1 + c q (c m (5 + w + s m w + s m p))) +
    (1 + c m (1 + s m p))

/-- The stationary-query budget increases with the alphabet and matrix dimensions. -/
theorem stationaryQueryBound_mono {q m q' m' b : ℕ}
    (hq : q ≤ q') (hm : m ≤ m') :
    stationaryQueryBound q m b ≤ stationaryQueryBound q' m' b := by
  simp only [stationaryQueryBound, sumBudget, conjunctionBudget, t36StationaryVars,
    T36MatrixEntryVars, t36StationaryExtraVars]
  gcongr

/-- Increasing the charged input bytes increases the stationary-query budget. -/
theorem _root_.Agafonov.MatrixNormality.ClassifierQueries.stationaryQueryBound_mono_bytes {q m b b' : ℕ} (h : b ≤ b') :
    stationaryQueryBound q m b ≤ stationaryQueryBound q m b' := by
  simp only [stationaryQueryBound, sumBudget, conjunctionBudget]
  gcongr

/-- The input budget includes every serialized entry. -/
theorem entry_length_le_input {q m : ℕ} (I : T36InputCode q m)
    (a : Fin q) (i j : Fin m) :
    (entryBytes (I.entries.entries a i j)).length ≤ inputByteBudget I := by
  let f := fun a i j => (entryBytes (I.entries.entries a i j)).length
  have h₁ : f a i j ≤ ∑ k : Fin m, f a i k :=
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
  have h₂ : (∑ k : Fin m, f a i k) ≤ ∑ l : Fin m, ∑ k : Fin m, f a l k :=
    Finset.single_le_sum (fun l _ => Nat.zero_le (∑ k : Fin m, f a l k)) (Finset.mem_univ i)
  have h₃ : (∑ l : Fin m, ∑ k : Fin m, f a l k) ≤
      ∑ b : Fin q, ∑ l : Fin m, ∑ k : Fin m, f b l k :=
    Finset.single_le_sum (fun b _ => Nat.zero_le (∑ l : Fin m, ∑ k : Fin m, f b l k))
      (Finset.mem_univ a)
  have h := h₁.trans (h₂.trans h₃)
  unfold inputByteBudget
  dsimp [f] at h
  omega

private theorem variable_length_le {n : ℕ} (i : Fin n) :
    (polynomialBytes (.var i)).length ≤ n + 2 := by
  simp only [polynomialBytes, List.length_cons, List.length_append, List.length_replicate,
    List.length_nil]
  omega

private theorem constant_length {n : ℕ} (r : ℚ) :
    (polynomialBytes (.const (n := n) r)).length = (rationalBytes r).length + 1 := rfl

private theorem mul_length {n : ℕ} (p r : T36Poly n) :
    (polynomialBytes (.mul p r)).length =
      (polynomialBytes p).length + (polynomialBytes r).length + 1 := by
  simp [polynomialBytes]

private theorem sub_length {n : ℕ} (p r : T36Poly n) :
    (polynomialBytes (T36Poly.sub p r)).length =
      (polynomialBytes p).length + (polynomialBytes r).length + 2 := by
  simp only [T36Poly.sub, polynomialBytes, List.length_cons, List.length_append]
  omega

private theorem inputPolynomial_length_le {n : ℕ} (P : IntegerPolynomial) (i : Fin n) :
    (polynomialBytes (t36IntegerPolynomialPoly P i)).length ≤
      (n + 2) * (integerPolynomialBytes P).length := by
  have hpos : 0 < n + 2 := by omega
  induction P with
  | constant c =>
      simpa only [t36IntegerPolynomialPoly, polynomialBytes, integerPolynomialBytes,
        Nat.mul_comm (n + 2)] using
        Nat.le_mul_of_pos_right (20 :: rationalBytes (c : ℚ)).length hpos
  | indeterminate => simpa [t36IntegerPolynomialPoly, integerPolynomialBytes] using
      variable_length_le i
  | add p r hp hr =>
      simp only [t36IntegerPolynomialPoly, polynomialBytes, integerPolynomialBytes,
        List.length_cons, List.length_append, Nat.mul_add, Nat.mul_one]
      omega
  | multiply p r hp hr =>
      simp only [t36IntegerPolynomialPoly, polynomialBytes, integerPolynomialBytes,
        List.length_cons, List.length_append, Nat.mul_add, Nat.mul_one]
      omega
  | negate p hp =>
      simp only [t36IntegerPolynomialPoly, polynomialBytes, integerPolynomialBytes,
        List.length_cons, Nat.mul_add, Nat.mul_one]
      omega

private theorem zeroPolynomial_length (n : ℕ) :
    (polynomialBytes (.const (n := n) 0)).length = 6 := by
  simp [polynomialBytes, rationalBytes, naturalBytes,
    Nat.toDigits_of_lt_base (show 1 < 2 by decide)]

private theorem onePolynomial_length (n : ℕ) :
    (polynomialBytes (.const (n := n) 1)).length = 6 := by
  simp [polynomialBytes, rationalBytes, naturalBytes,
    Nat.toDigits_of_lt_base (show 1 < 2 by decide)]

private theorem trueFormula_length (n : ℕ) :
    (formulaBytes (t36ConstTrue n)).length = 8 := by
  change (polynomialBytes (.const (n := n) 0)).length + 1 + 1 = 8
  rw [zeroPolynomial_length]

private theorem sumFin_length_le {n k b : ℕ} (f : Fin k → T36Poly n)
    (hf : ∀ i, (polynomialBytes (f i)).length ≤ b) :
    (polynomialBytes (T36Poly.sumFin k f)).length ≤ sumBudget k b := by
  have fold_bound (xs : List (Fin k)) :
      (polynomialBytes (xs.foldr (fun i p => .add (f i) p) (.const 0))).length ≤
        sumBudget xs.length b := by
    induction xs with
    | nil => simp [zeroPolynomial_length, sumBudget]
    | cons i xs ih =>
        have hi := hf i
        simp only [List.foldr_cons, polynomialBytes, List.length_cons, List.length_append,
          sumBudget, Nat.add_mul, Nat.one_mul] at ih ⊢
        omega
  simpa [T36Poly.sumFin] using fold_bound (List.finRange k)

private theorem andFin_length_le {n k b : ℕ} (f : Fin k → T36ETRFormula n)
    (hf : ∀ i, (formulaBytes (f i)).length ≤ b) :
    (formulaBytes (t36StationaryAndFin f)).length ≤ conjunctionBudget k b := by
  have fold_bound (xs : List (Fin k)) :
      (formulaBytes (t36AndList (xs.map f))).length ≤ conjunctionBudget xs.length b := by
    induction xs with
    | nil => simp [t36AndList, trueFormula_length, conjunctionBudget]
    | cons i xs ih =>
        have hi := hf i
        change (formulaBytes (.and (f i) (t36AndList (xs.map f)))).length ≤
          conjunctionBudget (xs.length + 1) b
        simp only [formulaBytes, List.length_cons, List.length_append,
          conjunctionBudget, Nat.add_mul, Nat.one_mul] at ih ⊢
        omega
  simpa [t36StationaryAndFin] using fold_bound (List.finRange k)

private theorem close_length {n : ℕ} (φ : T36ETRFormula n) :
    (formulaBytes (t36CloseFormula n φ)).length = n + (formulaBytes φ).length := by
  induction n with
  | zero => simp [t36CloseFormula]
  | succ n ih =>
      rw [t36CloseFormula, ih]
      simp only [formulaBytes, List.length_cons]
      omega

/-- The exact stationary query of Theorem 36 fits the polynomial byte budget,
including the encoded algebraic entry constraints. -/
theorem stationaryQueryBytes_length_le {q m : ℕ} (I : T36InputCode q m) :
    (stationaryQueryBytes I).length ≤ stationaryQueryBound q m (inputByteBudget I) := by
  let n := t36StationaryVars q m
  let w := n + inputByteBudget I + 16
  let p := 1 + 2 * w
  have hv (i : Fin n) : (polynomialBytes (.var i)).length ≤ w := by
    have h := variable_length_le i
    dsimp [w]
    omega
  have hmul (i j : Fin n) : (polynomialBytes (.mul (.var i) (.var j))).length ≤ p := by
    have hi := hv i
    have hj := hv j
    rw [mul_length]
    dsimp [p]
    omega
  have hone : (polynomialBytes (.const (n := n) 1)).length ≤ w := by
    rw [onePolynomial_length]
    dsimp [w]
    omega
  have hq : (polynomialBytes (.const (n := n) (q : ℚ))).length ≤ w := by
    simp only [polynomialBytes, List.length_cons]
    dsimp [w, inputByteBudget]
    omega
  have hentry : (formulaBytes (t36StationaryEntries I)).length ≤
      conjunctionBudget q (conjunctionBudget m (conjunctionBudget m (15 + w * w + 4 * w))) := by
    unfold t36StationaryEntries
    apply andFin_length_le
    intro a
    apply andFin_length_le
    intro i
    apply andFin_length_le
    intro j
    let C := I.entries.entries a i j
    let k := t36StationaryEntryVar a i j
    have hC := entry_length_le_input I a i j
    change (entryBytes C).length ≤ inputByteBudget I at hC
    simp only [entryBytes, List.length_cons, List.length_append] at hC
    have hp : (integerPolynomialBytes C.polynomial).length ≤ w := by
      dsimp [w]
      omega
    have hlo : (rationalBytes C.lower).length ≤ w := by
      dsimp [w]
      omega
    have hup : (rationalBytes C.upper).length ≤ w := by
      dsimp [w]
      omega
    have hpoly : (polynomialBytes (t36IntegerPolynomialPoly C.polynomial k)).length ≤ w * w :=
      (inputPolynomial_length_le _ _).trans
        (Nat.mul_le_mul (by dsimp [w, n]; omega) hp)
    have hk := hv k
    change (formulaBytes (.and (.and (.eqZero (t36IntegerPolynomialPoly C.polynomial k))
      (.ltZero (T36Poly.sub (.const C.lower) (.var k))))
      (.ltZero (T36Poly.sub (.var k) (.const C.upper))))).length ≤ _
    simp only [formulaBytes, sub_length, constant_length, List.length_cons, List.length_append]
    omega
  have hrow : (formulaBytes (t36StationaryRowEquations q m)).length ≤
      conjunctionBudget m (3 + p + sumBudget q (sumBudget m p)) := by
    unfold t36StationaryRowEquations
    apply andFin_length_le
    intro j
    have hs : (polynomialBytes (T36Poly.sumFin q fun a => T36Poly.sumFin m fun i =>
        .mul (.var (t36StationaryPiVar i)) (.var (t36StationaryEntryVar a i j)))).length ≤
        sumBudget q (sumBudget m p) := sumFin_length_le _ fun _ =>
      sumFin_length_le _ fun _ => hmul _ _
    have hvj := hv (t36StationaryPiVar (q := q) j)
    have hprod : (polynomialBytes (.mul (.const (q : ℚ))
        (.var (t36StationaryPiVar (q := q) j)))).length ≤ p := by
      rw [mul_length]
      dsimp [p]
      omega
    simp only [t36StationaryRowPoly, formulaBytes, sub_length, List.length_cons]
    omega
  have hmass : (formulaBytes (t36StationaryMassEquation q m)).length ≤
      3 + sumBudget m w + w := by
    have hs := sumFin_length_le (b := w) (fun i : Fin m =>
      .var (t36StationaryPiVar (q := q) i)) (fun i => hv (t36StationaryPiVar i))
    simp only [t36StationaryMassEquation, t36StationaryMassPoly, formulaBytes, sub_length,
      List.length_cons]
    omega
  have hinvariance : (formulaBytes (t36StationaryInvariantEquations q m)).length ≤
      conjunctionBudget q (conjunctionBudget m (conjunctionBudget m (3 + 2 * sumBudget m p))) := by
    unfold t36StationaryInvariantEquations
    apply andFin_length_le
    intro a
    apply andFin_length_le
    intro i
    apply andFin_length_le
    intro j
    have hl := sumFin_length_le (b := p) (fun k : Fin m =>
      .mul (.var (t36StationaryEntryVar a i k)) (.var (t36StationaryBVar k j))) (fun _ => hmul _ _)
    have hr := sumFin_length_le (b := p) (fun k : Fin m =>
      .mul (.var (t36StationaryBVar i k)) (.var (t36StationaryCVar a k j))) (fun _ => hmul _ _)
    simp only [t36StationaryInvariantPoly, formulaBytes, sub_length, List.length_cons]
    omega
  have hdefect : (formulaBytes (t36StationaryDefectEquations q m)).length ≤
      conjunctionBudget q (conjunctionBudget m (5 + w + sumBudget m w + sumBudget m p)) := by
    unfold t36StationaryDefectEquations
    apply andFin_length_le
    intro a
    apply andFin_length_le
    intro i
    have hl := sumFin_length_le (b := w) (fun j : Fin m => .var (t36StationaryEntryVar a i j))
      (fun _ => hv _)
    have hr := sumFin_length_le (b := p) (fun k : Fin m =>
      .mul (.var (t36StationaryBVar i k)) (.var (t36StationaryDVar a k))) (fun _ => hmul _ _)
    simp only [t36StationaryDefectPoly, formulaBytes, sub_length, List.length_cons]
    omega
  have hannihilator : (formulaBytes (t36StationaryAnnihilatorEquations q m)).length ≤
      conjunctionBudget m (1 + sumBudget m p) := by
    unfold t36StationaryAnnihilatorEquations
    apply andFin_length_le
    intro j
    have hs := sumFin_length_le (b := p) (fun i : Fin m =>
      .mul (.var (t36StationaryPiVar (q := q) i)) (.var (t36StationaryBVar i j)))
      (fun _ => hmul _ _)
    simp only [t36StationaryAnnihilatorPoly, formulaBytes, List.length_cons]
    omega
  unfold stationaryQueryBytes t36StationaryETR stationaryQueryBound
  rw [close_length]
  simp only [t36StationaryOpenETR, t36AndList, List.foldr_cons, List.foldr_nil, formulaBytes,
    List.length_cons, List.length_append, trueFormula_length]
  change n + _ ≤ n + 8 +
    (1 + conjunctionBudget q (conjunctionBudget m (conjunctionBudget m (15 + w * w + 4 * w)))) +
    (1 + conjunctionBudget m (3 + p + sumBudget q (sumBudget m p))) +
    (1 + (3 + sumBudget m w + w)) +
    (1 + conjunctionBudget q (conjunctionBudget m (conjunctionBudget m (3 + 2 * sumBudget m p)))) +
    (1 + conjunctionBudget q (conjunctionBudget m (5 + w + sumBudget m w + sumBudget m p))) +
    (1 + conjunctionBudget m (1 + sumBudget m p))
  omega

end Agafonov.MatrixNormality.Classifier
