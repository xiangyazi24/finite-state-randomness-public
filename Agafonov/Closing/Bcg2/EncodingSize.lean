module
public import Agafonov.Closing.Bcg2.StationaryEncoding
public import Init.Data.Nat.ToString
public import Mathlib.Tactic.Linarith
@[expose] public section

/-!
# Bit length of the canonical stationary query

The numerator expansion and canonical bit serialization of the stationary
query for Bienvenu, Cifuentes and Gimbert, Theorem 36 (arXiv:2604.12457v1),
have a quadratic bound in the byte size of the rational formula.
-/

namespace Agafonov.Closing.Bcg2

open Canny Canny.ETR Canny.ETR.Codec

@[simp] private theorem node_size (xs : List Data) :
    (Data.l xs).size = 2 + (xs.map Data.size).sum := by rw [Data.size]

@[simp] private theorem unary_size (n : ℕ) : (unary n).size = 2 + 2 * n := by
  simp [unary, List.map_replicate, List.sum_replicate, Nat.mul_comm]

private theorem digits_bound (n : ℕ) : n.bits.length ≤ (Bcg.naturalBytes n).length := by
  rw [Nat.size_eq_bits_len, Nat.size_le]
  have hpos : 0 < (Nat.toDigits 2 n).length := Nat.length_toDigits_pos
  have hn := (Nat.length_toDigits_le_iff (n := n) (b := 2)
    (by omega : 1 < 2) hpos).mp (Nat.le_refl _)
  exact hn.trans_le (Nat.pow_le_pow_right (by omega) (by simp [Bcg.naturalBytes]))

private theorem natural_size (n : ℕ) : (natural n).size ≤ 2 + 4 * n.bits.length := by
  have aux : ∀ xs : List Bool, ((xs.map bit).map Data.size).sum ≤ 4 * xs.length := by
    intro xs
    induction xs with
    | nil => simp
    | cons b xs ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      have hb : (bit b).size ≤ 4 := by
        cases b <;> simp [bit]
      omega
  simpa only [natural, node_size, Nat.add_le_add_iff_left] using aux n.bits

private theorem constant_size (z : ℤ) :
    ((Term.const z).toData).size ≤ 12 + 4 * (Bcg.naturalBytes z.natAbs).length := by
  cases z with
  | ofNat n =>
    have h := natural_size n
    have hb := digits_bound n
    rw [show (Int.ofNat n).natAbs = n by rfl]
    simp only [Term.toData, integer, node_size, unary_size, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil]
    omega
  | negSucc n =>
    have h := natural_size n
    have hb : n.bits.length ≤ (Bcg.naturalBytes (n + 1)).length := by
      rw [Nat.size_eq_bits_len]
      exact (Nat.size_le_size (Nat.le_succ _)).trans
        (by simpa only [Nat.size_eq_bits_len] using digits_bound (n + 1))
    rw [show (Int.negSucc n).natAbs = n + 1 by rfl]
    simp only [Term.toData, integer, node_size, unary_size, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil]
    omega

@[simp] private theorem term_add_size (p q : Term) :
    (Term.add p q).toData.size = 8 + p.toData.size + q.toData.size := by
  simp only [Term.toData, node_size, unary_size, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil]
  omega

@[simp] private theorem term_mul_size (p q : Term) :
    (Term.mul p q).toData.size = 10 + p.toData.size + q.toData.size := by
  simp only [Term.toData, node_size, unary_size, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil]
  omega

private theorem polynomialBytes_pos {n : ℕ} (p : T36Poly n) :
    0 < (Bcg.polynomialBytes p).length := by
  cases p <;> simp [Bcg.polynomialBytes]

private theorem integerTerms_size {n : ℕ} (p : T36Poly n) :
    let s := (Bcg.polynomialBytes p).length
    (integerTerms p).denominator.toData.size ≤ 16 * s ∧
      (integerTerms p).numerator.toData.size ≤ 16 * s ^ 2 := by
  induction p with
  | const r =>
    have hd := constant_size (r.den : ℤ)
    have hn := constant_size r.num
    simp only [Int.natAbs_natCast] at hd
    have hpos := polynomialBytes_pos (.const (n := n) r)
    have hlin : (Term.const r.num).toData.size ≤ 16 * (Bcg.polynomialBytes
        (.const (n := n) r)).length := by
      simp [Bcg.polynomialBytes, Bcg.rationalBytes] at ⊢
      omega
    refine ⟨?_, hlin.trans ?_⟩
    · simp [integerTerms, Bcg.polynomialBytes, Bcg.rationalBytes]
      omega
    · have h := Nat.le_mul_of_pos_right (Bcg.polynomialBytes (.const (n := n) r)).length hpos
      rw [pow_two]
      exact Nat.mul_le_mul_left _ h
  | var i =>
    have hbytes : (Bcg.naturalBytes 1).length = 2 := by
      simp [Bcg.naturalBytes, Nat.toDigits_of_lt_base (show 1 < 2 by decide)]
    have h1 : (Term.const 1).toData.size ≤ 20 := by
      have h := constant_size 1
      change (Term.const 1).toData.size ≤ 12 + 4 * (Bcg.naturalBytes 1).length at h
      rw [hbytes] at h
      exact h
    constructor
    · simp only [integerTerms, Bcg.polynomialBytes, List.length_cons, List.length_append,
        List.length_replicate, List.length_nil]
      omega
    · simp only [integerTerms, Bcg.polynomialBytes, List.length_cons, List.length_append,
        List.length_replicate, List.length_nil, Term.toData, node_size, unary_size,
        List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
      nlinarith [Nat.zero_le i.val, Nat.zero_le (i.val ^ 2)]
  | add p q ihp ihq =>
    obtain ⟨hdp, hnp⟩ := ihp
    obtain ⟨hdq, hnq⟩ := ihq
    have hp := polynomialBytes_pos p
    have hq := polynomialBytes_pos q
    simp only [integerTerms, Bcg.polynomialBytes, List.length_cons, List.length_append,
      term_add_size, term_mul_size]
    constructor
    · omega
    · nlinarith [Nat.zero_le ((Bcg.polynomialBytes p).length *
        (Bcg.polynomialBytes q).length)]
  | mul p q ihp ihq =>
    obtain ⟨hdp, hnp⟩ := ihp
    obtain ⟨hdq, hnq⟩ := ihq
    simp only [integerTerms, Bcg.polynomialBytes, List.length_cons, List.length_append,
      term_mul_size]
    constructor
    · omega
    · nlinarith [Nat.zero_le ((Bcg.polynomialBytes p).length *
        (Bcg.polynomialBytes q).length)]
  | neg p ih =>
    obtain ⟨hd, hn⟩ := ih
    have hp := polynomialBytes_pos p
    have hbytes : (Bcg.naturalBytes 1).length = 2 := by
      simp [Bcg.naturalBytes, Nat.toDigits_of_lt_base (show 1 < 2 by decide)]
    have hc : (Term.const (-1)).toData.size ≤ 20 := by
      have h := constant_size (-1)
      change (Term.const (-1)).toData.size ≤ 12 + 4 * (Bcg.naturalBytes 1).length at h
      rw [hbytes] at h
      exact h
    simp only [integerTerms, Bcg.polynomialBytes, List.length_cons, term_mul_size]
    constructor
    · omega
    · nlinarith

private theorem square_budget_succ (s : ℕ) : 16 * s ^ 2 + 16 ≤ 16 * (s + 1) ^ 2 := by
  nlinarith [Nat.zero_le s]

private theorem integerFormula_size {n : ℕ} (p : T36ETRFormula n) :
    (integerFormula p).inputSize ≤ 16 * (Bcg.formulaBytes p).length ^ 2 := by
  rw [Formula.inputSize_eq_dataSize]
  induction p with
  | eqZero p | ltZero p =>
    have hn := (integerTerms_size p).2
    have hs := square_budget_succ (Bcg.polynomialBytes p).length
    simp only [integerFormula, Formula.toData, node_size, unary_size,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bcg.formulaBytes, List.length_cons]
    omega
  | and p q hp hq | or p q hp hq =>
    simp only [integerFormula, Formula.toData, node_size, unary_size,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bcg.formulaBytes,
      List.length_cons, List.length_append]
    nlinarith [Nat.zero_le ((Bcg.formulaBytes p).length * (Bcg.formulaBytes q).length)]
  | not p hp =>
    have hs := square_budget_succ (Bcg.formulaBytes p).length
    simp only [integerFormula, Formula.toData, node_size, unary_size,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bcg.formulaBytes, List.length_cons]
    omega
  | «exists» p _ =>
    have hs := square_budget_succ (Bcg.formulaBytes p).length
    simp only [integerFormula, Formula.toData, node_size, unary_size,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Bcg.formulaBytes, List.length_cons]
    omega

private theorem open_length_le_closed (n : ℕ) (p : T36ETRFormula n) :
    (Bcg.formulaBytes p).length ≤ (Bcg.formulaBytes (t36CloseFormula n p)).length := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h := ih (.exists p)
    simp only [Bcg.formulaBytes, List.length_cons] at h
    exact (Nat.le_succ _).trans h

/-- The canonical ETR instance produced for Theorem 36 has polynomial bit length. -/
theorem stationaryQueryBits_length_le {q m : ℕ} (I : T36InputCode q m) :
    let N := Bcg.inputByteBudget I
    (stationaryQueryBits I).length ≤ 16 * Bcg.stationaryQueryBound N N N ^ 2 := by
  obtain ⟨_, hs, _⟩ := Bcg.t36BoundedReduction I
  have hopen := open_length_le_closed _ (t36StationaryOpenETR I)
  have hbytes := hopen.trans hs
  exact (integerFormula_size _).trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hbytes 2))

end Agafonov.Closing.Bcg2
