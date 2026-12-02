import Agafonov.MatrixNormality.StableCapitalGeometry
import Mathlib.Data.Matrix.Mul
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

open scoped BigOperators

namespace Agafonov

private theorem rowMass_nonneg_of_nonneg {m : ℕ}
    (v : Fin m → ℝ) (hv : NonnegRow v) :
    0 ≤ RowMass v := by
  change 0 ≤ ∑ i : Fin m, v i
  exact Finset.sum_nonneg (fun i _ => hv i)

private theorem rowMass_add_local {m : ℕ} (u v : Fin m → ℝ) :
    RowMass (u + v) = RowMass u + RowMass v := by
  simp only [RowMass, Pi.add_apply, Finset.sum_add_distrib]

private theorem rowMass_sub_local {m : ℕ} (u v : Fin m → ℝ) :
    RowMass (fun i => u i - v i) = RowMass u - RowMass v := by
  simp only [RowMass, Finset.sum_sub_distrib]

private theorem rowVecMul_nonneg {m : ℕ}
    (v : Fin m → ℝ) (W : Matrix (Fin m) (Fin m) ℝ)
    (hv : NonnegRow v) (hW : ∀ i j, 0 ≤ W i j) :
    NonnegRow (Matrix.vecMul v W) := by
  intro j
  change 0 ≤ ∑ i : Fin m, v i * W i j
  exact Finset.sum_nonneg (fun i _ => mul_nonneg (hv i) (hW i j))

private theorem matrixMul_nonneg {m : ℕ}
    (A B : Matrix (Fin m) (Fin m) ℝ)
    (hA : ∀ i j, 0 ≤ A i j) (hB : ∀ i j, 0 ≤ B i j)
    (i j : Fin m) : 0 ≤ (A * B) i j := by
  rw [Matrix.mul_apply]
  exact Finset.sum_nonneg (fun k _ => mul_nonneg (hA i k) (hB k j))

private theorem listWordMatrix_nonneg {q m : ℕ}
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (hM : ∀ a i j, 0 ≤ M a i j) :
    ∀ l : List (Fin q), ∀ i j : Fin m,
      0 ≤ ((l.map M).prod) i j := by
  intro l
  induction l with
  | nil =>
      intro i j
      simp only [List.map_nil, List.prod_nil, Matrix.one_apply]
      split_ifs <;> simp
  | cons a l ih =>
      intro i j
      change 0 ≤ (M a * (l.map M).prod) i j
      exact matrixMul_nonneg (M a) (l.map M).prod
        (hM a) ih i j

/-- A product of nonnegative letter matrices is nonnegative.
Bienvenu–Cifuentes–Gimbert, Definition 31. -/
theorem wordMatrix_nonneg {q m N : ℕ}
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (hM : ∀ a i j, 0 ≤ M a i j)
    (z : Fin N → Fin q) (i j : Fin m) :
    0 ≤ wordMatrix M z i j := by
  simpa only [wordMatrix, List.map_ofFn, Function.comp_def] using
    (listWordMatrix_nonneg M hM (List.ofFn z) i j)

private theorem wordMatrix_get {q m : ℕ}
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (l : List (Fin q)) :
    wordMatrix M l.get = (l.map M).prod := by
  unfold wordMatrix
  rw [List.ofFn_comp', List.ofFn_get]

private theorem stableRow_list {q m : ℕ}
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (s : Fin m → ℝ) (hs : StableRow M s)
    (l : List (Fin q)) :
    RowMass (Matrix.vecMul s ((l.map M).prod)) = RowMass s := by
  simpa only [wordMatrix_get] using hs.2 l.length l.get

private theorem stableRow_word_action {q m N : ℕ}
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (hM : ∀ a i j, 0 ≤ M a i j)
    (s : Fin m → ℝ) (hs : StableRow M s)
    (z : Fin N → Fin q) :
    StableRow M (Matrix.vecMul s (wordMatrix M z)) := by
  have hsnonneg :
      NonnegRow (Matrix.vecMul s (wordMatrix M z)) :=
    rowVecMul_nonneg s (wordMatrix M z) hs.1
      (wordMatrix_nonneg M hM z)
  refine ⟨hsnonneg, ?_⟩
  intro K w
  have hconcat :=
    stableRow_list M s hs (List.ofFn z ++ List.ofFn w)
  have hproduct :
      ((List.ofFn z ++ List.ofFn w).map M).prod =
        wordMatrix M z * wordMatrix M w := by
    simp only [List.map_append, List.prod_append, List.map_ofFn, wordMatrix,
      Function.comp_def]
  rw [hproduct, ← Matrix.vecMul_vecMul] at hconcat
  exact hconcat.trans (hs.2 N z).symm

private theorem stableRow_letter_mass {q m : ℕ}
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (s : Fin m → ℝ) (hs : StableRow M s)
    (a : Fin q) :
    RowMass (Matrix.vecMul s (M a)) = RowMass s := by
  simpa using stableRow_list M s hs [a]

private theorem rowLive_le_mass {q m : ℕ}
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (v : Fin m → ℝ) (hv : NonnegRow v) :
    rowLive M v ≤ RowMass v := by
  let s : Fin m → ℝ := maxStableSubvector M v hv
  have hs : StableRow M s :=
    ((stableMax_exists M v hv).choose_spec).1
  have hsMass : 0 ≤ RowMass s := rowMass_nonneg_of_nonneg s hs.1
  calc
    rowLive M v = RowMass v - RowMass s := by
      rw [rowLive_eq_residualMass M v hv]
      exact rowMass_sub_local v s
    _ ≤ RowMass v := by linarith

/-- Removing the largest stable subvector does not increase Live
capital after reading any word. Bienvenu–Cifuentes–Gimbert,
Definition 31 and the argument leading to Claim 9. -/
theorem rowLive_peel_word {q m N : ℕ}
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (hM : ∀ a i j, 0 ≤ M a i j)
    (v : Fin m → ℝ) (hv : NonnegRow v)
    (z : Fin N → Fin q) :
    rowLive M (Matrix.vecMul v (wordMatrix M z)) ≤
      rowLive M (Matrix.vecMul
        (fun i => v i - maxStableSubvector M v hv i)
        (wordMatrix M z)) := by
  let s : Fin m → ℝ := maxStableSubvector M v hv
  let u : Fin m → ℝ := fun i => v i - s i
  let W : Matrix (Fin m) (Fin m) ℝ := wordMatrix M z
  have hs :
      StableRow M s ∧ (∀ i, s i ≤ v i) ∧
        (∀ t : Fin m → ℝ, StableRow M t →
          (∀ i, t i ≤ v i) → RowMass t ≤ RowMass s) :=
    (stableMax_exists M v hv).choose_spec
  have hu : NonnegRow u :=
    fun i => sub_nonneg.mpr (hs.2.1 i)
  have hW : ∀ i j, 0 ≤ W i j := wordMatrix_nonneg M hM z
  have huW : NonnegRow (Matrix.vecMul u W) :=
    rowVecMul_nonneg u W hu hW
  have hsW : StableRow M (Matrix.vecMul s W) :=
    stableRow_word_action M hM s hs.1 z
  have hsplit : v = u + s := by
    funext i
    change v i = (v i - s i) + s i
    ring
  have hdecomp :
      Matrix.vecMul v W =
        Matrix.vecMul u W + Matrix.vecMul s W :=
    (congrArg (fun x => Matrix.vecMul x W) hsplit).trans
      (Matrix.add_vecMul W u s)
  have hzero : rowLive M (Matrix.vecMul s W) = 0 :=
    (rowLive_eq_zero_iff M _ hsW.1).mpr hsW
  calc
    rowLive M (Matrix.vecMul v W) =
        rowLive M (Matrix.vecMul u W + Matrix.vecMul s W) :=
      congrArg (rowLive M) hdecomp
    _ ≤ rowLive M (Matrix.vecMul u W) +
          rowLive M (Matrix.vecMul s W) :=
      rowLive_subadditive M _ _ huW hsW.1
    _ = rowLive M (Matrix.vecMul u W) := by
      rw [hzero, add_zero]

private theorem rowMass_letter_bound {q m : ℕ}
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (hM : ∀ a i j, 0 ≤ M a i j)
    (hsf : SuperfairRows M)
    (v : Fin m → ℝ) (hv : NonnegRow v) (a : Fin q) :
    RowMass (Matrix.vecMul v (M a)) ≤ (q : ℝ) * RowMass v := by
  have hnonneg (b : Fin q) :
      0 ≤ RowMass (Matrix.vecMul v (M b)) :=
    rowMass_nonneg_of_nonneg _ (rowVecMul_nonneg v (M b) hv (hM b))
  have hsingle :
      RowMass (Matrix.vecMul v (M a)) ≤
        ∑ b : Fin q, RowMass (Matrix.vecMul v (M b)) :=
    Finset.single_le_sum
      (fun b _ => hnonneg b) (Finset.mem_univ a)
  exact hsingle.trans (hsf v hv)

/-- The absolute one-letter change of mass is controlled on both
sides by the live part. Bienvenu–Cifuentes–Gimbert,
Proposition 32(e), with the complementary lower bound. -/
theorem rowLive_letter_increment {q m : ℕ}
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (hM : ∀ a i j, 0 ≤ M a i j)
    (hsf : SuperfairRows M)
    (v : Fin m → ℝ) (hv : NonnegRow v) (a : Fin q) :
    -rowLive M v ≤ RowMass (Matrix.vecMul v (M a)) - RowMass v ∧
      RowMass (Matrix.vecMul v (M a)) - RowMass v ≤
        ((q : ℝ) - 1) * rowLive M v := by
  let s : Fin m → ℝ := maxStableSubvector M v hv
  let u : Fin m → ℝ := fun i => v i - s i
  have hs :
      StableRow M s ∧ (∀ i, s i ≤ v i) ∧
        (∀ t : Fin m → ℝ, StableRow M t →
          (∀ i, t i ≤ v i) → RowMass t ≤ RowMass s) :=
    (stableMax_exists M v hv).choose_spec
  have hu : NonnegRow u := fun i => sub_nonneg.mpr (hs.2.1 i)
  have hMassU : RowMass u = rowLive M v :=
    (rowLive_eq_residualMass M v hv).symm
  have hsplit : v = u + s := by
    funext i
    change v i = (v i - s i) + s i
    ring
  have hsMass :
      RowMass (Matrix.vecMul s (M a)) = RowMass s :=
    stableRow_letter_mass M s hs.1 a
  have hdelta :
      RowMass (Matrix.vecMul v (M a)) - RowMass v =
        RowMass (Matrix.vecMul u (M a)) - RowMass u := by
    calc
      RowMass (Matrix.vecMul v (M a)) - RowMass v =
          (RowMass (Matrix.vecMul u (M a)) +
            RowMass (Matrix.vecMul s (M a))) -
            (RowMass u + RowMass s) := by
          rw [hsplit, Matrix.add_vecMul, rowMass_add_local,
            rowMass_add_local]
      _ = RowMass (Matrix.vecMul u (M a)) - RowMass u := by
          rw [hsMass]
          ring
  have hNonneg :
      0 ≤ RowMass (Matrix.vecMul u (M a)) :=
    rowMass_nonneg_of_nonneg _
      (rowVecMul_nonneg u (M a) hu (hM a))
  have hBound :
      RowMass (Matrix.vecMul u (M a)) ≤ (q : ℝ) * RowMass u :=
    rowMass_letter_bound M hM hsf u hu a
  constructor
  · calc
      -rowLive M v = -RowMass u := by rw [hMassU]
      _ ≤ RowMass (Matrix.vecMul u (M a)) - RowMass u := by
        linarith
      _ = RowMass (Matrix.vecMul v (M a)) - RowMass v :=
        hdelta.symm
  · calc
      RowMass (Matrix.vecMul v (M a)) - RowMass v =
          RowMass (Matrix.vecMul u (M a)) - RowMass u := hdelta
      _ ≤ (q : ℝ) * RowMass u - RowMass u :=
        sub_le_sub_right hBound _
      _ = ((q : ℝ) - 1) * rowLive M v := by
        rw [← hMassU]
        ring

private theorem rowMass_list_bound {q m : ℕ}
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (hM : ∀ a i j, 0 ≤ M a i j)
    (hsf : SuperfairRows M) :
    ∀ l : List (Fin q), ∀ v : Fin m → ℝ, NonnegRow v →
      RowMass (Matrix.vecMul v ((l.map M).prod)) ≤
        (q : ℝ) ^ l.length * RowMass v := by
  intro l
  induction l with
  | nil =>
      intro v _hv
      simp only [List.map_nil, List.prod_nil, Matrix.vecMul_one,
        List.length_nil, pow_zero, one_mul]
      exact le_rfl
  | cons a l ih =>
      intro v hv
      have hvNext : NonnegRow (Matrix.vecMul v (M a)) :=
        rowVecMul_nonneg v (M a) hv (hM a)
      have hletter :=
        rowMass_letter_bound M hM hsf v hv a
      have hpow : 0 ≤ (q : ℝ) ^ l.length :=
        pow_nonneg (Nat.cast_nonneg q) _
      calc
        RowMass (Matrix.vecMul v (((a :: l).map M).prod)) =
            RowMass (Matrix.vecMul (Matrix.vecMul v (M a))
              ((l.map M).prod)) := by
          simp only [List.map_cons, List.prod_cons, Matrix.vecMul_vecMul]
        _ ≤ (q : ℝ) ^ l.length *
            RowMass (Matrix.vecMul v (M a)) := ih _ hvNext
        _ ≤ (q : ℝ) ^ l.length * ((q : ℝ) * RowMass v) :=
          mul_le_mul_of_nonneg_left hletter hpow
        _ = (q : ℝ) ^ (a :: l).length * RowMass v := by
          simp only [List.length_cons, pow_succ]
          ring

private theorem rowMass_word_bound {q m N : ℕ}
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (hM : ∀ a i j, 0 ≤ M a i j)
    (hsf : SuperfairRows M)
    (v : Fin m → ℝ) (hv : NonnegRow v)
    (z : Fin N → Fin q) :
    RowMass (Matrix.vecMul v (wordMatrix M z)) ≤
      (q : ℝ) ^ N * RowMass v := by
  simpa only [wordMatrix, List.map_ofFn, List.length_ofFn, Function.comp_def] using
    (rowMass_list_bound M hM hsf (List.ofFn z) v hv)

/-- The live part grows by at most the alphabet size per letter,
including empty words. Bienvenu–Cifuentes–Gimbert,
Proposition 32 and the argument following Claim 9. -/
theorem rowLive_word_growth {q m N : ℕ}
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (hM : ∀ a i j, 0 ≤ M a i j)
    (hsf : SuperfairRows M)
    (v : Fin m → ℝ) (hv : NonnegRow v)
    (z : Fin N → Fin q) :
    rowLive M (Matrix.vecMul v (wordMatrix M z)) ≤
      (q : ℝ) ^ N * rowLive M v := by
  let u : Fin m → ℝ :=
    fun i => v i - maxStableSubvector M v hv i
  have hs := (stableMax_exists M v hv).choose_spec
  have hu : NonnegRow u :=
    fun i => sub_nonneg.mpr (hs.2.1 i)
  have hW : ∀ i j, 0 ≤ wordMatrix M z i j :=
    wordMatrix_nonneg M hM z
  have huW : NonnegRow (Matrix.vecMul u (wordMatrix M z)) :=
    rowVecMul_nonneg u (wordMatrix M z) hu hW
  have hmass : RowMass u = rowLive M v :=
    (rowLive_eq_residualMass M v hv).symm
  calc
    rowLive M (Matrix.vecMul v (wordMatrix M z)) ≤
        rowLive M (Matrix.vecMul u (wordMatrix M z)) :=
      rowLive_peel_word M hM v hv z
    _ ≤ RowMass (Matrix.vecMul u (wordMatrix M z)) :=
      rowLive_le_mass M _ huW
    _ ≤ (q : ℝ) ^ N * RowMass u :=
      rowMass_word_bound M hM hsf u hu z
    _ = (q : ℝ) ^ N * rowLive M v := by rw [hmass]

/-- A uniform norm-to-Live bound for a word is equivalent to its
Live-to-Live bound. Bienvenu–Cifuentes–Gimbert, Claim 9,
at paper 27:35–28:14. -/
theorem rowLive_goodWord_iff {q m N : ℕ}
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (hM : ∀ a i j, 0 ≤ M a i j)
    (C : ℝ) (hC : 0 ≤ C) (z : Fin N → Fin q) :
    (∀ v : Fin m → ℝ, NonnegRow v →
        rowLive M (Matrix.vecMul v (wordMatrix M z)) ≤ C * RowMass v) ↔
      (∀ v : Fin m → ℝ, NonnegRow v →
        rowLive M (Matrix.vecMul v (wordMatrix M z)) ≤ C * rowLive M v) := by
  constructor
  · intro hweak v hv
    let u : Fin m → ℝ :=
      fun i => v i - maxStableSubvector M v hv i
    have hs := (stableMax_exists M v hv).choose_spec
    have hu : NonnegRow u :=
      fun i => sub_nonneg.mpr (hs.2.1 i)
    have hmass : RowMass u = rowLive M v :=
      (rowLive_eq_residualMass M v hv).symm
    calc
      rowLive M (Matrix.vecMul v (wordMatrix M z)) ≤
          rowLive M (Matrix.vecMul u (wordMatrix M z)) :=
        rowLive_peel_word M hM v hv z
      _ ≤ C * RowMass u := hweak u hu
      _ = C * rowLive M v := by rw [hmass]
  · intro hstrong v hv
    calc
      rowLive M (Matrix.vecMul v (wordMatrix M z)) ≤
          C * rowLive M v := hstrong v hv
      _ ≤ C * RowMass v :=
        mul_le_mul_of_nonneg_left (rowLive_le_mass M v hv) hC

end Agafonov

#print axioms Agafonov.wordMatrix_nonneg
#print axioms Agafonov.rowLive_peel_word
#print axioms Agafonov.rowLive_letter_increment
#print axioms Agafonov.rowLive_word_growth
#print axioms Agafonov.rowLive_goodWord_iff
