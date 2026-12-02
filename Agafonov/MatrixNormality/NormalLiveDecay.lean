import Agafonov.MatrixNormality.NormalAlignedBlocks
import Agafonov.MatrixNormality.StableCapitalGrowth
import Agafonov.MatrixNormality.WordRiskCompensation
import Agafonov.MatrixNormality.ComponentLiveInduction
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exponential decay of live capital along normal streams

This module implements the aligned good-block argument in
Bienvenu–Cifuentes–Gimbert (2026), Theorem 7. A word is good when its
matrix product contracts Live for every nonnegative incoming row.
Normality controls the frequency of bad aligned blocks, and the
superfair growth estimate controls both bad blocks and incomplete
terminal blocks.
-/

namespace Agafonov

open Filter Topology
open scoped BigOperators

/-- A list word is good when its matrix product contracts Live for every
nonnegative incoming row. Bienvenu–Cifuentes–Gimbert (2026), Theorem 7. -/
def tSevenGoodList {q m : ℕ}
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (β : ℝ) (L : ℕ) (w : List (Fin q)) : Prop :=
  ∀ u : Fin m → ℝ, NonnegRow u →
    rowLive M (Matrix.vecMul u (wordMatrixList M w)) ≤
      Real.exp (-β * (L : ℝ)) * rowLive M u

/-- Every prefix action preserves entrywise nonnegativity.
Bienvenu–Cifuentes–Gimbert (2026), Theorem 7. -/
theorem tSeven_prefix_nonneg {q m : ℕ}
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (hM : ∀ a i j, 0 ≤ M a i j)
    (X : ℕ → Fin q) (v : Fin m → ℝ) (hv : NonnegRow v)
    (n : ℕ) :
    NonnegRow
      (Matrix.vecMul v (wordMatrixList M (prefixList X n))) := by
  have hW :
      ∀ i j, 0 ≤ wordMatrixList M (prefixList X n) i j := by
    intro i j
    have hw := wordMatrix_nonneg M hM
      (fun i : Fin n => X i.val) i j
    simpa only [wordMatrix_eq_wordMatrixList, prefixList] using hw
  intro j
  change 0 ≤
    ∑ i : Fin m, v i * wordMatrixList M (prefixList X n) i j
  exact Finset.sum_nonneg (fun i _ => mul_nonneg (hv i) (hW i j))

/-- A prefix followed by a block acts by the product of the two word
matrices in input order. Bienvenu–Cifuentes–Gimbert (2026), Theorem 7. -/
theorem tSeven_prefix_action {q m : ℕ}
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (X : ℕ → Fin q) (v : Fin m → ℝ) (n L : ℕ) :
    Matrix.vecMul v (wordMatrixList M (prefixList X (n + L))) =
      Matrix.vecMul
        (Matrix.vecMul v (wordMatrixList M (prefixList X n)))
        (wordMatrixList M (prefixList (fun i => X (n + i)) L)) := by
  rw [prefix_add, wordMatrixList_append, Matrix.vecMul_vecMul]

/-- The list-coded and function-coded universal good-word events agree.
Bienvenu–Cifuentes–Gimbert (2026), Theorem 7. -/
theorem tSeven_good_fin_iff_list {q m L : ℕ}
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (β : ℝ) (z : Fin L → Fin q) :
    tSevenGoodList M β L (List.ofFn z) ↔
      (∀ u : Fin m → ℝ, NonnegRow u →
        rowLive M (Matrix.vecMul u (wordMatrix M z)) ≤
          Real.exp (-β * (L : ℝ)) * rowLive M u) := by
  simp only [tSevenGoodList, wordMatrix_eq_wordMatrixList]

/-- A nonnegative prefix row followed by any block can increase Live by
at most the alphabet-size factor for each letter. -/
private theorem tSeven_prefix_live_growth {q m : ℕ}
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (hM : ∀ a i j, 0 ≤ M a i j)
    (hsf : SuperfairRows M)
    (X : ℕ → Fin q) (v : Fin m → ℝ) (hv : NonnegRow v)
    (n r : ℕ) :
    rowLive M
        (Matrix.vecMul v (wordMatrixList M (prefixList X (n + r)))) ≤
      (q : ℝ) ^ r *
        rowLive M
          (Matrix.vecMul v (wordMatrixList M (prefixList X n))) := by
  rw [tSeven_prefix_action M X v n r]
  let z : Fin r → Fin q := fun i => X (n + i.val)
  have hz : prefixList (fun i => X (n + i)) r = List.ofFn z := rfl
  have hu :
      NonnegRow
        (Matrix.vecMul v (wordMatrixList M (prefixList X n))) :=
    tSeven_prefix_nonneg M hM X v hv n
  have hgrowth := rowLive_word_growth M hM hsf
    (Matrix.vecMul v (wordMatrixList M (prefixList X n))) hu z
  simpa only [wordMatrix_eq_wordMatrixList, hz] using hgrowth

private theorem tSeven_power_exp {q L : ℕ}
    (hq : 0 < q) :
    (q : ℝ) ^ L =
      Real.exp ((L : ℝ) * Real.log (q : ℝ)) := by
  have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  rw [Real.exp_nat_mul, Real.exp_log hqR]

open scoped Classical in
/-- Good blocks contract Live and bad blocks grow it by at most q^L.
The exponent records the multiplier selected at each aligned block.
Bienvenu–Cifuentes–Gimbert (2026), Theorem 7. -/
theorem tSeven_live_aligned_product {q m : ℕ}
    (hq : 0 < q)
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (hM : ∀ a i j, 0 ≤ M a i j)
    (hsf : SuperfairRows M)
    (β : ℝ) (L : ℕ)
    (X : ℕ → Fin q) (v : Fin m → ℝ) (hv : NonnegRow v)
    (K : ℕ) :
    rowLive M
      (Matrix.vecMul v (wordMatrixList M (prefixList X (K * L)))) ≤
      rowLive M v *
        Real.exp
          (∑ j ∈ Finset.range K,
            if tSevenGoodList M β L
              (prefixList (fun i => X (j * L + i)) L)
            then -β * (L : ℝ)
            else (L : ℝ) * Real.log (q : ℝ)) := by
  classical
  induction K with
  | zero =>
      simp [wordMatrixList, prefix_zero]
  | succ K ih =>
      let u : Fin m → ℝ :=
        Matrix.vecMul v (wordMatrixList M (prefixList X (K * L)))
      let w : Fin L → Fin q := fun i => X (K * L + i.val)
      have hwu :
          prefixList (fun i => X (K * L + i)) L = List.ofFn w := rfl
      have hu : NonnegRow u := by
        dsimp [u]
        exact tSeven_prefix_nonneg M hM X v hv (K * L)
      have hstep :
          rowLive M (Matrix.vecMul u (wordMatrixList M (List.ofFn w))) ≤
            Real.exp
              (if tSevenGoodList M β L (List.ofFn w)
                then -β * (L : ℝ)
                else (L : ℝ) * Real.log (q : ℝ)) *
              rowLive M u := by
        by_cases hgood : tSevenGoodList M β L (List.ofFn w)
        · simpa only [if_pos hgood] using hgood u hu
        · rw [if_neg hgood]
          calc
            rowLive M (Matrix.vecMul u
                (wordMatrixList M (List.ofFn w))) ≤
                (q : ℝ) ^ L * rowLive M u := by
              rw [← wordMatrix_eq_wordMatrixList M w]
              exact rowLive_word_growth M hM hsf u hu w
            _ = Real.exp ((L : ℝ) * Real.log (q : ℝ)) *
                rowLive M u := by
              rw [tSeven_power_exp hq]
      have hlen : (K + 1) * L = K * L + L :=
        Nat.succ_mul K L
      have haction :
          Matrix.vecMul v
              (wordMatrixList M (prefixList X ((K + 1) * L))) =
            Matrix.vecMul u (wordMatrixList M (List.ofFn w)) := by
        rw [hlen, tSeven_prefix_action M X v (K * L) L, hwu]
      have hsum :
          (∑ j ∈ Finset.range (K + 1),
            if tSevenGoodList M β L
              (prefixList (fun i => X (j * L + i)) L)
            then -β * (L : ℝ)
            else (L : ℝ) * Real.log (q : ℝ)) =
          (∑ j ∈ Finset.range K,
            if tSevenGoodList M β L
              (prefixList (fun i => X (j * L + i)) L)
            then -β * (L : ℝ)
            else (L : ℝ) * Real.log (q : ℝ)) +
          (if tSevenGoodList M β L (List.ofFn w)
            then -β * (L : ℝ)
            else (L : ℝ) * Real.log (q : ℝ)) := by
        rw [Finset.sum_range_succ, hwu]
      rw [haction]
      calc
        rowLive M (Matrix.vecMul u (wordMatrixList M (List.ofFn w))) ≤
            Real.exp
              (if tSevenGoodList M β L (List.ofFn w)
                then -β * (L : ℝ)
                else (L : ℝ) * Real.log (q : ℝ)) *
              rowLive M u := hstep
        _ ≤ Real.exp
              (if tSevenGoodList M β L (List.ofFn w)
                then -β * (L : ℝ)
                else (L : ℝ) * Real.log (q : ℝ)) *
              (rowLive M v *
                Real.exp
                  (∑ j ∈ Finset.range K,
                    if tSevenGoodList M β L
                      (prefixList (fun i => X (j * L + i)) L)
                    then -β * (L : ℝ)
                    else (L : ℝ) * Real.log (q : ℝ))) :=
          mul_le_mul_of_nonneg_left ih (Real.exp_nonneg _)
        _ = rowLive M v *
              Real.exp
                (∑ j ∈ Finset.range (K + 1),
                  if tSevenGoodList M β L
                    (prefixList (fun i => X (j * L + i)) L)
                  then -β * (L : ℝ)
                  else (L : ℝ) * Real.log (q : ℝ)) := by
          rw [hsum, Real.exp_add]
          ring

private theorem tSeven_aligned_live_decay {q m : ℕ}
    (hq : 0 < q)
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (hM : ∀ a i j, 0 ≤ M a i j)
    (hsf : SuperfairRows M)
    (β : ℝ) (hβ : 0 < β)
    (hCL10 :
      ∀ η : ℝ, 0 < η →
        ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
          1 - η ≤ wordProb N (fun z : Fin N → Fin q =>
            ∀ u : Fin m → ℝ, NonnegRow u →
              rowLive M (Matrix.vecMul u (wordMatrix M z)) ≤
                Real.exp (-β * (N : ℝ)) * rowLive M u))
    (X : ℕ → Fin q) (hX : IsNormal X)
    (v : Fin m → ℝ) (hv : NonnegRow v) :
    ∃ L K₀ : ℕ, 0 < L ∧
      ∀ K : ℕ, K₀ ≤ K →
        rowLive M
          (Matrix.vecMul v (wordMatrixList M (prefixList X (K * L)))) ≤
          rowLive M v *
            Real.exp (-(β / 2) * ((K * L : ℕ) : ℝ)) := by
  classical
  have hqone : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hlog : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg hqone
  let p : ℝ := β / (2 * (β + Real.log (q : ℝ)))
  have hden : 0 < 2 * (β + Real.log (q : ℝ)) := by
    nlinarith [hβ, hlog]
  have hp : 0 < p := by
    dsimp [p]
    exact div_pos hβ hden
  let η : ℝ := p / 2
  have hη : 0 < η := by
    dsimp [η]
    positivity
  obtain ⟨N₀, hN₀⟩ := hCL10 η hη
  let L : ℕ := max N₀ 1
  have hL : 0 < L := by
    dsimp [L]
    omega
  have hN : N₀ ≤ L := by
    dsimp [L]
    exact le_max_left N₀ 1
  have hword := hN₀ L hN
  let P : List (Fin q) → Prop := tSevenGoodList M β L
  have hequiv :
      (fun z : Fin L → Fin q =>
        ∀ u : Fin m → ℝ, NonnegRow u →
          rowLive M (Matrix.vecMul u (wordMatrix M z)) ≤
            Real.exp (-β * (L : ℝ)) * rowLive M u) =
      (fun z => P (List.ofFn z)) := by
    funext z
    exact propext (tSeven_good_fin_iff_list M β z).symm
  rw [hequiv] at hword
  have hbadLimit :
      1 - wordProb L (fun z : Fin L → Fin q => P (List.ofFn z)) ≤ η := by
    linarith [hword]
  have hηp : η < p := by
    dsimp [η]
    linarith
  have hpbad :
      1 - wordProb L (fun z : Fin L → Fin q => P (List.ofFn z)) < p :=
    lt_of_le_of_lt hbadLimit hηp
  obtain ⟨K₀, hK₀⟩ :=
    tSeven_aligned_bad_eventually_le hq X hX L hL P p hpbad
  refine ⟨L, K₀, hL, ?_⟩
  intro K hK
  let Q : ℕ → Prop := fun j =>
    P (prefixList (fun i => X (j * L + i)) L)
  let good : Finset ℕ := (Finset.range K).filter Q
  let bad : Finset ℕ := (Finset.range K).filter (fun j => ¬ Q j)
  let A : ℝ := -β * (L : ℝ)
  let B : ℝ := (L : ℝ) * Real.log (q : ℝ)
  have hbadK :
      (tSevenAlignedBadCount X L P K : ℝ) ≤ p * (K : ℝ) :=
    hK₀ K hK
  have hsplit :
      (∑ j ∈ Finset.range K, if Q j then A else B) =
        (∑ j ∈ good, if Q j then A else B) +
          (∑ j ∈ bad, if Q j then A else B) := by
    dsimp [good, bad]
    exact (Finset.sum_filter_add_sum_filter_not
      (Finset.range K) Q (fun j => if Q j then A else B)).symm
  have hgoodSum :
      (∑ j ∈ good, if Q j then A else B) =
        (good.card : ℝ) * A := by
    dsimp [good]
    calc
      (∑ j ∈ (Finset.range K).filter Q,
          if Q j then A else B) =
        ∑ j ∈ (Finset.range K).filter Q, A := by
          apply Finset.sum_congr rfl
          intro j hj
          simp [Q, (Finset.mem_filter.mp hj).2]
      _ = _ := by simp [nsmul_eq_mul]
  have hbadSum :
      (∑ j ∈ bad, if Q j then A else B) =
        (bad.card : ℝ) * B := by
    dsimp [bad]
    calc
      (∑ j ∈ (Finset.range K).filter (fun j => ¬ Q j),
          if Q j then A else B) =
        ∑ j ∈ (Finset.range K).filter (fun j => ¬ Q j), B := by
          apply Finset.sum_congr rfl
          intro j hj
          simp [(Finset.mem_filter.mp hj).2]
      _ = _ := by simp [nsmul_eq_mul]
  have hcardsNat : good.card + bad.card = K := by
    dsimp [good, bad]
    simpa using
      (Finset.card_filter_add_card_filter_not
        (s := Finset.range K) Q)
  have hcards :
      (good.card : ℝ) + (bad.card : ℝ) = (K : ℝ) := by
    exact_mod_cast hcardsNat
  have hbadCount :
      tSevenAlignedBadCount X L P K = bad.card := by
    simp [tSevenAlignedBadCount, bad, Q]
  have hbadCountCast :
      (bad.card : ℝ) = (tSevenAlignedBadCount X L P K : ℝ) := by
    exact_mod_cast hbadCount.symm
  have hsum :
      (∑ j ∈ Finset.range K, if Q j then A else B) =
        (K : ℝ) * A +
          (tSevenAlignedBadCount X L P K : ℝ) * (B - A) := by
    calc
      _ = (good.card : ℝ) * A + (bad.card : ℝ) * B := by
        rw [hsplit, hgoodSum, hbadSum]
      _ = ((good.card : ℝ) + (bad.card : ℝ)) * A +
            (bad.card : ℝ) * (B - A) := by ring
      _ = _ := by
        rw [hcards, hbadCountCast]
  have hBA : 0 ≤ B - A := by
    dsimp [A, B]
    have hLnon : (0 : ℝ) ≤ (L : ℝ) := Nat.cast_nonneg _
    nlinarith [hβ.le, hlog, hLnon]
  have hcoeff :
      p * (B - A) = (β / 2) * (L : ℝ) := by
    dsimp [p, A, B]
    field_simp [ne_of_gt hden]
    ring
  have hfactor :
      p * (K : ℝ) * (B - A) =
        (K : ℝ) * ((β / 2) * (L : ℝ)) := by
    calc
      _ = (K : ℝ) * (p * (B - A)) := by ring
      _ = _ := by rw [hcoeff]
  have hsumBound :
      (∑ j ∈ Finset.range K,
        if Q j then -β * (L : ℝ)
        else (L : ℝ) * Real.log (q : ℝ)) ≤
        -(β / 2) * ((K * L : ℕ) : ℝ) := by
    calc
      _ = (K : ℝ) * A +
          (tSevenAlignedBadCount X L P K : ℝ) * (B - A) := by
        exact hsum
      _ ≤ (K : ℝ) * A +
          p * (K : ℝ) * (B - A) :=
        add_le_add le_rfl
          (mul_le_mul_of_nonneg_right hbadK hBA)
      _ = -(β / 2) * ((K * L : ℕ) : ℝ) := by
        rw [hfactor]
        dsimp [A]
        push_cast
        ring
  have hprod :=
    tSeven_live_aligned_product hq M hM hsf β L X v hv K
  have hAligned :
      rowLive M
        (Matrix.vecMul v (wordMatrixList M (prefixList X (K * L)))) ≤
        rowLive M v *
          Real.exp (-(β / 2) * ((K * L : ℕ) : ℝ)) := by
    calc
      _ ≤ rowLive M v *
          Real.exp
            (∑ j ∈ Finset.range K,
              if tSevenGoodList M β L
                (prefixList (fun i => X (j * L + i)) L)
              then -β * (L : ℝ)
              else (L : ℝ) * Real.log (q : ℝ)) := hprod
      _ ≤ rowLive M v *
          Real.exp (-(β / 2) * ((K * L : ℕ) : ℝ)) := by
        exact mul_le_mul_of_nonneg_left
          (Real.exp_monotone hsumBound)
          (rowLive_nonneg M v hv)
  exact hAligned

private theorem tSeven_all_prefix_decay {q m : ℕ}
    (hq : 0 < q)
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (hM : ∀ a i j, 0 ≤ M a i j)
    (hsf : SuperfairRows M)
    (β : ℝ) (hβ : 0 < β)
    (X : ℕ → Fin q) (v : Fin m → ℝ) (hv : NonnegRow v)
    (L : ℕ) (hL : 0 < L) (K₀ : ℕ)
    (hAligned : ∀ K : ℕ, K₀ ≤ K →
      rowLive M
        (Matrix.vecMul v (wordMatrixList M (prefixList X (K * L)))) ≤
        rowLive M v *
          Real.exp (-(β / 2) * ((K * L : ℕ) : ℝ))) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ,
      rowLive M
        (Matrix.vecMul v (wordMatrixList M (prefixList X n))) ≤
          C * Real.exp (-(β / 2) * (n : ℝ)) := by
  let γ : ℝ := β / 2
  let n₀ : ℕ := K₀ * L
  let initial : ℝ := rowLive M v
  let C₀ : ℝ :=
    ((q : ℝ) ^ L * initial) * Real.exp (γ * (L : ℝ))
  let C₁ : ℝ :=
    ((q : ℝ) ^ n₀ * initial) * Real.exp (γ * (n₀ : ℝ))
  let C : ℝ := C₀ + C₁
  have hqone : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hqnonneg : (0 : ℝ) ≤ (q : ℝ) := by linarith
  have hγ : 0 < γ := by
    dsimp [γ]
    positivity
  have hinit : 0 ≤ initial := by
    dsimp [initial]
    exact rowLive_nonneg M v hv
  have hC₀ : 0 ≤ C₀ := by
    dsimp [C₀]
    exact mul_nonneg
      (mul_nonneg (pow_nonneg hqnonneg _) hinit)
      (Real.exp_nonneg _)
  have hC₁ : 0 ≤ C₁ := by
    dsimp [C₁]
    exact mul_nonneg
      (mul_nonneg (pow_nonneg hqnonneg _) hinit)
      (Real.exp_nonneg _)
  have hC : 0 ≤ C := by
    dsimp [C]
    linarith
  refine ⟨C, hC, ?_⟩
  intro n
  let K : ℕ := n / L
  let r : ℕ := n % L
  let live : ℕ → ℝ := fun t =>
    rowLive M (Matrix.vecMul v (wordMatrixList M (prefixList X t)))
  have hdecomp : n = K * L + r := by
    dsimp [K, r]
    calc
      n = n % L + L * (n / L) := (Nat.mod_add_div n L).symm
      _ = (n / L) * L + n % L := by ac_rfl
  by_cases hn : n₀ ≤ n
  · have hn' : K₀ * L ≤ n := by
      simpa [n₀] using hn
    have hK : K₀ ≤ K := by
      dsimp [K]
      exact (Nat.le_div_iff_mul_le hL).2 hn'
    have hr : r < L := Nat.mod_lt n hL
    have hstep : live n ≤ (q : ℝ) ^ r * live (K * L) := by
      dsimp [live]
      rw [hdecomp]
      exact tSeven_prefix_live_growth M hM hsf X v hv (K * L) r
    have hpow : (q : ℝ) ^ r ≤ (q : ℝ) ^ L :=
      pow_le_pow_right₀ hqone hr.le
    have hliveKL : 0 ≤ live (K * L) := by
      dsimp [live]
      exact rowLive_nonneg M _ (tSeven_prefix_nonneg M hM X v hv (K * L))
    have hAlignedK :
        live (K * L) ≤ initial *
          Real.exp (-γ * ((K * L : ℕ) : ℝ)) := by
      simpa [live, initial, γ] using hAligned K hK
    have hbound :
        live n ≤
          ((q : ℝ) ^ L * initial) *
            Real.exp (-γ * ((K * L : ℕ) : ℝ)) := by
      calc
        live n ≤ (q : ℝ) ^ r * live (K * L) := hstep
        _ ≤ (q : ℝ) ^ L * live (K * L) :=
          mul_le_mul_of_nonneg_right hpow hliveKL
        _ ≤ (q : ℝ) ^ L *
            (initial * Real.exp (-γ * ((K * L : ℕ) : ℝ))) :=
          mul_le_mul_of_nonneg_left hAlignedK (pow_nonneg hqnonneg _)
        _ = _ := by ring
    have hrle : (r : ℝ) ≤ (L : ℝ) := by exact_mod_cast hr.le
    have hExp :
        -γ * ((K * L : ℕ) : ℝ) ≤
          γ * (L : ℝ) - γ * (n : ℝ) := by
      rw [hdecomp]
      push_cast
      nlinarith [mul_nonneg hγ.le (sub_nonneg.mpr hrle)]
    have hresult : live n ≤ C * Real.exp (-γ * (n : ℝ)) := by
      calc
        live n ≤
            ((q : ℝ) ^ L * initial) *
              Real.exp (-γ * ((K * L : ℕ) : ℝ)) := hbound
        _ ≤ ((q : ℝ) ^ L * initial) *
            Real.exp (γ * (L : ℝ) - γ * (n : ℝ)) :=
          mul_le_mul_of_nonneg_left (Real.exp_monotone hExp)
            (mul_nonneg (pow_nonneg hqnonneg _) hinit)
        _ = C₀ * Real.exp (-γ * (n : ℝ)) := by
          dsimp [C₀]
          rw [sub_eq_add_neg, Real.exp_add]
          ring
        _ ≤ C * Real.exp (-γ * (n : ℝ)) := by
          apply mul_le_mul_of_nonneg_right _ (Real.exp_nonneg _)
          dsimp [C]
          linarith
    simpa [live, γ] using hresult
  · have hlt : n < n₀ := Nat.lt_of_not_ge hn
    have hprefixGrow : live n ≤ (q : ℝ) ^ n * initial := by
      simpa [live, initial, wordMatrixList, Matrix.vecMul_one] using
        (tSeven_prefix_live_growth M hM hsf X v hv 0 n)
    have hpow : (q : ℝ) ^ n ≤ (q : ℝ) ^ n₀ :=
      pow_le_pow_right₀ hqone hlt.le
    have hfactor :
        (q : ℝ) ^ n * initial ≤ (q : ℝ) ^ n₀ * initial :=
      mul_le_mul_of_nonneg_right hpow hinit
    have hnreal : (n : ℝ) ≤ (n₀ : ℝ) := by exact_mod_cast hlt.le
    have hexp :
        Real.exp (γ * (n : ℝ)) ≤ Real.exp (γ * (n₀ : ℝ)) :=
      Real.exp_monotone (mul_le_mul_of_nonneg_left hnreal hγ.le)
    have hsmall :
        live n * Real.exp (γ * (n : ℝ)) ≤ C₁ := by
      calc
        live n * Real.exp (γ * (n : ℝ)) ≤
            ((q : ℝ) ^ n * initial) * Real.exp (γ * (n : ℝ)) :=
          mul_le_mul_of_nonneg_right hprefixGrow (Real.exp_nonneg _)
        _ ≤ ((q : ℝ) ^ n₀ * initial) * Real.exp (γ * (n : ℝ)) :=
          mul_le_mul_of_nonneg_right hfactor (Real.exp_nonneg _)
        _ ≤ ((q : ℝ) ^ n₀ * initial) * Real.exp (γ * (n₀ : ℝ)) :=
          mul_le_mul_of_nonneg_left hexp
            (mul_nonneg (pow_nonneg hqnonneg _) hinit)
        _ = C₁ := rfl
    have hresult : live n ≤ C * Real.exp (-γ * (n : ℝ)) := by
      calc
        live n =
            (live n * Real.exp (γ * (n : ℝ))) *
              Real.exp (-γ * (n : ℝ)) := by
          rw [mul_assoc, ← Real.exp_add, neg_mul, add_neg_cancel, Real.exp_zero, mul_one]
        _ ≤ C₁ * Real.exp (-γ * (n : ℝ)) :=
          mul_le_mul_of_nonneg_right hsmall (Real.exp_nonneg _)
        _ ≤ C * Real.exp (-γ * (n : ℝ)) := by
          apply mul_le_mul_of_nonneg_right _ (Real.exp_nonneg _)
          dsimp [C]
          linarith
    simpa [live, γ] using hresult

/-- A CL10 rate gives exponential Live decay along each normal stream.
The rate is halved to pay for the frequency of bad aligned blocks and
for the incomplete terminal block. Bienvenu–Cifuentes–Gimbert (2026),
Theorem 7. -/
theorem tSeven_live_exponential_of_CL10 {q m : ℕ}
    (hq : 0 < q)
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (hM : ∀ a i j, 0 ≤ M a i j)
    (hsf : SuperfairRows M)
    (β : ℝ) (hβ : 0 < β)
    (hCL10 :
      ∀ η : ℝ, 0 < η →
        ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
          1 - η ≤ wordProb N (fun z : Fin N → Fin q =>
            ∀ u : Fin m → ℝ, NonnegRow u →
              rowLive M (Matrix.vecMul u (wordMatrix M z)) ≤
                Real.exp (-β * (N : ℝ)) * rowLive M u))
    (X : ℕ → Fin q) (hX : IsNormal X)
    (v : Fin m → ℝ) (hv : NonnegRow v) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ,
      rowLive M
        (Matrix.vecMul v (wordMatrixList M (prefixList X n))) ≤
          C * Real.exp (-(β / 2) * (n : ℝ)) := by
  obtain ⟨L, K₀, hL, hAligned⟩ :=
    tSeven_aligned_live_decay hq M hM hsf β hβ hCL10 X hX v hv
  exact tSeven_all_prefix_decay hq M hM hsf β hβ
    X v hv L hL K₀ hAligned

/-- Theorem 7 without a separate CL10 premise: Claim 10 supplies a
matrix-family rate, and the aligned-block argument gives a possibly
row- and stream-dependent prefactor. Bienvenu–Cifuentes–Gimbert (2026),
Theorem 7 and Claim 10. -/
theorem tSeven_live_exponential {q m : ℕ}
    (hq : 0 < q)
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (hM : ∀ a i j, 0 ≤ M a i j)
    (hsf : SuperfairRows M) :
    ∃ β : ℝ, 0 < β ∧
      ∀ (X : ℕ → Fin q), IsNormal X →
      ∀ (v : Fin m → ℝ), NonnegRow v →
        ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ,
          rowLive M
            (Matrix.vecMul v (wordMatrixList M (prefixList X n))) ≤
              C * Real.exp (-(β / 2) * (n : ℝ)) := by
  obtain ⟨β, hβ, hCL10⟩ := componentLive_contraction hq M hM hsf
  refine ⟨β, hβ, ?_⟩
  intro X hX v hv
  exact tSeven_live_exponential_of_CL10
    hq M hM hsf β hβ hCL10 X hX v hv

#print axioms tSeven_prefix_nonneg
#print axioms tSeven_prefix_action
#print axioms tSeven_good_fin_iff_list
#print axioms tSeven_live_aligned_product
#print axioms tSeven_live_exponential_of_CL10
#print axioms tSeven_live_exponential

end Agafonov
