import Agafonov.Kamae1973.ApproximantKernel
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.Pi

/-!
# Finite-state Markov approximants

This file packages the order-`m` maximal-coupling construction used in Kamae,
*Subsequences of normal sequences* (1973), Lemma 3.1, pp. 136–139.  The path
kernel is normalized and consistent, its first marginal is the Bernoulli law,
and its second marginal agrees with the prescribed stationary law through
block length `m + 1`.
-/

namespace Agafonov.Kamae1973

open scoped BigOperators

noncomputable section

private noncomputable def transitionWeight (μ : BlockFamily Bool) (m : ℕ)
    (v : Fin m → Bool) (y : Bool) : ℝ :=
  if y then predictor μ m v else 1 - predictor μ m v

private theorem law_mul_transitionWeight (μ : BlockFamily Bool) (m : ℕ)
    (v : Fin m → Bool) (y : Bool) :
    μ.law m v * transitionWeight μ m v y =
      μ.law (m + 1) (Fin.snoc v y) := by
  exact law_mul_transition μ m v y

private noncomputable def boolPathWeight (μ : BlockFamily Bool) (m : ℕ) :
    (n : ℕ) → (Fin m → Bool) → (Fin n → Bool) → ℝ
  | 0, _, _ => 1
  | n + 1, v, y =>
      transitionWeight μ m v (y 0) *
        boolPathWeight μ m n (shiftState v (y 0)) (Fin.tail y)

private def pairWord {A B : Type*} {n : ℕ}
    (u : Fin n → A) (v : Fin n → B) : Fin n → A × B :=
  fun i => (u i, v i)

private theorem pairWord_cons_left {A B : Type*} {n : ℕ}
    (a : A) (u : Fin n → A) (v : Fin (n + 1) → B) :
    pairWord (Fin.cons a u) v =
      Fin.cons (a, v 0) (pairWord u (Fin.tail v)) := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i <;> rfl

private theorem pairWord_cons_right {A B : Type*} {n : ℕ}
    (u : Fin (n + 1) → A) (b : B) (v : Fin n → B) :
    pairWord u (Fin.cons b v) =
      Fin.cons (u 0, b) (pairWord (Fin.tail u) v) := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i <;> rfl

private theorem pairWord_snoc {A B : Type*} {n : ℕ}
    (u : Fin n → A) (a : A) (v : Fin n → B) (b : B) :
    pairWord (Fin.snoc u a) (Fin.snoc v b) =
      Fin.snoc (pairWord u v) (a, b) := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [pairWord]

private theorem snocEquiv_apply_pair {A : Type*} {n : ℕ}
    (au : A × (Fin n → A)) :
    (Fin.snocEquiv (fun _ : Fin (n + 1) => A)) au =
      Fin.snoc au.2 au.1 := by
  rfl

private theorem tail_snoc_eq_snoc_tail {C : Type*} {n : ℕ}
    (z : Fin (n + 1) → C) (c : C) :
    Fin.tail (Fin.snoc z c : Fin (n + 2) → C) =
      (Fin.snoc (Fin.tail z) c : Fin (n + 1) → C) := by
  calc Fin.tail (Fin.snoc z c : Fin (n + 2) → C)
        = Fin.tail (Fin.snoc (Fin.cons (z 0) (Fin.tail z)) c : Fin (n + 2) → C) := by
          rw [Fin.cons_self_tail]
    _ = (Fin.snoc (Fin.tail z) c : Fin (n + 1) → C) := by
          rw [← Fin.cons_snoc_eq_snoc_cons, Fin.tail_cons]

private def stateAfter {m n : ℕ} (v : Fin m → Bool)
    (y : Fin n → Bool) : Fin m → Bool :=
  fun i =>
    if h : i.1 + n < m then
      v ⟨i.1 + n, h⟩
    else
      y ⟨i.1 + n - m, by omega⟩

private theorem stateAfter_zero {m : ℕ} (v : Fin m → Bool)
    (y : Fin 0 → Bool) : stateAfter v y = v := by
  funext i
  have hi : i.1 + 0 < m := by simp
  simp [stateAfter]

private theorem stateAfter_memory {m : ℕ} (v y : Fin m → Bool) :
    stateAfter v y = y := by
  funext i
  have hnot : ¬i.1 + m < m := by omega
  simp [stateAfter, hnot]

private theorem stateAfter_cons {m n : ℕ} (v : Fin m → Bool)
    (y : Bool) (ys : Fin n → Bool) :
    stateAfter v (Fin.cons y ys) =
      stateAfter (shiftState v y) ys := by
  cases m with
  | zero => exact Subsingleton.elim _ _
  | succ k =>
      funext i
      by_cases hdeep : i.1 + (n + 1) < k + 1
      · have houter : i.1 + n < k + 1 := by omega
        have hidx :
            (⟨i.1 + n, houter⟩ : Fin (k + 1)).succ =
              (⟨i.1 + (n + 1), hdeep⟩ : Fin (k + 1)).castSucc := by
          apply Fin.ext
          simp only [Fin.val_succ, Fin.val_castSucc]
          omega
        simp only [stateAfter, hdeep, houter, dif_pos, shiftState]
        change v ⟨i.1 + (n + 1), hdeep⟩ =
          (Fin.snoc v y : Fin (k + 2) → Bool)
            (⟨i.1 + n, houter⟩ : Fin (k + 1)).succ
        rw [hidx, Fin.snoc_castSucc]
      · by_cases houter : i.1 + n < k + 1
        · have heq : i.1 + n = k := by omega
          have hleftIndex :
              (⟨i.1 + (n + 1) - (k + 1), by omega⟩ : Fin (n + 1)) = 0 := by
            apply Fin.ext
            change i.1 + (n + 1) - (k + 1) = 0
            omega
          have hrightIndex :
              (⟨i.1 + n, houter⟩ : Fin (k + 1)).succ = Fin.last (k + 1) := by
            apply Fin.ext
            change i.1 + n + 1 = k + 1
            omega
          simp only [stateAfter, hdeep, houter, dif_pos, shiftState]
          simp only [dif_neg not_false]
          rw [hleftIndex, Fin.cons_zero]
          change y = (Fin.snoc v y : Fin (k + 2) → Bool)
            (⟨i.1 + n, houter⟩ : Fin (k + 1)).succ
          rw [hrightIndex, Fin.snoc_last]
        · have hleft : ¬i.1 + (n + 1) < k + 1 := by omega
          let j : Fin n := ⟨i.1 + n - (k + 1), by omega⟩
          have hindex :
              (⟨i.1 + (n + 1) - (k + 1), by omega⟩ : Fin (n + 1)) =
                j.succ := by
            apply Fin.ext
            change i.1 + (n + 1) - (k + 1) =
              (i.1 + n - (k + 1)) + 1
            omega
          simp only [stateAfter, hleft, houter]
          simp only [dif_neg not_false]
          rw [hindex, Fin.cons_succ]

private theorem stateAfter_succ {m n : ℕ} (v : Fin m → Bool)
    (y : Fin (n + 1) → Bool) :
    stateAfter v y =
      stateAfter (shiftState v (y 0)) (Fin.tail y) := by
  calc
    stateAfter v y =
        stateAfter v (Fin.cons (y 0) (Fin.tail y)) := by
      rw [Fin.cons_self_tail]
    _ = stateAfter (shiftState v (y 0)) (Fin.tail y) :=
      stateAfter_cons v (y 0) (Fin.tail y)

private theorem coupledPathWeight_nonneg {b : ℕ}
    (P : LetterDistribution b) (aStar : Fin b) (μ : BlockFamily Bool)
    (hp0 : 0 < P.prob aStar) (hp1 : P.prob aStar < 1) :
    ∀ (m n : ℕ) (v : Fin m → Bool)
      (z : Fin n → Fin b × Bool),
      0 ≤ coupledPathWeight P aStar μ m n v z
  | m, 0, v, z => by simp [coupledPathWeight]
  | m, n + 1, v, z => by
      rw [coupledPathWeight]
      exact mul_nonneg
        (maxCoupling_nonneg P aStar hp0 hp1
          (predictor_nonneg μ m v) (predictor_le_one μ m v) (z 0))
        (coupledPathWeight_nonneg P aStar μ hp0 hp1 m n
          (shiftState v (z 0).2) (Fin.tail z))

private theorem coupledPathWeight_sum {b : ℕ}
    (P : LetterDistribution b) (aStar : Fin b) (μ : BlockFamily Bool)
    (hp1 : P.prob aStar < 1) (m n : ℕ) (v : Fin m → Bool) :
    (∑ z : Fin n → Fin b × Bool,
      coupledPathWeight P aStar μ m n v z) = 1 := by
  induction n generalizing v with
  | zero => simp [coupledPathWeight]
  | succ n ih =>
      calc
        (∑ z : Fin (n + 1) → Fin b × Bool,
            coupledPathWeight P aStar μ m (n + 1) v z) =
            ∑ cz : (Fin b × Bool) × (Fin n → Fin b × Bool),
              coupledPathWeight P aStar μ m (n + 1) v
                (Fin.cons cz.1 cz.2) := by
          exact ((Fin.consEquiv
            (fun _ : Fin (n + 1) => Fin b × Bool)).sum_comp
              (fun z => coupledPathWeight P aStar μ m (n + 1) v z)).symm
        _ = ∑ cz : (Fin b × Bool) × (Fin n → Fin b × Bool),
              maxCoupling P aStar (predictor μ m v) cz.1 *
                coupledPathWeight P aStar μ m n
                  (shiftState v cz.1.2) cz.2 := by
          apply Finset.sum_congr rfl
          intro cz _
          simp [coupledPathWeight]
        _ = ∑ c : Fin b × Bool,
              maxCoupling P aStar (predictor μ m v) c *
                (∑ z : Fin n → Fin b × Bool,
                  coupledPathWeight P aStar μ m n
                    (shiftState v c.2) z) := by
          rw [Fintype.sum_prod_type]
          apply Finset.sum_congr rfl
          intro c _
          rw [Finset.mul_sum]
        _ = ∑ c : Fin b × Bool,
              maxCoupling P aStar (predictor μ m v) c := by
          apply Finset.sum_congr rfl
          intro c _
          rw [ih, mul_one]
        _ = 1 := maxCoupling_sum P aStar hp1 (predictor μ m v)

private theorem coupledPathWeight_prefix {b : ℕ}
    (P : LetterDistribution b) (aStar : Fin b) (μ : BlockFamily Bool)
    (hp1 : P.prob aStar < 1) (m n : ℕ)
    (v : Fin m → Bool) (z : Fin n → Fin b × Bool) :
    (∑ c : Fin b × Bool,
      coupledPathWeight P aStar μ m (n + 1) v (Fin.snoc z c)) =
      coupledPathWeight P aStar μ m n v z := by
  induction n generalizing v with
  | zero =>
      simpa [coupledPathWeight, Fin.snoc_zero] using
        maxCoupling_sum P aStar hp1 (predictor μ m v)
  | succ n ih =>
      calc
        (∑ c : Fin b × Bool,
            coupledPathWeight P aStar μ m (n + 2) v
              (Fin.snoc z c)) =
            ∑ c : Fin b × Bool,
              maxCoupling P aStar (predictor μ m v) (z 0) *
                coupledPathWeight P aStar μ m (n + 1)
                  (shiftState v (z 0).2)
                  (Fin.snoc (Fin.tail z) c) := by
          apply Finset.sum_congr rfl
          intro c _
          rw [coupledPathWeight]
          simp only [Fin.snoc_apply_zero]
          rw [tail_snoc_eq_snoc_tail]
        _ = maxCoupling P aStar (predictor μ m v) (z 0) *
              (∑ c : Fin b × Bool,
                coupledPathWeight P aStar μ m (n + 1)
                  (shiftState v (z 0).2)
                  (Fin.snoc (Fin.tail z) c)) := by
          rw [Finset.mul_sum]
        _ = maxCoupling P aStar (predictor μ m v) (z 0) *
              coupledPathWeight P aStar μ m n
                (shiftState v (z 0).2) (Fin.tail z) := by
          rw [ih]
        _ = coupledPathWeight P aStar μ m (n + 1) v z := by
          rw [coupledPathWeight]

private theorem sum_shiftState_weighted (μ : BlockFamily Bool) (m : ℕ)
    (F : (Fin m → Bool) → ℝ) :
    (∑ v : Fin m → Bool, ∑ y : Bool,
      μ.law (m + 1) (Fin.snoc v y) * F (shiftState v y)) =
      ∑ w : Fin m → Bool, μ.law m w * F w := by
  classical
  calc
    (∑ v : Fin m → Bool, ∑ y : Bool,
        μ.law (m + 1) (Fin.snoc v y) * F (shiftState v y)) =
        ∑ w : Fin m → Bool,
          (∑ v : Fin m → Bool, ∑ y : Bool,
            if shiftState v y = w then
              μ.law (m + 1) (Fin.snoc v y)
            else 0) * F w := by
      symm
      calc
        (∑ w : Fin m → Bool,
            (∑ v : Fin m → Bool, ∑ y : Bool,
              if shiftState v y = w then
                μ.law (m + 1) (Fin.snoc v y)
              else 0) * F w) =
            ∑ w : Fin m → Bool, ∑ v : Fin m → Bool, ∑ y : Bool,
              if shiftState v y = w then
                μ.law (m + 1) (Fin.snoc v y) * F w
              else 0 := by
          apply Finset.sum_congr rfl
          intro w _
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro v _
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro y _
          by_cases h : shiftState v y = w <;> simp [h]
        _ = ∑ v : Fin m → Bool, ∑ w : Fin m → Bool, ∑ y : Bool,
              if shiftState v y = w then
                μ.law (m + 1) (Fin.snoc v y) * F w
              else 0 := by
          rw [Finset.sum_comm]
        _ = ∑ v : Fin m → Bool, ∑ y : Bool, ∑ w : Fin m → Bool,
              if shiftState v y = w then
                μ.law (m + 1) (Fin.snoc v y) * F w
              else 0 := by
          apply Finset.sum_congr rfl
          intro v _
          rw [Finset.sum_comm]
        _ = ∑ v : Fin m → Bool, ∑ y : Bool,
              μ.law (m + 1) (Fin.snoc v y) * F (shiftState v y) := by
          apply Finset.sum_congr rfl
          intro v _
          apply Finset.sum_congr rfl
          intro y _
          simp
    _ = ∑ w : Fin m → Bool, μ.law m w * F w := by
      apply Finset.sum_congr rfl
      intro w _
      rw [state_law_stationary μ m w]

private theorem approximantLaw_shift_invariant {b : ℕ}
    (P : LetterDistribution b) (aStar : Fin b) (μ : BlockFamily Bool)
    (hp1 : P.prob aStar < 1) (m n : ℕ)
    (z : Fin n → Fin b × Bool) :
    (∑ c : Fin b × Bool,
      approximantLaw P aStar μ m (n + 1) (Fin.cons c z)) =
      approximantLaw P aStar μ m n z := by
  classical
  unfold approximantLaw
  calc
    (∑ c : Fin b × Bool, ∑ v : Fin m → Bool,
        μ.law m v *
          coupledPathWeight P aStar μ m (n + 1) v (Fin.cons c z)) =
        ∑ v : Fin m → Bool, ∑ c : Fin b × Bool,
          μ.law m v *
            (maxCoupling P aStar (predictor μ m v) c *
              coupledPathWeight P aStar μ m n
                (shiftState v c.2) z) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro v _
      apply Finset.sum_congr rfl
      intro c _
      simp [coupledPathWeight]
    _ = ∑ v : Fin m → Bool, ∑ y : Bool,
          μ.law m v *
            ((∑ a : Fin b,
              maxCoupling P aStar (predictor μ m v) (a, y)) *
              coupledPathWeight P aStar μ m n
                (shiftState v y) z) := by
      apply Finset.sum_congr rfl
      intro v _
      calc
        (∑ c : Fin b × Bool,
            μ.law m v *
              (maxCoupling P aStar (predictor μ m v) c *
                coupledPathWeight P aStar μ m n
                  (shiftState v c.2) z)) =
            ∑ a : Fin b, ∑ y : Bool,
              μ.law m v *
                (maxCoupling P aStar (predictor μ m v) (a, y) *
                  coupledPathWeight P aStar μ m n
                    (shiftState v y) z) := by
          rw [Fintype.sum_prod_type]
        _ = ∑ y : Bool, ∑ a : Fin b,
              μ.law m v *
                (maxCoupling P aStar (predictor μ m v) (a, y) *
                  coupledPathWeight P aStar μ m n
                    (shiftState v y) z) := by
          rw [Finset.sum_comm]
        _ = ∑ y : Bool,
              μ.law m v *
                ((∑ a : Fin b,
                  maxCoupling P aStar (predictor μ m v) (a, y)) *
                  coupledPathWeight P aStar μ m n
                    (shiftState v y) z) := by
          apply Finset.sum_congr rfl
          intro y _
          rw [Finset.sum_mul, Finset.mul_sum]
    _ = ∑ v : Fin m → Bool, ∑ y : Bool,
          μ.law m v *
            (transitionWeight μ m v y *
              coupledPathWeight P aStar μ m n
                (shiftState v y) z) := by
      apply Finset.sum_congr rfl
      intro v _
      apply Finset.sum_congr rfl
      intro y _
      rw [maxCoupling_sum_fst P aStar hp1]
      rfl
    _ = ∑ v : Fin m → Bool, ∑ y : Bool,
          μ.law (m + 1) (Fin.snoc v y) *
            coupledPathWeight P aStar μ m n
              (shiftState v y) z := by
      apply Finset.sum_congr rfl
      intro v _
      apply Finset.sum_congr rfl
      intro y _
      rw [← mul_assoc, law_mul_transitionWeight]
    _ = ∑ w : Fin m → Bool,
          μ.law m w * coupledPathWeight P aStar μ m n w z := by
      exact sum_shiftState_weighted μ m
        (fun w => coupledPathWeight P aStar μ m n w z)

private theorem coupledPathWeight_sum_bool {b : ℕ}
    (P : LetterDistribution b) (aStar : Fin b) (μ : BlockFamily Bool)
    (hp1 : P.prob aStar < 1) :
    ∀ (m n : ℕ) (v : Fin m → Bool) (u : Fin n → Fin b),
      (∑ y : Fin n → Bool,
        coupledPathWeight P aStar μ m n v (pairWord u y)) =
        ∏ i : Fin n, P.prob (u i)
  | m, 0, v, u => by simp [coupledPathWeight]
  | m, n + 1, v, u => by
      calc
        (∑ y : Fin (n + 1) → Bool,
            coupledPathWeight P aStar μ m (n + 1) v
              (pairWord u y)) =
            ∑ bys : Bool × (Fin n → Bool),
              coupledPathWeight P aStar μ m (n + 1) v
                (pairWord u (Fin.cons bys.1 bys.2)) := by
          exact ((Fin.consEquiv
            (fun _ : Fin (n + 1) => Bool)).sum_comp
              (fun y => coupledPathWeight P aStar μ m (n + 1) v
                (pairWord u y))).symm
        _ = ∑ bys : Bool × (Fin n → Bool),
              maxCoupling P aStar (predictor μ m v) (u 0, bys.1) *
                coupledPathWeight P aStar μ m n
                  (shiftState v bys.1)
                  (pairWord (Fin.tail u) bys.2) := by
          apply Finset.sum_congr rfl
          intro bys _
          rw [pairWord_cons_right]
          simp [coupledPathWeight]
        _ = ∑ y : Bool,
              maxCoupling P aStar (predictor μ m v) (u 0, y) *
                (∑ ys : Fin n → Bool,
                  coupledPathWeight P aStar μ m n
                    (shiftState v y)
                    (pairWord (Fin.tail u) ys)) := by
          rw [Fintype.sum_prod_type]
          apply Finset.sum_congr rfl
          intro y _
          rw [Finset.mul_sum]
        _ = ∑ y : Bool,
              maxCoupling P aStar (predictor μ m v) (u 0, y) *
                (∏ i : Fin n, P.prob (Fin.tail u i)) := by
          apply Finset.sum_congr rfl
          intro y _
          rw [coupledPathWeight_sum_bool P aStar μ hp1]
        _ = P.prob (u 0) *
              (∏ i : Fin n, P.prob (Fin.tail u i)) := by
          rw [← Finset.sum_mul, maxCoupling_sum_snd P aStar hp1]
        _ = ∏ i : Fin (n + 1), P.prob (u i) := by
          rw [Fin.prod_univ_succ]
          rfl

private theorem coupledPathWeight_sum_letter {b : ℕ}
    (P : LetterDistribution b) (aStar : Fin b) (μ : BlockFamily Bool)
    (hp1 : P.prob aStar < 1) :
    ∀ (m n : ℕ) (v : Fin m → Bool) (y : Fin n → Bool),
      (∑ u : Fin n → Fin b,
        coupledPathWeight P aStar μ m n v (pairWord u y)) =
        boolPathWeight μ m n v y
  | m, 0, v, y => by simp [coupledPathWeight, boolPathWeight]
  | m, n + 1, v, y => by
      calc
        (∑ u : Fin (n + 1) → Fin b,
            coupledPathWeight P aStar μ m (n + 1) v
              (pairWord u y)) =
            ∑ aus : Fin b × (Fin n → Fin b),
              coupledPathWeight P aStar μ m (n + 1) v
                (pairWord (Fin.cons aus.1 aus.2) y) := by
          exact ((Fin.consEquiv
            (fun _ : Fin (n + 1) => Fin b)).sum_comp
              (fun u => coupledPathWeight P aStar μ m (n + 1) v
                (pairWord u y))).symm
        _ = ∑ aus : Fin b × (Fin n → Fin b),
              maxCoupling P aStar (predictor μ m v) (aus.1, y 0) *
                coupledPathWeight P aStar μ m n
                  (shiftState v (y 0))
                  (pairWord aus.2 (Fin.tail y)) := by
          apply Finset.sum_congr rfl
          intro aus _
          rw [pairWord_cons_left]
          simp [coupledPathWeight]
        _ = ∑ a : Fin b,
              maxCoupling P aStar (predictor μ m v) (a, y 0) *
                (∑ us : Fin n → Fin b,
                  coupledPathWeight P aStar μ m n
                    (shiftState v (y 0))
                    (pairWord us (Fin.tail y))) := by
          rw [Fintype.sum_prod_type]
          apply Finset.sum_congr rfl
          intro a _
          rw [Finset.mul_sum]
        _ = ∑ a : Fin b,
              maxCoupling P aStar (predictor μ m v) (a, y 0) *
                boolPathWeight μ m n
                  (shiftState v (y 0)) (Fin.tail y) := by
          apply Finset.sum_congr rfl
          intro a _
          rw [coupledPathWeight_sum_letter P aStar μ hp1]
        _ = transitionWeight μ m v (y 0) *
              boolPathWeight μ m n
                (shiftState v (y 0)) (Fin.tail y) := by
          rw [← Finset.sum_mul, maxCoupling_sum_fst P aStar hp1]
          rfl
        _ = boolPathWeight μ m (n + 1) v y := by
          rw [boolPathWeight]

private noncomputable def endpointWeight (μ : BlockFamily Bool) (m n : ℕ)
    (v w : Fin m → Bool) : ℝ :=
  ∑ y : Fin n → Bool,
    if stateAfter v y = w then boolPathWeight μ m n v y else 0

private theorem endpointWeight_succ (μ : BlockFamily Bool) (m n : ℕ)
    (v w : Fin m → Bool) :
    endpointWeight μ m (n + 1) v w =
      ∑ y : Bool,
        transitionWeight μ m v y *
          endpointWeight μ m n (shiftState v y) w := by
  classical
  unfold endpointWeight
  calc
    (∑ ys : Fin (n + 1) → Bool,
        if stateAfter v ys = w then
          boolPathWeight μ m (n + 1) v ys
        else 0) =
        ∑ yys : Bool × (Fin n → Bool),
          if stateAfter v (Fin.cons yys.1 yys.2) = w then
            boolPathWeight μ m (n + 1) v (Fin.cons yys.1 yys.2)
          else 0 := by
      exact ((Fin.consEquiv
        (fun _ : Fin (n + 1) => Bool)).sum_comp
          (fun ys => if stateAfter v ys = w then
            boolPathWeight μ m (n + 1) v ys else 0)).symm
    _ = ∑ y : Bool, ∑ ys : Fin n → Bool,
          transitionWeight μ m v y *
            (if stateAfter (shiftState v y) ys = w then
              boolPathWeight μ m n (shiftState v y) ys
            else 0) := by
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro y _
      apply Finset.sum_congr rfl
      intro ys _
      rw [stateAfter_cons]
      by_cases h : stateAfter (shiftState v y) ys = w <;>
        simp [h, boolPathWeight]
    _ = ∑ y : Bool,
          transitionWeight μ m v y *
            (∑ ys : Fin n → Bool,
              if stateAfter (shiftState v y) ys = w then
                boolPathWeight μ m n (shiftState v y) ys
              else 0) := by
      apply Finset.sum_congr rfl
      intro y _
      rw [Finset.mul_sum]

private theorem endpointWeight_stationary (μ : BlockFamily Bool) (m : ℕ) :
    ∀ (n : ℕ) (w : Fin m → Bool),
      (∑ v : Fin m → Bool, μ.law m v * endpointWeight μ m n v w) =
        μ.law m w
  | 0, w => by
      simp [endpointWeight, stateAfter_zero, boolPathWeight]
  | n + 1, w => by
      rw [show
        (∑ v : Fin m → Bool,
          μ.law m v * endpointWeight μ m (n + 1) v w) =
          ∑ v : Fin m → Bool,
            μ.law m v *
              (∑ y : Bool,
                transitionWeight μ m v y *
                  endpointWeight μ m n (shiftState v y) w) by
        apply Finset.sum_congr rfl
        intro v _
        rw [endpointWeight_succ]]
      calc
        (∑ v : Fin m → Bool,
            μ.law m v *
              (∑ y : Bool,
                transitionWeight μ m v y *
                  endpointWeight μ m n (shiftState v y) w)) =
            ∑ v : Fin m → Bool, ∑ y : Bool,
              (μ.law m v * transitionWeight μ m v y) *
                endpointWeight μ m n (shiftState v y) w := by
          apply Finset.sum_congr rfl
          intro v _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro y _
          rw [mul_assoc]
        _ = ∑ v : Fin m → Bool, ∑ y : Bool,
              μ.law (m + 1) (Fin.snoc v y) *
                endpointWeight μ m n (shiftState v y) w := by
          apply Finset.sum_congr rfl
          intro v _
          apply Finset.sum_congr rfl
          intro y _
          rw [law_mul_transitionWeight]
        _ = ∑ s : Fin m → Bool,
              μ.law m s * endpointWeight μ m n s w := by
          exact sum_shiftState_weighted μ m
            (fun s => endpointWeight μ m n s w)
        _ = μ.law m w := endpointWeight_stationary μ m n w

private theorem endpointWeight_memory (μ : BlockFamily Bool) (m : ℕ)
    (v w : Fin m → Bool) :
    endpointWeight μ m m v w = boolPathWeight μ m m v w := by
  unfold endpointWeight
  simp_rw [stateAfter_memory]
  simp

private theorem boolPathWeight_memory_marginal (μ : BlockFamily Bool)
    (m : ℕ) (w : Fin m → Bool) :
    (∑ v : Fin m → Bool,
      μ.law m v * boolPathWeight μ m m v w) = μ.law m w := by
  simpa [endpointWeight_memory] using endpointWeight_stationary μ m m w

private theorem boolPathWeight_snoc (μ : BlockFamily Bool) (m n : ℕ)
    (v : Fin m → Bool) (y : Fin n → Bool) (c : Bool) :
    boolPathWeight μ m (n + 1) v (Fin.snoc y c) =
      boolPathWeight μ m n v y *
        transitionWeight μ m (stateAfter v y) c := by
  induction n generalizing v with
  | zero =>
      simp [boolPathWeight, Fin.snoc_zero, stateAfter_zero]
  | succ n ih =>
      rw [boolPathWeight]
      simp only [Fin.snoc_apply_zero]
      rw [tail_snoc_eq_snoc_tail, ih, stateAfter_succ]
      rw [boolPathWeight]
      simp only [mul_assoc]

private theorem boolPathWeight_memory_succ_marginal (μ : BlockFamily Bool)
    (m : ℕ) (y : Fin m → Bool) (c : Bool) :
    (∑ v : Fin m → Bool,
      μ.law m v * boolPathWeight μ m (m + 1) v (Fin.snoc y c)) =
      μ.law (m + 1) (Fin.snoc y c) := by
  simp_rw [boolPathWeight_snoc, stateAfter_memory, ← mul_assoc]
  rw [← Finset.sum_mul, boolPathWeight_memory_marginal]
  exact law_mul_transitionWeight μ m y c

private theorem boolPathWeight_long_marginal (μ : BlockFamily Bool)
    (m : ℕ) (y : Fin (m + 1) → Bool) :
    (∑ v : Fin m → Bool,
      μ.law m v * boolPathWeight μ m (m + 1) v y) =
      μ.law (m + 1) y := by
  calc
    (∑ v : Fin m → Bool,
        μ.law m v * boolPathWeight μ m (m + 1) v y) =
        ∑ v : Fin m → Bool,
          μ.law m v * boolPathWeight μ m (m + 1) v
            (Fin.snoc (Fin.init y) (y (Fin.last m))) := by
      rw [Fin.snoc_init_self]
    _ = μ.law (m + 1)
          (Fin.snoc (Fin.init y) (y (Fin.last m))) :=
      boolPathWeight_memory_succ_marginal μ m (Fin.init y) (y (Fin.last m))
    _ = μ.law (m + 1) y := by
      rw [Fin.snoc_init_self]

private theorem snd_prefix_consistent {A B : Type*}
    [Fintype A] [Fintype B] (ν : BlockFamily (A × B))
    (n : ℕ) (v : Fin n → B) :
    (∑ y : B, ν.snd (n + 1) (Fin.snoc v y)) = ν.snd n v := by
  classical
  change
    (∑ y : B, ∑ u : Fin (n + 1) → A,
      ν.law (n + 1) (pairWord u (Fin.snoc v y))) =
      ∑ u : Fin n → A, ν.law n (pairWord u v)
  calc
    (∑ y : B, ∑ u : Fin (n + 1) → A,
        ν.law (n + 1) (pairWord u (Fin.snoc v y))) =
        ∑ y : B, ∑ au : A × (Fin n → A),
          ν.law (n + 1)
            (pairWord (Fin.snoc au.2 au.1) (Fin.snoc v y)) := by
      apply Finset.sum_congr rfl
      intro y _
      calc
        (∑ u : Fin (n + 1) → A,
            ν.law (n + 1) (pairWord u (Fin.snoc v y))) =
            ∑ au : A × (Fin n → A),
              ν.law (n + 1)
                (pairWord
                  ((Fin.snocEquiv (fun _ : Fin (n + 1) => A)) au)
                  (Fin.snoc v y)) := by
          exact ((Fin.snocEquiv (fun _ : Fin (n + 1) => A)).sum_comp
            (fun u => ν.law (n + 1) (pairWord u (Fin.snoc v y)))).symm
        _ = ∑ au : A × (Fin n → A),
              ν.law (n + 1)
                (pairWord (Fin.snoc au.2 au.1) (Fin.snoc v y)) := by
          apply Finset.sum_congr rfl
          intro au _
          rw [snocEquiv_apply_pair]
    _ = ∑ y : B, ∑ au : A × (Fin n → A),
          ν.law (n + 1)
            (Fin.snoc (pairWord au.2 v) (au.1, y)) := by
      apply Finset.sum_congr rfl
      intro y _
      apply Finset.sum_congr rfl
      intro au _
      rw [pairWord_snoc]
    _ = ∑ y : B, ∑ a : A, ∑ u : Fin n → A,
          ν.law (n + 1) (Fin.snoc (pairWord u v) (a, y)) := by
      apply Finset.sum_congr rfl
      intro y _
      rw [Fintype.sum_prod_type]
    _ = ∑ a : A, ∑ y : B, ∑ u : Fin n → A,
          ν.law (n + 1) (Fin.snoc (pairWord u v) (a, y)) := by
      rw [Finset.sum_comm]
    _ = ∑ a : A, ∑ u : Fin n → A, ∑ y : B,
          ν.law (n + 1) (Fin.snoc (pairWord u v) (a, y)) := by
      apply Finset.sum_congr rfl
      intro a _
      rw [Finset.sum_comm]
    _ = ∑ u : Fin n → A, ∑ a : A, ∑ y : B,
          ν.law (n + 1) (Fin.snoc (pairWord u v) (a, y)) := by
      rw [Finset.sum_comm]
    _ = ∑ u : Fin n → A, ∑ z : A × B,
          ν.law (n + 1) (Fin.snoc (pairWord u v) z) := by
      apply Finset.sum_congr rfl
      intro u _
      rw [Fintype.sum_prod_type]
    _ = ∑ u : Fin n → A, ν.law n (pairWord u v) := by
      apply Finset.sum_congr rfl
      intro u _
      exact ν.prefix_consistent n (pairWord u v)

private theorem law_eq_of_le {C : Type*} [Fintype C]
    {p q : (n : ℕ) → (Fin n → C) → ℝ}
    (hp : ∀ (n : ℕ) (w : Fin n → C),
      (∑ c : C, p (n + 1) (Fin.snoc w c)) = p n w)
    (hq : ∀ (n : ℕ) (w : Fin n → C),
      (∑ c : C, q (n + 1) (Fin.snoc w c)) = q n w)
    {n k : ℕ} (hn : n ≤ k) (h : p k = q k) : p n = q n := by
  induction k generalizing n with
  | zero =>
      have hnzero : n = 0 := Nat.eq_zero_of_le_zero hn
      subst n
      exact h
  | succ k ih =>
      by_cases htop : n = k + 1
      · subst n
        exact h
      · have hn' : n ≤ k := by omega
        apply ih hn'
        funext w
        rw [← hp k w, ← hq k w, h]

private theorem sum_law_snoc (μ : BlockFamily Bool) (m : ℕ) (y : Bool) :
    (∑ v : Fin m → Bool, μ.law (m + 1) (Fin.snoc v y)) =
      μ.law 1 (fun _ => y) := by
  induction m with
  | zero =>
      rw [Fintype.sum_unique]
      apply congrArg (μ.law 1)
      exact Fin.snoc_zero _ y
  | succ m ih =>
      calc
        (∑ v : Fin (m + 1) → Bool,
            μ.law ((m + 1) + 1) (Fin.snoc v y)) =
            ∑ cv : Bool × (Fin m → Bool),
              μ.law ((m + 1) + 1)
                (Fin.snoc (Fin.cons cv.1 cv.2) y) := by
          exact ((Fin.consEquiv
            (fun _ : Fin (m + 1) => Bool)).sum_comp
              (fun v => μ.law ((m + 1) + 1) (Fin.snoc v y))).symm
        _ = ∑ cv : Bool × (Fin m → Bool),
              μ.law ((m + 1) + 1)
                (Fin.cons cv.1 (Fin.snoc cv.2 y)) := by
          apply Finset.sum_congr rfl
          intro cv _
          rw [Fin.cons_snoc_eq_snoc_cons]
        _ = ∑ c : Bool, ∑ v : Fin m → Bool,
              μ.law ((m + 1) + 1)
                (Fin.cons c (Fin.snoc v y)) := by
          rw [Fintype.sum_prod_type]
        _ = ∑ v : Fin m → Bool, ∑ c : Bool,
              μ.law ((m + 1) + 1)
                (Fin.cons c (Fin.snoc v y)) := by
          rw [Finset.sum_comm]
        _ = ∑ v : Fin m → Bool,
              μ.law (m + 1) (Fin.snoc v y) := by
          apply Finset.sum_congr rfl
          intro v _
          exact μ.shift_invariant (m + 1) (Fin.snoc v y)
        _ = μ.law 1 (fun _ => y) := ih

/-- The order-`m` maximal-coupling law is a stationary block family, as in
Kamae 1973, Lemma 3.1 (pp. 136–139). -/
noncomputable def approximant {b : ℕ} (P : LetterDistribution b)
    (aStar : Fin b) (μ : BlockFamily Bool)
    (hp0 : 0 < P.prob aStar) (hp1 : P.prob aStar < 1) (m : ℕ) :
    BlockFamily (Fin b × Bool) where
  law := approximantLaw P aStar μ m
  nonneg := by
    intro n z
    unfold approximantLaw
    exact Finset.sum_nonneg fun v _ =>
      mul_nonneg (μ.nonneg m v)
        (coupledPathWeight_nonneg P aStar μ hp0 hp1 m n v z)
  normalized := by
    intro n
    unfold approximantLaw
    calc
      (∑ z : Fin n → Fin b × Bool, ∑ v : Fin m → Bool,
          μ.law m v * coupledPathWeight P aStar μ m n v z) =
          ∑ v : Fin m → Bool, ∑ z : Fin n → Fin b × Bool,
            μ.law m v * coupledPathWeight P aStar μ m n v z := by
        rw [Finset.sum_comm]
      _ = ∑ v : Fin m → Bool,
            μ.law m v *
              (∑ z : Fin n → Fin b × Bool,
                coupledPathWeight P aStar μ m n v z) := by
        apply Finset.sum_congr rfl
        intro v _
        rw [Finset.mul_sum]
      _ = ∑ v : Fin m → Bool, μ.law m v := by
        apply Finset.sum_congr rfl
        intro v _
        rw [coupledPathWeight_sum P aStar μ hp1, mul_one]
      _ = 1 := μ.normalized m
  prefix_consistent := by
    intro n z
    unfold approximantLaw
    calc
      (∑ c : Fin b × Bool, ∑ v : Fin m → Bool,
          μ.law m v *
            coupledPathWeight P aStar μ m (n + 1) v (Fin.snoc z c)) =
          ∑ v : Fin m → Bool, ∑ c : Fin b × Bool,
            μ.law m v *
              coupledPathWeight P aStar μ m (n + 1) v
                (Fin.snoc z c) := by
        rw [Finset.sum_comm]
      _ = ∑ v : Fin m → Bool,
            μ.law m v *
              (∑ c : Fin b × Bool,
                coupledPathWeight P aStar μ m (n + 1) v
                  (Fin.snoc z c)) := by
        apply Finset.sum_congr rfl
        intro v _
        rw [Finset.mul_sum]
      _ = ∑ v : Fin m → Bool,
            μ.law m v * coupledPathWeight P aStar μ m n v z := by
        apply Finset.sum_congr rfl
        intro v _
        rw [coupledPathWeight_prefix P aStar μ hp1]
  shift_invariant := by
    intro n z
    exact approximantLaw_shift_invariant P aStar μ hp1 m n z

/-- The bundled approximant has the defining finite-block law. -/
theorem approximant_law {b : ℕ} (P : LetterDistribution b)
    (aStar : Fin b) (μ : BlockFamily Bool)
    (hp0 : 0 < P.prob aStar) (hp1 : P.prob aStar < 1)
    (m n : ℕ) (z : Fin n → Fin b × Bool) :
    (approximant P aStar μ hp0 hp1 m).law n z =
      approximantLaw P aStar μ m n z := rfl

/-- Every approximant has Bernoulli first marginal, the first marginal identity in
Kamae 1973, Lemma 3.1 (pp. 136–139). -/
theorem approximant_fst {b : ℕ} (P : LetterDistribution b)
    (aStar : Fin b) (μ : BlockFamily Bool)
    (hp0 : 0 < P.prob aStar) (hp1 : P.prob aStar < 1)
    (m n : ℕ) :
    (approximant P aStar μ hp0 hp1 m).fst n =
      fun u : Fin n → Fin b => ∏ i : Fin n, P.prob (u i) := by
  classical
  funext u
  change
    (∑ y : Fin n → Bool, ∑ v : Fin m → Bool,
      μ.law m v *
        coupledPathWeight P aStar μ m n v (pairWord u y)) =
      ∏ i : Fin n, P.prob (u i)
  rw [Finset.sum_comm]
  calc
    (∑ v : Fin m → Bool, ∑ y : Fin n → Bool,
        μ.law m v *
          coupledPathWeight P aStar μ m n v (pairWord u y)) =
        ∑ v : Fin m → Bool,
          μ.law m v *
            (∑ y : Fin n → Bool,
              coupledPathWeight P aStar μ m n v (pairWord u y)) := by
      apply Finset.sum_congr rfl
      intro v _
      rw [Finset.mul_sum]
    _ = ∑ v : Fin m → Bool,
          μ.law m v * (∏ i : Fin n, P.prob (u i)) := by
      apply Finset.sum_congr rfl
      intro v _
      rw [coupledPathWeight_sum_bool P aStar μ hp1]
    _ = (∑ v : Fin m → Bool, μ.law m v) *
          (∏ i : Fin n, P.prob (u i)) := by
      rw [Finset.sum_mul]
    _ = ∏ i : Fin n, P.prob (u i) := by
      rw [μ.normalized, one_mul]

private theorem approximant_snd_at_memory_succ {b : ℕ}
    (P : LetterDistribution b) (aStar : Fin b) (μ : BlockFamily Bool)
    (hp0 : 0 < P.prob aStar) (hp1 : P.prob aStar < 1)
    (m : ℕ) :
    (approximant P aStar μ hp0 hp1 m).snd (m + 1) = μ.law (m + 1) := by
  classical
  funext y
  change
    (∑ u : Fin (m + 1) → Fin b, ∑ v : Fin m → Bool,
      μ.law m v *
        coupledPathWeight P aStar μ m (m + 1) v (pairWord u y)) =
      μ.law (m + 1) y
  rw [Finset.sum_comm]
  calc
    (∑ v : Fin m → Bool, ∑ u : Fin (m + 1) → Fin b,
        μ.law m v *
          coupledPathWeight P aStar μ m (m + 1) v (pairWord u y)) =
        ∑ v : Fin m → Bool,
          μ.law m v *
            (∑ u : Fin (m + 1) → Fin b,
              coupledPathWeight P aStar μ m (m + 1) v
                (pairWord u y)) := by
      apply Finset.sum_congr rfl
      intro v _
      rw [Finset.mul_sum]
    _ = ∑ v : Fin m → Bool,
          μ.law m v * boolPathWeight μ m (m + 1) v y := by
      apply Finset.sum_congr rfl
      intro v _
      rw [coupledPathWeight_sum_letter P aStar μ hp1]
    _ = μ.law (m + 1) y := boolPathWeight_long_marginal μ m y

/-- Up through memory length plus one, the second marginal of the approximant is
exactly the prescribed stationary block law, as in Kamae 1973, Lemma 3.1
(pp. 136–139). -/
theorem approximant_snd {b : ℕ} (P : LetterDistribution b)
    (aStar : Fin b) (μ : BlockFamily Bool)
    (hp0 : 0 < P.prob aStar) (hp1 : P.prob aStar < 1)
    {m n : ℕ} (hn : n ≤ m + 1) :
    (approximant P aStar μ hp0 hp1 m).snd n = μ.law n := by
  exact law_eq_of_le
    (p := fun r => (approximant P aStar μ hp0 hp1 m).snd r)
    (q := μ.law)
    (snd_prefix_consistent (approximant P aStar μ hp0 hp1 m))
    μ.prefix_consistent hn
    (approximant_snd_at_memory_succ P aStar μ hp0 hp1 m)

/-- The distinguished one-letter mass is the averaged maximal-coupling overlap,
the formula in Kamae 1973, Lemma 3.1 (pp. 136–139). -/
theorem approximant_one_aStar_true {b : ℕ} (P : LetterDistribution b)
    (aStar : Fin b) (μ : BlockFamily Bool)
    (hp0 : 0 < P.prob aStar) (hp1 : P.prob aStar < 1)
    (m : ℕ) :
    (approximant P aStar μ hp0 hp1 m).law 1
        (fun _ => (aStar, true)) =
      ∑ v : Fin m → Bool,
        μ.law m v * min (P.prob aStar) (predictor μ m v) := by
  change
    (∑ v : Fin m → Bool,
      μ.law m v *
        coupledPathWeight P aStar μ m 1 v
          (fun _ => (aStar, true))) =
      ∑ v : Fin m → Bool,
        μ.law m v * min (P.prob aStar) (predictor μ m v)
  apply Finset.sum_congr rfl
  intro v _
  simp [coupledPathWeight, maxCoupling_aStar_true]

/-- The one-density of a stationary block family is the average of its
order-`m` predictor, the identity used in Kamae 1973, Lemma 3.1
(pp. 136–139). -/
theorem law_one_true_eq_sum_predictor (μ : BlockFamily Bool) (m : ℕ) :
    μ.law 1 (fun _ => true) =
      ∑ v : Fin m → Bool, μ.law m v * predictor μ m v := by
  calc
    μ.law 1 (fun _ => true) =
        ∑ v : Fin m → Bool,
          μ.law (m + 1) (Fin.snoc v true) :=
      (sum_law_snoc μ m true).symm
    _ = ∑ v : Fin m → Bool,
          μ.law m v * predictor μ m v := by
      apply Finset.sum_congr rfl
      intro v _
      exact (law_mul_predictor μ m v).symm

end

end Agafonov.Kamae1973

#print axioms Agafonov.Kamae1973.approximant
#print axioms Agafonov.Kamae1973.approximant_law
#print axioms Agafonov.Kamae1973.approximant_fst
#print axioms Agafonov.Kamae1973.approximant_snd
#print axioms Agafonov.Kamae1973.approximant_one_aStar_true
#print axioms Agafonov.Kamae1973.law_one_true_eq_sum_predictor
