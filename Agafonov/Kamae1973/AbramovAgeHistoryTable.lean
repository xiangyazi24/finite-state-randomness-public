import Agafonov.Kamae1973.InducedCappedLaw
import Agafonov.Kamae1973.InducedCapRefinement
import Agafonov.Kamae1973.ReturnGapTails
import Agafonov.Kamae1973.ReturnGapHistorySums
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith

/-!
# Finite age and return-history probability tables

A stationary binary block law determines the joint law of the current bit
and the age of the previous one, together with a finite capped history of
preceding returns. These are the finite-cylinder tables used in Kamae
(1973), Lemma 4.2, (4.20)–(4.26).
-/

namespace Agafonov.Kamae1973

open scoped BigOperators

abbrev ReturnAgeAtom (p K A : ℕ) :=
  Option (Fin A × (Fin p → Fin (K + 1)))

/-- The finite joint atom/bit table is obtained from binary cylinder sums.
Kamae (1973), Lemma 4.2, equations (4.20)–(4.26). -/
noncomputable def returnAgeHistoryJoint
    (μ : BlockFamily Bool) (p K A : ℕ) :
    ReturnAgeAtom p K A × Bool → ℝ := by
  classical
  exact fun qb =>
    match qb with
    | (none, false) => returnAllZeroMass μ (A + 1)
    | (none, true) => returnZerosThenOneMass μ A
    | (some (a, v), false) =>
        ∑' d : ReturnGapTuple p,
          if returnGapCapTuple K d = v then
            returnGapRightTailMass μ d (a.val + 1) else 0
    | (some (a, v), true) =>
        ∑' d : ReturnGapTuple p,
          if returnGapCapTuple K d = v then
            returnGapMass μ (Fin.snoc d a.val) else 0

/-- The finite marginal of the age/history atom. -/
noncomputable def returnAgeHistoryMarginal
    (μ : BlockFamily Bool) (p K A : ℕ)
    (q : ReturnAgeAtom p K A) : ℝ :=
  ∑ b : Bool, returnAgeHistoryJoint μ p K A (q, b)

/-- The Palm mass of a capped predecessor history and a surviving gap. -/
noncomputable def returnPalmHistorySurvival
    (μ : BlockFamily Bool) (p K a : ℕ)
    (v : Fin p → Fin (K + 1)) : ℝ :=
  (∑' d : ReturnGapTuple p,
    if returnGapCapTuple K d = v then
      returnGapRightTailMass μ d a else 0) / returnGapOneMass μ

/-- The Palm mass of a capped predecessor history and an exact next gap. -/
noncomputable def returnPalmHistoryHit
    (μ : BlockFamily Bool) (p K a : ℕ)
    (v : Fin p → Fin (K + 1)) : ℝ :=
  (∑' d : ReturnGapTuple p,
    if returnGapCapTuple K d = v then
      returnGapMass μ (Fin.snoc d a) else 0) / returnGapOneMass μ

private theorem returnRightTail_le_parent
    (μ : BlockFamily Bool) {p : ℕ}
    (d : ReturnGapTuple p) (R : ℕ) :
    returnGapRightTailMass μ d R ≤ returnGapMass μ d := by
  have hsplit := returnGap_forward_finite μ d R
  have hsum :
      0 ≤ ∑ r ∈ Finset.range R, returnGapMass μ (Fin.snoc d r) :=
    Finset.sum_nonneg (fun r _ => returnGapMass_nonneg μ (Fin.snoc d r))
  linarith

private theorem returnRightHit_le_parent
    (μ : BlockFamily Bool) {p : ℕ}
    (d : ReturnGapTuple p) (r : ℕ) :
    returnGapMass μ (Fin.snoc d r) ≤ returnGapMass μ d := by
  have hsplit := returnGap_forward_finite μ d (r + 1)
  have hsingle :
      returnGapMass μ (Fin.snoc d r) ≤
        ∑ k ∈ Finset.range (r + 1),
          returnGapMass μ (Fin.snoc d k) := by
    exact Finset.single_le_sum (f := fun k => returnGapMass μ (Fin.snoc d k))
      (fun k _ => returnGapMass_nonneg μ (Fin.snoc d k))
      (Finset.mem_range.mpr (Nat.lt_succ_self r))
  have htail := (returnGapRightTail_le μ d (r + 1)).1
  linarith

private theorem returnTailFiber_summable
    (μ : BlockFamily Bool) (p K R : ℕ)
    (v : Fin p → Fin (K + 1)) :
    Summable (fun d : ReturnGapTuple p =>
      if returnGapCapTuple K d = v then
        returnGapRightTailMass μ d R else 0) := by
  classical
  refine Summable.of_nonneg_of_le ?_ ?_ (returnGapMass_summable μ p)
  · intro d
    split_ifs with h
    · exact (returnGapRightTail_le μ d R).1
    · exact le_refl 0
  · intro d
    split_ifs with h
    · exact returnRightTail_le_parent μ d R
    · exact returnGapMass_nonneg μ d

private theorem returnHitFiber_summable
    (μ : BlockFamily Bool) (p K r : ℕ)
    (v : Fin p → Fin (K + 1)) :
    Summable (fun d : ReturnGapTuple p =>
      if returnGapCapTuple K d = v then
        returnGapMass μ (Fin.snoc d r) else 0) := by
  classical
  refine Summable.of_nonneg_of_le ?_ ?_ (returnGapMass_summable μ p)
  · intro d
    split_ifs with h
    · exact returnGapMass_nonneg μ (Fin.snoc d r)
    · exact le_refl 0
  · intro d
    split_ifs with h
    · exact returnRightHit_le_parent μ d r
    · exact returnGapMass_nonneg μ d

private theorem returnTailFiber_step
    (μ : BlockFamily Bool) (p K a : ℕ)
    (v : Fin p → Fin (K + 1)) :
    (∑' d : ReturnGapTuple p,
      if returnGapCapTuple K d = v then
        returnGapRightTailMass μ d a else 0) =
    (∑' d : ReturnGapTuple p,
      if returnGapCapTuple K d = v then
        returnGapMass μ (Fin.snoc d a) else 0) +
    (∑' d : ReturnGapTuple p,
      if returnGapCapTuple K d = v then
        returnGapRightTailMass μ d (a + 1) else 0) := by
  classical
  have hh := returnHitFiber_summable μ p K a v
  have ht := returnTailFiber_summable μ p K (a + 1) v
  calc
    (∑' d : ReturnGapTuple p,
        if returnGapCapTuple K d = v then
          returnGapRightTailMass μ d a else 0) =
      ∑' d : ReturnGapTuple p,
        ((if returnGapCapTuple K d = v then
            returnGapMass μ (Fin.snoc d a) else 0) +
         (if returnGapCapTuple K d = v then
            returnGapRightTailMass μ d (a + 1) else 0)) := by
        apply tsum_congr
        intro d
        by_cases h : returnGapCapTuple K d = v
        · simp only [h, if_pos]
          exact returnGapRightTail_step μ d a
        · simp [h]
    _ = (∑' d : ReturnGapTuple p,
        if returnGapCapTuple K d = v then
          returnGapMass μ (Fin.snoc d a) else 0) +
        (∑' d : ReturnGapTuple p,
          if returnGapCapTuple K d = v then
            returnGapRightTailMass μ d (a + 1) else 0) :=
      hh.tsum_add ht

/-- Summability of the age/history fiber, using the completed-word
probability as a summable majorant. Kamae (1973), Lemma 4.2. -/
theorem returnAgeHistoryFiber_summable
    (μ : BlockFamily Bool) (p K A : ℕ)
    (a : Fin A) (v : Fin p → Fin (K + 1)) (b : Bool) :
    Summable (fun d : ReturnGapTuple p =>
      if returnGapCapTuple K d = v then
        if b then returnGapMass μ (Fin.snoc d a.val)
        else returnGapRightTailMass μ d (a.val + 1)
      else 0) := by
  cases b with
  | false =>
      simpa using returnTailFiber_summable μ p K (a.val + 1) v
  | true =>
      simpa using returnHitFiber_summable μ p K a.val v

/-- Every cell of the finite joint age/history table is nonnegative.
Kamae (1973), Lemma 4.2. -/
theorem returnAgeHistoryJoint_nonneg
    (μ : BlockFamily Bool) (p K A : ℕ)
    (qb : ReturnAgeAtom p K A × Bool) :
    0 ≤ returnAgeHistoryJoint μ p K A qb := by
  classical
  rcases qb with ⟨q, b⟩
  cases q with
  | none =>
      cases b <;> exact μ.nonneg _ _
  | some av =>
      rcases av with ⟨a, v⟩
      cases b with
      | false =>
          change 0 ≤ ∑' d : ReturnGapTuple p,
            if returnGapCapTuple K d = v then
              returnGapRightTailMass μ d (a.val + 1) else 0
          apply tsum_nonneg
          intro d
          split_ifs with h
          · exact (returnGapRightTail_le μ d (a.val + 1)).1
          · exact le_refl 0
      | true =>
          change 0 ≤ ∑' d : ReturnGapTuple p,
            if returnGapCapTuple K d = v then
              returnGapMass μ (Fin.snoc d a.val) else 0
          apply tsum_nonneg
          intro d
          split_ifs with h
          · exact returnGapMass_nonneg μ (Fin.snoc d a.val)
          · exact le_refl 0

/-- The star atom has the two zero-cylinder masses and marginal a_A.
Kamae (1973), Lemma 4.2, (4.14). -/
theorem returnAgeHistoryJoint_star
    (μ : BlockFamily Bool) (p K A : ℕ) :
    returnAgeHistoryJoint μ p K A (none, false) =
      returnAllZeroMass μ (A + 1) ∧
    returnAgeHistoryJoint μ p K A (none, true) =
      returnZerosThenOneMass μ A ∧
    returnAgeHistoryMarginal μ p K A none =
      returnAllZeroMass μ A := by
  refine ⟨rfl, rfl, ?_⟩
  unfold returnAgeHistoryMarginal
  rw [Fintype.sum_bool]
  change returnZerosThenOneMass μ A +
      returnAllZeroMass μ (A + 1) = returnAllZeroMass μ A
  rw [returnZerosThenOne_eq_sub]
  ring

/-- A non-star age cell has stationary mass rho times Palm survival.
Kamae (1973), Lemma 4.2, (4.20)–(4.26). -/
theorem returnAgeHistoryMarginal_some
    (μ : BlockFamily Bool) (hρ : 0 < returnGapOneMass μ)
    (p K A : ℕ) (a : Fin A) (v : Fin p → Fin (K + 1)) :
    returnAgeHistoryMarginal μ p K A (some (a, v)) =
      returnGapOneMass μ *
        returnPalmHistorySurvival μ p K a.val v := by
  have hsplit := returnTailFiber_step μ p K a.val v
  have hbits :
      returnAgeHistoryMarginal μ p K A (some (a, v)) =
        returnAgeHistoryJoint μ p K A (some (a, v), false) +
          returnAgeHistoryJoint μ p K A (some (a, v), true) := by
    unfold returnAgeHistoryMarginal
    rw [Fintype.sum_bool]
    ring
  calc
    returnAgeHistoryMarginal μ p K A (some (a, v)) =
        returnAgeHistoryJoint μ p K A (some (a, v), false) +
          returnAgeHistoryJoint μ p K A (some (a, v), true) := hbits
    _ = (∑' d : ReturnGapTuple p,
        if returnGapCapTuple K d = v then
          returnGapRightTailMass μ d (a.val + 1) else 0) +
        (∑' d : ReturnGapTuple p,
          if returnGapCapTuple K d = v then
            returnGapMass μ (Fin.snoc d a.val) else 0) := rfl
    _ = (∑' d : ReturnGapTuple p,
        if returnGapCapTuple K d = v then
          returnGapRightTailMass μ d a.val else 0) := by
        rw [add_comm]
        exact hsplit.symm
    _ = returnGapOneMass μ *
          returnPalmHistorySurvival μ p K a.val v := by
        unfold returnPalmHistorySurvival
        field_simp [ne_of_gt hρ]

/-- The exact next-gap cylinder gives rho times the Palm hit mass.
Kamae (1973), Lemma 4.2, (4.20)–(4.26). -/
theorem returnAgeHistoryJoint_some_true
    (μ : BlockFamily Bool) (hρ : 0 < returnGapOneMass μ)
    (p K A : ℕ) (a : Fin A) (v : Fin p → Fin (K + 1)) :
    returnAgeHistoryJoint μ p K A (some (a, v), true) =
      returnGapOneMass μ * returnPalmHistoryHit μ p K a.val v := by
  change
    (∑' d : ReturnGapTuple p,
      if returnGapCapTuple K d = v then
        returnGapMass μ (Fin.snoc d a.val) else 0) =
    returnGapOneMass μ *
      ((∑' d : ReturnGapTuple p,
        if returnGapCapTuple K d = v then
          returnGapMass μ (Fin.snoc d a.val) else 0) /
        returnGapOneMass μ)
  field_simp [ne_of_gt hρ]

/-- The complement of an exact next-gap hit is rho times Palm survival
minus Palm hit. Kamae (1973), Lemma 4.2, (4.20)–(4.26). -/
theorem returnAgeHistoryJoint_some_false
    (μ : BlockFamily Bool) (hρ : 0 < returnGapOneMass μ)
    (p K A : ℕ) (a : Fin A) (v : Fin p → Fin (K + 1)) :
    returnAgeHistoryJoint μ p K A (some (a, v), false) =
      returnGapOneMass μ *
        (returnPalmHistorySurvival μ p K a.val v -
         returnPalmHistoryHit μ p K a.val v) := by
  have hm := returnAgeHistoryMarginal_some μ hρ p K A a v
  have ht := returnAgeHistoryJoint_some_true μ hρ p K A a v
  have hfalse :
      returnAgeHistoryJoint μ p K A (some (a, v), false) =
        returnGapOneMass μ * returnPalmHistorySurvival μ p K a.val v -
          returnAgeHistoryJoint μ p K A (some (a, v), true) := by
    unfold returnAgeHistoryMarginal at hm
    rw [Fintype.sum_bool] at hm
    linarith
  rw [hfalse, ht]
  ring

/-- Palm survival obeys the discrete survival-hit recursion.
Kamae (1973), Lemma 4.2, (4.20)–(4.26). -/
theorem returnPalmHistorySurvival_step
    (μ : BlockFamily Bool) (_hρ : 0 < returnGapOneMass μ)
    (p K a : ℕ) (v : Fin p → Fin (K + 1)) :
    returnPalmHistorySurvival μ p K (a + 1) v =
      returnPalmHistorySurvival μ p K a v -
        returnPalmHistoryHit μ p K a v := by
  have hsplit := returnTailFiber_step μ p K a v
  have hsub :
      (∑' d : ReturnGapTuple p,
        if returnGapCapTuple K d = v then
          returnGapRightTailMass μ d (a + 1) else 0) =
      (∑' d : ReturnGapTuple p,
        if returnGapCapTuple K d = v then
          returnGapRightTailMass μ d a else 0) -
      (∑' d : ReturnGapTuple p,
        if returnGapCapTuple K d = v then
          returnGapMass μ (Fin.snoc d a) else 0) := by
    linarith
  unfold returnPalmHistorySurvival returnPalmHistoryHit
  rw [hsub, sub_div]

/-- Partition a summable nonnegative family by a finite-valued map.
The cap fibers of Kamae (1973), Lemma 4.2, form such a partition. -/
private theorem returnAgeHistory_finite_partition
    {α β : Type*} [Fintype β] [DecidableEq β]
    (f : α → ℝ) (hf : Summable f) (hf0 : ∀ x, 0 ≤ f x)
    (cap : α → β) :
    (∑ v : β, ∑' x : α, if cap x = v then f x else 0) =
      ∑' x : α, f x := by
  classical
  have hs (v : β) :
      Summable (fun x : α => if cap x = v then f x else 0) := by
    refine Summable.of_nonneg_of_le ?_ ?_ hf
    · intro x
      by_cases hx : cap x = v
      · simp only [if_pos hx]
        exact hf0 x
      · simp only [if_neg hx]
        exact le_rfl
    · intro x
      by_cases hx : cap x = v
      · simp only [if_pos hx]
        exact le_rfl
      · simp only [if_neg hx]
        exact hf0 x
  calc
    (∑ v : β, ∑' x : α, if cap x = v then f x else 0) =
        ∑' x : α, ∑ v : β, if cap x = v then f x else 0 :=
      (Summable.tsum_finsetSum (fun v _ => hs v)).symm
    _ = ∑' x : α, f x := by
      apply tsum_congr
      intro x
      simp

private theorem returnAgeHistory_sum_history_false
    (μ : BlockFamily Bool) (p K A : ℕ) (a : Fin A) :
    (∑ v : Fin p → Fin (K + 1),
      returnAgeHistoryJoint μ p K A (some (a, v), false)) =
      ∑' d : ReturnGapTuple p,
        returnGapRightTailMass μ d (a.val + 1) := by
  classical
  change
    (∑ v : Fin p → Fin (K + 1),
      ∑' d : ReturnGapTuple p,
        if returnGapCapTuple K d = v then
          returnGapRightTailMass μ d (a.val + 1) else 0) =
      ∑' d : ReturnGapTuple p, returnGapRightTailMass μ d (a.val + 1)
  exact returnAgeHistory_finite_partition
    (fun d : ReturnGapTuple p => returnGapRightTailMass μ d (a.val + 1))
    (returnGapRightTail_history_summable μ p (a.val + 1))
    (fun d => (returnGapRightTail_le μ d (a.val + 1)).1)
    (returnGapCapTuple K)

private theorem returnAgeHistory_sum_history_true
    (μ : BlockFamily Bool) (p K A : ℕ) (a : Fin A) :
    (∑ v : Fin p → Fin (K + 1),
      returnAgeHistoryJoint μ p K A (some (a, v), true)) =
      ∑' d : ReturnGapTuple p,
        returnGapMass μ (Fin.snoc d a.val) := by
  classical
  change
    (∑ v : Fin p → Fin (K + 1),
      ∑' d : ReturnGapTuple p,
        if returnGapCapTuple K d = v then
          returnGapMass μ (Fin.snoc d a.val) else 0) =
      ∑' d : ReturnGapTuple p, returnGapMass μ (Fin.snoc d a.val)
  exact returnAgeHistory_finite_partition
    (fun d : ReturnGapTuple p => returnGapMass μ (Fin.snoc d a.val))
    (returnGapMass_snoc_history_summable μ p a.val)
    (fun d => returnGapMass_nonneg μ (Fin.snoc d a.val))
    (returnGapCapTuple K)

/-- The backward history resolution leaves the two-one cylinder, or
equivalently a difference of right-tail cylinders (Kamae (1973), (4.20)). -/
private theorem returnAgeHistory_hit_history
    (μ : BlockFamily Bool) (p r : ℕ) :
    (∑' d : ReturnGapTuple p, returnGapMass μ (Fin.snoc d r)) =
      returnOneThenZerosMass μ r - returnOneThenZerosMass μ (r + 1) := by
  have hs := returnGapRightTail_history_summable μ p r
  have ht := returnGapRightTail_history_summable μ p (r + 1)
  calc
    (∑' d : ReturnGapTuple p, returnGapMass μ (Fin.snoc d r)) =
        ∑' d : ReturnGapTuple p,
          (returnGapRightTailMass μ d r -
            returnGapRightTailMass μ d (r + 1)) := by
      apply tsum_congr
      intro d
      have hstep := returnGapRightTail_step μ d r
      linarith
    _ = (∑' d : ReturnGapTuple p, returnGapRightTailMass μ d r) -
          (∑' d : ReturnGapTuple p, returnGapRightTailMass μ d (r + 1)) :=
      hs.tsum_sub ht
    _ = returnOneThenZerosMass μ r -
          returnOneThenZerosMass μ (r + 1) := by
      rw [returnGapRightTail_history_tsum μ p r,
        returnGapRightTail_history_tsum μ p (r + 1)]

private theorem returnAgeHistory_sum_option
    (μ : BlockFamily Bool) (p K A : ℕ) (b : Bool) :
    (∑ q : ReturnAgeAtom p K A,
      returnAgeHistoryJoint μ p K A (q, b)) =
      returnAgeHistoryJoint μ p K A (none, b) +
        ∑ a : Fin A, ∑ v : Fin p → Fin (K + 1),
          returnAgeHistoryJoint μ p K A (some (a, v), b) := by
  classical
  rw [Fintype.sum_option]
  rw [Fintype.sum_prod_type]

private theorem returnAgeHistory_telescope
    (f : ℕ → ℝ) (k A : ℕ) :
    (∑ r ∈ Finset.range A, (f (r + k) - f (r + k + 1))) =
      f k - f (A + k) := by
  induction A with
  | zero =>
      simp
  | succ A ih =>
      rw [Finset.sum_range_succ, ih]
      have hindex : (A + 1) + k = A + k + 1 := by omega
      rw [hindex]
      ring

private theorem returnOneThenZeros_zero
    (μ : BlockFamily Bool) :
    returnOneThenZerosMass μ 0 = μ.law 1 (fun _ => true) := by
  change μ.law 1 (fun i : Fin 1 => decide (i.val = 0)) =
    μ.law 1 (fun _ : Fin 1 => true)
  apply congrArg (μ.law 1)
  funext i
  simp

private def returnAgeHistoryBoolEquiv :
    Bool ≃ (Fin 1 → Bool) where
  toFun b := fun _ => b
  invFun w := w 0
  left_inv b := rfl
  right_inv w := by
    funext i
    have hi : i = (0 : Fin 1) := Subsingleton.elim i 0
    subst i
    rfl

private theorem returnAgeHistory_one_site_total
    (μ : BlockFamily Bool) :
    (∑ b : Bool, μ.law 1 (fun _ => b)) = 1 := by
  classical
  calc
    (∑ b : Bool, μ.law 1 (fun _ => b)) =
        ∑ w : Fin 1 → Bool, μ.law 1 w := by
      exact Fintype.sum_equiv returnAgeHistoryBoolEquiv _ _ (fun _ => rfl)
    _ = 1 := μ.normalized 1

/-- The current bit of the age/history table has exactly the given
one-site law, without assuming positive one density.
Kamae (1973), Lemma 4.2, equations (4.14), (4.20)–(4.23). -/
theorem returnAgeHistoryJoint_bit_marginal
    (μ : BlockFamily Bool) (p K A : ℕ) (b : Bool) :
    (∑ q : ReturnAgeAtom p K A,
      returnAgeHistoryJoint μ p K A (q, b)) =
      μ.law 1 (fun _ => b) := by
  classical
  cases b with
  | false =>
      calc
        (∑ q : ReturnAgeAtom p K A,
            returnAgeHistoryJoint μ p K A (q, false)) =
            returnAllZeroMass μ (A + 1) +
              ∑ a : Fin A, ∑ v : Fin p → Fin (K + 1),
                returnAgeHistoryJoint μ p K A (some (a, v), false) := by
          rw [returnAgeHistory_sum_option]
          rfl
        _ = returnAllZeroMass μ (A + 1) +
              ∑ a : Fin A, returnOneThenZerosMass μ (a.val + 1) := by
          apply congrArg (fun x : ℝ => returnAllZeroMass μ (A + 1) + x)
          apply Finset.sum_congr rfl
          intro a _
          calc
            (∑ v : Fin p → Fin (K + 1),
                returnAgeHistoryJoint μ p K A (some (a, v), false)) =
                ∑' d : ReturnGapTuple p,
                  returnGapRightTailMass μ d (a.val + 1) :=
              returnAgeHistory_sum_history_false μ p K A a
            _ = returnOneThenZerosMass μ (a.val + 1) :=
              returnGapRightTail_history_tsum μ p (a.val + 1)
        _ = returnAllZeroMass μ (A + 1) +
              ∑ r ∈ Finset.range A, returnOneThenZerosMass μ (r + 1) := by
          rw [Finset.sum_fin_eq_sum_range]
          congr 1
          exact Finset.sum_congr rfl (fun i hi => by
            rw [dif_pos (Finset.mem_range.mp hi)])
        _ = returnAllZeroMass μ (A + 1) +
              ∑ r ∈ Finset.range A,
                (returnAllZeroMass μ (r + 1) -
                  returnAllZeroMass μ (r + 2)) := by
          apply congrArg (fun x : ℝ => returnAllZeroMass μ (A + 1) + x)
          apply Finset.sum_congr rfl
          intro r _
          simp only [returnOneThenZeros_eq_sub, Nat.add_assoc, Nat.reduceAdd]
        _ = returnAllZeroMass μ 1 := by
          have htel :
              (∑ r ∈ Finset.range A,
                (returnAllZeroMass μ (r + 1) -
                  returnAllZeroMass μ (r + 2))) =
                returnAllZeroMass μ 1 - returnAllZeroMass μ (A + 1) := by
            simpa only [Nat.add_assoc, Nat.reduceAdd] using
              (returnAgeHistory_telescope (returnAllZeroMass μ) 1 A)
          rw [htel]
          ring
        _ = μ.law 1 (fun _ => false) := rfl
  | true =>
      calc
        (∑ q : ReturnAgeAtom p K A,
            returnAgeHistoryJoint μ p K A (q, true)) =
            returnZerosThenOneMass μ A +
              ∑ a : Fin A, ∑ v : Fin p → Fin (K + 1),
                returnAgeHistoryJoint μ p K A (some (a, v), true) := by
          rw [returnAgeHistory_sum_option]
          rfl
        _ = returnZerosThenOneMass μ A +
              ∑ a : Fin A,
                (returnOneThenZerosMass μ a.val -
                  returnOneThenZerosMass μ (a.val + 1)) := by
          apply congrArg (fun x : ℝ => returnZerosThenOneMass μ A + x)
          apply Finset.sum_congr rfl
          intro a _
          calc
            (∑ v : Fin p → Fin (K + 1),
                returnAgeHistoryJoint μ p K A (some (a, v), true)) =
                ∑' d : ReturnGapTuple p,
                  returnGapMass μ (Fin.snoc d a.val) :=
              returnAgeHistory_sum_history_true μ p K A a
            _ = returnOneThenZerosMass μ a.val -
                  returnOneThenZerosMass μ (a.val + 1) :=
              returnAgeHistory_hit_history μ p a.val
        _ = returnZerosThenOneMass μ A +
              ∑ r ∈ Finset.range A,
                (returnOneThenZerosMass μ r -
                  returnOneThenZerosMass μ (r + 1)) := by
          rw [Finset.sum_fin_eq_sum_range]
          congr 1
          exact Finset.sum_congr rfl (fun i hi => by
            rw [dif_pos (Finset.mem_range.mp hi)])
        _ = returnZerosThenOneMass μ A +
              (returnOneThenZerosMass μ 0 -
                returnOneThenZerosMass μ A) := by
          have htel :
              (∑ r ∈ Finset.range A,
                (returnOneThenZerosMass μ r -
                  returnOneThenZerosMass μ (r + 1))) =
                returnOneThenZerosMass μ 0 -
                  returnOneThenZerosMass μ A := by
            simpa only [Nat.add_zero] using
              (returnAgeHistory_telescope (returnOneThenZerosMass μ) 0 A)
          rw [htel]
        _ = μ.law 1 (fun _ => true) := by
          have hsame :
              returnZerosThenOneMass μ A =
                returnOneThenZerosMass μ A := by
            rw [returnZerosThenOne_eq_sub, returnOneThenZeros_eq_sub]
          rw [hsame, returnOneThenZeros_zero]
          ring

/-- The age/history atom and the current bit form a probability table,
including the star atom that carries the all-zero component.
Kamae (1973), Lemma 4.2, equations (4.14), (4.20)–(4.26). -/
theorem returnAgeHistoryJoint_normalized
    (μ : BlockFamily Bool) (p K A : ℕ) :
    (∑ qb : ReturnAgeAtom p K A × Bool,
      returnAgeHistoryJoint μ p K A qb) = 1 := by
  classical
  calc
    (∑ qb : ReturnAgeAtom p K A × Bool,
        returnAgeHistoryJoint μ p K A qb) =
        ∑ b : Bool, ∑ q : ReturnAgeAtom p K A,
          returnAgeHistoryJoint μ p K A (q, b) := by
      rw [Fintype.sum_prod_type, Finset.sum_comm]
    _ = ∑ b : Bool, μ.law 1 (fun _ => b) := by
      apply Finset.sum_congr rfl
      intro b _
      exact returnAgeHistoryJoint_bit_marginal μ p K A b
    _ = 1 := returnAgeHistory_one_site_total μ

/-- Reindex a summable completed-return family by its initial history
and final exact gap; Kamae (1973), Lemma 4.2. -/
private theorem returnAgeHistory_snoc_tsum
    {p : ℕ} (f : ReturnGapTuple (p + 1) → ℝ)
    (hf : Summable f) :
    (∑' t : ReturnGapTuple (p + 1), f t) =
      ∑' d : ReturnGapTuple p, ∑' r : ℕ, f (Fin.snoc d r) := by
  let e : (ReturnGapTuple p × ℕ) ≃ ReturnGapTuple (p + 1) :=
    (Equiv.prodComm _ _).trans
      (Fin.snocEquiv (fun _ : Fin (p + 1) => ℕ))
  have he : Summable (fun z : ReturnGapTuple p × ℕ => f (e z)) :=
    hf.comp_injective e.injective
  calc
    (∑' t : ReturnGapTuple (p + 1), f t) =
        ∑' z : ReturnGapTuple p × ℕ, f (e z) :=
      (e.tsum_eq f).symm
    _ = ∑' d : ReturnGapTuple p, ∑' r : ℕ, f (Fin.snoc d r) := by
      rw [he.tsum_prod]
      apply tsum_congr
      intro d
      apply tsum_congr
      intro r
      have h : e (d, r) = Fin.snoc d r := rfl
      rw [h]

/-- The unbounded final-gap suffix from excess a onward has precisely
the mass of a right-zero-tail cylinder (Kamae (1973), (4.20)). -/
private theorem returnAgeHistory_tail_filter
    (μ : BlockFamily Bool) {p : ℕ}
    (d : ReturnGapTuple p) (a : ℕ) :
    (∑' r : ℕ,
      if a ≤ r then returnGapMass μ (Fin.snoc d r) else 0) =
        returnGapRightTailMass μ d a := by
  have hs :
      Summable (fun r : ℕ =>
        if a ≤ r then returnGapMass μ (Fin.snoc d r) else 0) := by
    refine Summable.of_nonneg_of_le ?_ ?_ (returnGap_forward_summable μ d)
    · intro r
      by_cases hr : a ≤ r
      · simp only [if_pos hr]
        exact returnGapMass_nonneg μ (Fin.snoc d r)
      · simp only [if_neg hr]
        exact le_rfl
    · intro r
      by_cases hr : a ≤ r
      · simp only [if_pos hr]
        exact le_rfl
      · simp only [if_neg hr]
        exact returnGapMass_nonneg μ (Fin.snoc d r)
  have hshift :
      (∑' r : ℕ, returnGapMass μ (Fin.snoc d (r + a))) =
        returnGapRightTailMass μ d a := by
    have hpart := (returnGap_forward_summable μ d).sum_add_tsum_nat_add a
    have htotal := returnGap_forward_tsum μ d
    have hfinite := returnGap_forward_finite μ d a
    linarith
  have hhead :
      (∑ r ∈ Finset.range a,
        if a ≤ r then returnGapMass μ (Fin.snoc d r) else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro r hr
    have hn : ¬ a ≤ r := by
      have hlt := Finset.mem_range.mp hr
      omega
    simp only [if_neg hn]
  have htail :
      (∑' r : ℕ,
        if a ≤ r + a then returnGapMass μ (Fin.snoc d (r + a)) else 0) =
      ∑' r : ℕ, returnGapMass μ (Fin.snoc d (r + a)) := by
    apply tsum_congr
    intro r
    have hr : a ≤ r + a := by omega
    simp only [if_pos hr]
  have hpart := hs.sum_add_tsum_nat_add a
  rw [hhead, htail, zero_add] at hpart
  exact hpart.symm.trans hshift

private theorem returnAgeHistory_cap_prefix
    {p K D : ℕ} (hKD : K ≤ D)
    (d : ReturnGapTuple p) (r : ℕ) (i : Fin p) :
    returnRecapLetter K
        ((returnGapCapTuple D (Fin.snoc d r)) i.castSucc) =
      (returnGapCapTuple K d) i := by
  simpa only [returnRecapBlock, returnGapCapTuple, Fin.snoc_castSucc] using
    congrFun (returnGapCapTuple_recap K D hKD d) i

private theorem returnAgeHistory_cap_survival_iff
    (p K a D : ℕ) (hKD : K ≤ D) (haD : a + 2 ≤ D)
    (d : ReturnGapTuple p) (r : ℕ)
    (v : Fin p → Fin (K + 1)) :
    ((∀ i : Fin p,
        returnRecapLetter K
          ((returnGapCapTuple D (Fin.snoc d r)) i.castSucc) = v i) ∧
      a + 1 ≤ ((returnGapCapTuple D (Fin.snoc d r)) (Fin.last p)).val) ↔
      returnGapCapTuple K d = v ∧ a ≤ r := by
  have hlast :
      (a + 1 ≤
        ((returnGapCapTuple D (Fin.snoc d r)) (Fin.last p)).val) ↔
        a ≤ r := by
    have hc : ((returnGapCapTuple D (Fin.snoc d r)) (Fin.last p)).val =
        min (r + 1) D := by
      simp [returnGapCapTuple]
    rw [hc]
    omega
  constructor
  · rintro ⟨hv, hr⟩
    refine ⟨?_, hlast.mp hr⟩
    funext i
    exact (returnAgeHistory_cap_prefix hKD d r i).symm.trans (hv i)
  · rintro ⟨hv, hr⟩
    constructor
    · intro i
      exact (returnAgeHistory_cap_prefix hKD d r i).trans (congrFun hv i)
    · exact hlast.mpr hr

private theorem returnAgeHistory_cap_hit_iff
    (p K a D : ℕ) (hKD : K ≤ D) (haD : a + 2 ≤ D)
    (d : ReturnGapTuple p) (r : ℕ)
    (v : Fin p → Fin (K + 1)) :
    ((∀ i : Fin p,
        returnRecapLetter K
          ((returnGapCapTuple D (Fin.snoc d r)) i.castSucc) = v i) ∧
      ((returnGapCapTuple D (Fin.snoc d r)) (Fin.last p)).val = a + 1) ↔
      returnGapCapTuple K d = v ∧ r = a := by
  have hlast :
      (((returnGapCapTuple D (Fin.snoc d r)) (Fin.last p)).val =
        a + 1) ↔ r = a := by
    have hc : ((returnGapCapTuple D (Fin.snoc d r)) (Fin.last p)).val =
        min (r + 1) D := by
      simp [returnGapCapTuple]
    rw [hc]
    omega
  constructor
  · rintro ⟨hv, hr⟩
    refine ⟨?_, hlast.mp hr⟩
    funext i
    exact (returnAgeHistory_cap_prefix hKD d r i).symm.trans (hv i)
  · rintro ⟨hv, hr⟩
    constructor
    · intro i
      exact (returnAgeHistory_cap_prefix hKD d r i).trans (congrFun hv i)
    · exact hlast.mpr hr

/-- An event on the finite capped tuple can be evaluated by resolving
its final exact gap and summing the predecessor histories.
Kamae (1973), Lemma 4.2, (4.20)–(4.24). -/
private theorem returnAgeHistory_cap_event_tsum
    (μ : BlockFamily Bool) (hρ : 0 < returnGapOneMass μ)
    (p K D : ℕ) (v : Fin p → Fin (K + 1))
    (P : (Fin (p + 1) → Fin (D + 1)) → Prop)
    (R : ℕ → Prop) [DecidablePred P] [DecidablePred R]
    (hP : ∀ (d : ReturnGapTuple p) (r : ℕ),
      P (returnGapCapTuple D (Fin.snoc d r)) ↔
        returnGapCapTuple K d = v ∧ R r) :
    (∑' t : ReturnGapTuple (p + 1),
      (if P (returnGapCapTuple D t) then (1 : ℝ) else 0) *
        returnGapProbability μ t) =
      (∑' d : ReturnGapTuple p,
        if returnGapCapTuple K d = v then
          (∑' r : ℕ,
            if R r then returnGapMass μ (Fin.snoc d r) else 0)
        else 0) / returnGapOneMass μ := by
  classical
  have hs :
      Summable (fun t : ReturnGapTuple (p + 1) =>
        (if P (returnGapCapTuple D t) then (1 : ℝ) else 0) *
          returnGapProbability μ t) :=
    inducedCappedLaw_comp_summable μ hρ D (p + 1)
      (fun w => if P w then (1 : ℝ) else 0)
  calc
    (∑' t : ReturnGapTuple (p + 1),
        (if P (returnGapCapTuple D t) then (1 : ℝ) else 0) *
          returnGapProbability μ t) =
        ∑' d : ReturnGapTuple p, ∑' r : ℕ,
          (if P (returnGapCapTuple D (Fin.snoc d r)) then (1 : ℝ) else 0) *
            returnGapProbability μ (Fin.snoc d r) :=
      returnAgeHistory_snoc_tsum _ hs
    _ = ∑' d : ReturnGapTuple p, ∑' r : ℕ,
          if returnGapCapTuple K d = v ∧ R r then
            returnGapProbability μ (Fin.snoc d r) else 0 := by
      apply tsum_congr
      intro d
      apply tsum_congr
      intro r
      by_cases h : returnGapCapTuple K d = v ∧ R r
      · have ht : P (returnGapCapTuple D (Fin.snoc d r)) :=
          (hP d r).mpr h
        simp only [if_pos ht, one_mul, if_pos h]
      · have ht : ¬ P (returnGapCapTuple D (Fin.snoc d r)) := by
          intro hp
          exact h ((hP d r).mp hp)
        simp only [if_neg ht, zero_mul, if_neg h]
    _ = ∑' d : ReturnGapTuple p,
          if returnGapCapTuple K d = v then
            (∑' r : ℕ,
              if R r then returnGapProbability μ (Fin.snoc d r) else 0)
          else 0 := by
      apply tsum_congr
      intro d
      by_cases hd : returnGapCapTuple K d = v <;> simp [hd]
    _ = ∑' d : ReturnGapTuple p,
          (if returnGapCapTuple K d = v then
            (∑' r : ℕ,
              if R r then returnGapMass μ (Fin.snoc d r) else 0)
          else 0) / returnGapOneMass μ := by
      apply tsum_congr
      intro d
      by_cases hd : returnGapCapTuple K d = v
      · simp only [if_pos hd]
        calc
          (∑' r : ℕ,
              if R r then returnGapProbability μ (Fin.snoc d r) else 0) =
              ∑' r : ℕ,
                (if R r then returnGapMass μ (Fin.snoc d r) else 0) /
                  returnGapOneMass μ := by
            apply tsum_congr
            intro r
            by_cases hr : R r
            · simp only [if_pos hr, returnGapProbability]
            · simp only [if_neg hr, zero_div]
          _ = (∑' r : ℕ,
                if R r then returnGapMass μ (Fin.snoc d r) else 0) /
                  returnGapOneMass μ :=
            tsum_div_const
      · simp only [if_neg hd, zero_div]
    _ = (∑' d : ReturnGapTuple p,
          if returnGapCapTuple K d = v then
            (∑' r : ℕ,
              if R r then returnGapMass μ (Fin.snoc d r) else 0)
          else 0) / returnGapOneMass μ :=
      tsum_div_const

/-- Palm survival is a finite sum over the cap-D induced law when
D exceeds the queried gap threshold.
Kamae (1973), Lemma 4.2, (4.20)–(4.26). -/
theorem returnPalmHistorySurvival_finiteCap
    (μ : BlockFamily Bool) (hρ : 0 < returnGapOneMass μ)
    (p K a : ℕ) (v : Fin p → Fin (K + 1)) :
    returnPalmHistorySurvival μ p K a v =
      ∑ w : Fin (p + 1) → Fin (max K (a + 2) + 1),
        if (∀ i : Fin p,
              returnRecapLetter K (w i.castSucc) = v i) ∧
            a + 1 ≤ (w (Fin.last p)).val then
          (inducedCappedLaw μ (max K (a + 2)) hρ).law (p + 1) w
        else 0 := by
  classical
  let D := max K (a + 2)
  have hKD : K ≤ D := le_max_left _ _
  have haD : a + 2 ≤ D := le_max_right _ _
  let P : (Fin (p + 1) → Fin (D + 1)) → Prop :=
    fun w => (∀ i : Fin p, returnRecapLetter K (w i.castSucc) = v i) ∧
      a + 1 ≤ (w (Fin.last p)).val
  have hP : ∀ (d : ReturnGapTuple p) (r : ℕ),
      P (returnGapCapTuple D (Fin.snoc d r)) ↔
        returnGapCapTuple K d = v ∧ a ≤ r := by
    intro d r
    exact returnAgeHistory_cap_survival_iff p K a D hKD haD d r v
  have htail :
      (∑' d : ReturnGapTuple p,
        if returnGapCapTuple K d = v then
          (∑' r : ℕ,
            if a ≤ r then returnGapMass μ (Fin.snoc d r) else 0)
        else 0) =
      (∑' d : ReturnGapTuple p,
        if returnGapCapTuple K d = v then
          returnGapRightTailMass μ d a else 0) := by
    apply tsum_congr
    intro d
    by_cases hd : returnGapCapTuple K d = v
    · simp only [if_pos hd]
      exact returnAgeHistory_tail_filter μ d a
    · simp only [if_neg hd]
  change returnPalmHistorySurvival μ p K a v =
    ∑ w : Fin (p + 1) → Fin (D + 1),
      if P w then (inducedCappedLaw μ D hρ).law (p + 1) w else 0
  calc
    returnPalmHistorySurvival μ p K a v =
        (∑' d : ReturnGapTuple p,
          if returnGapCapTuple K d = v then
            (∑' r : ℕ,
              if a ≤ r then returnGapMass μ (Fin.snoc d r) else 0)
          else 0) / returnGapOneMass μ := by
      unfold returnPalmHistorySurvival
      rw [htail]
    _ = ∑' t : ReturnGapTuple (p + 1),
          (if P (returnGapCapTuple D t) then (1 : ℝ) else 0) *
            returnGapProbability μ t :=
      (returnAgeHistory_cap_event_tsum μ hρ p K D v P
        (fun r => a ≤ r) hP).symm
    _ = ∑ w : Fin (p + 1) → Fin (D + 1),
          (if P w then (1 : ℝ) else 0) *
            (inducedCappedLaw μ D hρ).law (p + 1) w :=
      inducedCappedLaw_tsum_comp μ hρ D (p + 1)
        (fun w => if P w then (1 : ℝ) else 0)
    _ = ∑ w : Fin (p + 1) → Fin (D + 1),
          if P w then (inducedCappedLaw μ D hρ).law (p + 1) w else 0 := by
      apply Finset.sum_congr rfl
      intro w _
      by_cases hw : P w
      · simp only [if_pos hw, one_mul]
      · simp only [if_neg hw, zero_mul]

/-- Palm hits are a finite sum over the cap-D induced law because
D > a+1 makes the exact return distinguishable from its capped tail.
Kamae (1973), Lemma 4.2, (4.20)–(4.26). -/
theorem returnPalmHistoryHit_finiteCap
    (μ : BlockFamily Bool) (hρ : 0 < returnGapOneMass μ)
    (p K a : ℕ) (v : Fin p → Fin (K + 1)) :
    returnPalmHistoryHit μ p K a v =
      ∑ w : Fin (p + 1) → Fin (max K (a + 2) + 1),
        if (∀ i : Fin p,
              returnRecapLetter K (w i.castSucc) = v i) ∧
            (w (Fin.last p)).val = a + 1 then
          (inducedCappedLaw μ (max K (a + 2)) hρ).law (p + 1) w
        else 0 := by
  classical
  let D := max K (a + 2)
  have hKD : K ≤ D := le_max_left _ _
  have haD : a + 2 ≤ D := le_max_right _ _
  let P : (Fin (p + 1) → Fin (D + 1)) → Prop :=
    fun w => (∀ i : Fin p, returnRecapLetter K (w i.castSucc) = v i) ∧
      (w (Fin.last p)).val = a + 1
  have hP : ∀ (d : ReturnGapTuple p) (r : ℕ),
      P (returnGapCapTuple D (Fin.snoc d r)) ↔
        returnGapCapTuple K d = v ∧ r = a := by
    intro d r
    exact returnAgeHistory_cap_hit_iff p K a D hKD haD d r v
  have hsingle (d : ReturnGapTuple p) :
      (∑' r : ℕ,
        if r = a then returnGapMass μ (Fin.snoc d r) else 0) =
      returnGapMass μ (Fin.snoc d a) := by
    rw [tsum_eq_single a (fun r hr => by simp [hr])]
    simp
  have hhit :
      (∑' d : ReturnGapTuple p,
        if returnGapCapTuple K d = v then
          (∑' r : ℕ,
            if r = a then returnGapMass μ (Fin.snoc d r) else 0)
        else 0) =
      (∑' d : ReturnGapTuple p,
        if returnGapCapTuple K d = v then
          returnGapMass μ (Fin.snoc d a) else 0) := by
    apply tsum_congr
    intro d
    by_cases hd : returnGapCapTuple K d = v
    · simp only [if_pos hd]
      exact hsingle d
    · simp only [if_neg hd]
  change returnPalmHistoryHit μ p K a v =
    ∑ w : Fin (p + 1) → Fin (D + 1),
      if P w then (inducedCappedLaw μ D hρ).law (p + 1) w else 0
  calc
    returnPalmHistoryHit μ p K a v =
        (∑' d : ReturnGapTuple p,
          if returnGapCapTuple K d = v then
            (∑' r : ℕ,
              if r = a then returnGapMass μ (Fin.snoc d r) else 0)
          else 0) / returnGapOneMass μ := by
      unfold returnPalmHistoryHit
      rw [hhit]
    _ = ∑' t : ReturnGapTuple (p + 1),
          (if P (returnGapCapTuple D t) then (1 : ℝ) else 0) *
            returnGapProbability μ t :=
      (returnAgeHistory_cap_event_tsum μ hρ p K D v P
        (fun r => r = a) hP).symm
    _ = ∑ w : Fin (p + 1) → Fin (D + 1),
          (if P w then (1 : ℝ) else 0) *
            (inducedCappedLaw μ D hρ).law (p + 1) w :=
      inducedCappedLaw_tsum_comp μ hρ D (p + 1)
        (fun w => if P w then (1 : ℝ) else 0)
    _ = ∑ w : Fin (p + 1) → Fin (D + 1),
          if P w then (inducedCappedLaw μ D hρ).law (p + 1) w else 0 := by
      apply Finset.sum_congr rfl
      intro w _
      by_cases hw : P w
      · simp only [if_pos hw, one_mul]
      · simp only [if_neg hw, zero_mul]

end Agafonov.Kamae1973

#print axioms Agafonov.Kamae1973.returnAgeHistoryFiber_summable
#print axioms Agafonov.Kamae1973.returnAgeHistoryJoint_nonneg
#print axioms Agafonov.Kamae1973.returnAgeHistoryJoint_star
#print axioms Agafonov.Kamae1973.returnAgeHistoryMarginal_some
#print axioms Agafonov.Kamae1973.returnAgeHistoryJoint_some_true
#print axioms Agafonov.Kamae1973.returnAgeHistoryJoint_some_false
#print axioms Agafonov.Kamae1973.returnPalmHistorySurvival_step
#print axioms Agafonov.Kamae1973.returnAgeHistoryJoint_normalized
#print axioms Agafonov.Kamae1973.returnAgeHistoryJoint_bit_marginal
#print axioms Agafonov.Kamae1973.returnPalmHistorySurvival_finiteCap
#print axioms Agafonov.Kamae1973.returnPalmHistoryHit_finiteCap
