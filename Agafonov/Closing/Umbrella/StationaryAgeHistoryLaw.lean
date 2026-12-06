module
public import Agafonov.Kamae1973.InducedCappedLaw
public import Agafonov.Kamae1973.InducedCapRefinement
public import Agafonov.Kamae1973.ReturnGapTails
public import Agafonov.Kamae1973.ReturnGapHistorySums
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
public import Mathlib.Topology.Algebra.InfiniteSum.NatInt
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic.Linarith
@[expose] public section

/-!
# The stationary age and return-history law

Kamae (1973), Lemma 4.2.
-/

namespace Agafonov.Kamae1973
open scoped BigOperators

/-- A recorded return age and gap history, with a missing-return atom.
Kamae (1973), Lemma 4.2. -/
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
        · simp only [h, ite_eq_left]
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
      · simp only [ite_eq_left hx]
        exact hf0 x
      · simp only [ite_eq_right hx]
        exact le_rfl
    · intro x
      by_cases hx : cap x = v
      · simp only [ite_eq_left hx]
        exact le_rfl
      · simp only [ite_eq_right hx]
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
            rw [dite_eq_left (Finset.mem_range.mp hi)])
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
            rw [dite_eq_left (Finset.mem_range.mp hi)])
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

end Agafonov.Kamae1973
