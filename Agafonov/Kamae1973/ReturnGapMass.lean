import Agafonov.Kamae1973.ReturnGapTails
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Algebra.InfiniteSum.Constructions
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Mathlib.Tactic.Linarith

/-!
# Summation of completed return-word cylinders

Both cylinder resolutions of Kamae (1973), Lemma 4.2,
(4.20)–(4.23), give a summable probability family of
completed return histories. The proof treats forward and
backward returns separately, without imposing ergodicity.
-/

namespace Agafonov.Kamae1973

open Filter Topology
open scoped BigOperators

/-- The stationary mass of a binary cylinder represented by a list. -/
private noncomputable def returnListLaw
    (μ : BlockFamily Bool) (w : List Bool) : ℝ :=
  μ.law w.length (fun i : Fin w.length => w[i.val])

private theorem returnListLaw_ofFn
    (μ : BlockFamily Bool) {n : ℕ} (w : Fin n → Bool) :
    returnListLaw μ (List.ofFn w) = μ.law n w := by
  have key : ∀ (k : ℕ) (h : k = n) (u : Fin k → Bool),
      (∀ i : Fin k, u i = w (Fin.cast h i)) → μ.law k u = μ.law n w := by
    rintro k rfl u hu
    congr 1
    funext i
    exact hu i
  exact key _ List.length_ofFn _ (fun i => by simp [Fin.cast])

private theorem returnOfFn_snoc (w : List Bool) (b : Bool) :
    List.ofFn
        (Fin.snoc (fun i : Fin w.length => w[i.val]) b) =
      w ++ [b] := by
  rw [List.ofFn_succ_last]
  simp only [Fin.snoc_castSucc, Fin.snoc_last]
  rw [List.ofFn_getElem]

private theorem returnOfFn_cons (w : List Bool) (b : Bool) :
    List.ofFn
        (Fin.cons b (fun i : Fin w.length => w[i.val])) =
      b :: w := by
  rw [List.ofFn_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]
  rw [List.ofFn_getElem]

private theorem returnListLaw_snoc
    (μ : BlockFamily Bool) (w : List Bool) (b : Bool) :
    returnListLaw μ (w ++ [b]) =
      μ.law (w.length + 1)
        (Fin.snoc (fun i : Fin w.length => w[i.val]) b) := by
  rw [← returnOfFn_snoc w b]
  exact returnListLaw_ofFn μ _

private theorem returnListLaw_cons
    (μ : BlockFamily Bool) (w : List Bool) (b : Bool) :
    returnListLaw μ (b :: w) =
      μ.law (w.length + 1)
        (Fin.cons b (fun i : Fin w.length => w[i.val])) := by
  rw [← returnOfFn_cons w b]
  exact returnListLaw_ofFn μ _

private theorem returnListLaw_append_resolution
    (μ : BlockFamily Bool) (w : List Bool) :
    (∑ b : Bool, returnListLaw μ (w ++ [b])) =
      returnListLaw μ w := by
  let v : Fin w.length → Bool := fun i => w[i.val]
  calc
    (∑ b : Bool, returnListLaw μ (w ++ [b])) =
        ∑ b : Bool, μ.law (w.length + 1) (Fin.snoc v b) := by
      apply Finset.sum_congr rfl
      intro b _
      exact returnListLaw_snoc μ w b
    _ = μ.law w.length v := μ.prefix_consistent w.length v
    _ = returnListLaw μ w := rfl

private theorem returnListLaw_prepend_resolution
    (μ : BlockFamily Bool) (w : List Bool) :
    (∑ b : Bool, returnListLaw μ (b :: w)) =
      returnListLaw μ w := by
  let v : Fin w.length → Bool := fun i => w[i.val]
  calc
    (∑ b : Bool, returnListLaw μ (b :: w)) =
        ∑ b : Bool, μ.law (w.length + 1) (Fin.cons b v) := by
      apply Finset.sum_congr rfl
      intro b _
      exact returnListLaw_cons μ w b
    _ = μ.law w.length v := μ.shift_invariant w.length v
    _ = returnListLaw μ w := rfl

private theorem returnGapMass_as_list
    (μ : BlockFamily Bool) {m : ℕ} (d : ReturnGapTuple m) :
    returnGapMass μ d =
      returnListLaw μ (List.ofFn (returnGapWord d)) :=
  (returnListLaw_ofFn μ (returnGapWord d)).symm

private theorem returnGapRightTailMass_as_list
    (μ : BlockFamily Bool) {m : ℕ}
    (d : ReturnGapTuple m) (R : ℕ) :
    returnGapRightTailMass μ d R =
      returnListLaw μ
        (List.ofFn (returnGapWord d) ++ List.replicate R false) := by
  calc
    returnGapRightTailMass μ d R =
        returnListLaw μ (List.ofFn (returnGapRightTailWord d R)) :=
      (returnListLaw_ofFn μ (returnGapRightTailWord d R)).symm
    _ = returnListLaw μ
        (List.ofFn (returnGapWord d) ++ List.replicate R false) := by
      rw [returnGapRightTailWord_list]

private theorem returnGapLeftTailMass_as_list
    (μ : BlockFamily Bool) {m : ℕ}
    (d : ReturnGapTuple m) (R : ℕ) :
    returnGapLeftTailMass μ d R =
      returnListLaw μ
        (List.replicate R false ++ List.ofFn (returnGapWord d)) := by
  calc
    returnGapLeftTailMass μ d R =
        returnListLaw μ (List.ofFn (returnGapLeftTailWord d R)) :=
      (returnListLaw_ofFn μ (returnGapLeftTailWord d R)).symm
    _ = returnListLaw μ
        (List.replicate R false ++ List.ofFn (returnGapWord d)) := by
      rw [returnGapLeftTailWord_list]

/-- A right zero-tail is partitioned by a return or another zero.
Kamae (1973), Lemma 4.2, (4.20). -/
theorem returnGapRightTail_step (μ : BlockFamily Bool)
    {m : ℕ} (d : ReturnGapTuple m) (R : ℕ) :
    returnGapRightTailMass μ d R =
      returnGapMass μ (Fin.snoc d R) +
        returnGapRightTailMass μ d (R + 1) := by
  let u := List.ofFn (returnGapWord d)
  let w := u ++ List.replicate R false
  have hsplit :
      returnListLaw μ w =
        returnListLaw μ (w ++ [true]) +
          returnListLaw μ (w ++ [false]) := by
    have h := returnListLaw_append_resolution μ w
    rw [Fintype.sum_bool] at h
    exact h.symm
  have hnew :
      returnGapMass μ (Fin.snoc d R) =
        returnListLaw μ (w ++ [true]) := by
    calc
      returnGapMass μ (Fin.snoc d R) =
          returnListLaw μ (List.ofFn (returnGapWord (Fin.snoc d R))) :=
        returnGapMass_as_list μ _
      _ = returnListLaw μ (w ++ [true]) := by
        rw [returnGapWord_snoc]
  have htail :
      returnGapRightTailMass μ d (R + 1) =
        returnListLaw μ (w ++ [false]) := by
    calc
      returnGapRightTailMass μ d (R + 1) =
          returnListLaw μ
            (u ++ List.replicate (R + 1) false) :=
        returnGapRightTailMass_as_list μ d (R + 1)
      _ = returnListLaw μ (w ++ [false]) := by
        rw [List.replicate_succ']
        simp only [w, List.append_assoc]
  calc
    returnGapRightTailMass μ d R = returnListLaw μ w :=
      returnGapRightTailMass_as_list μ d R
    _ = returnListLaw μ (w ++ [true]) +
          returnListLaw μ (w ++ [false]) := hsplit
    _ = returnGapMass μ (Fin.snoc d R) +
          returnGapRightTailMass μ d (R + 1) := by
      rw [hnew, htail]

/-- A left zero-tail is partitioned by a return or another zero.
Kamae (1973), Lemma 4.2, (4.20). -/
theorem returnGapLeftTail_step (μ : BlockFamily Bool)
    {m : ℕ} (d : ReturnGapTuple m) (R : ℕ) :
    returnGapLeftTailMass μ d R =
      returnGapMass μ (Fin.cons R d) +
        returnGapLeftTailMass μ d (R + 1) := by
  let u := List.ofFn (returnGapWord d)
  let w := List.replicate R false ++ u
  have hsplit :
      returnListLaw μ w =
        returnListLaw μ (true :: w) +
          returnListLaw μ (false :: w) := by
    have h := returnListLaw_prepend_resolution μ w
    rw [Fintype.sum_bool] at h
    exact h.symm
  have hnew :
      returnGapMass μ (Fin.cons R d) =
        returnListLaw μ (true :: w) := by
    calc
      returnGapMass μ (Fin.cons R d) =
          returnListLaw μ (List.ofFn (returnGapWord (Fin.cons R d))) :=
        returnGapMass_as_list μ _
      _ = returnListLaw μ (true :: w) := by
        rw [returnGapWord_cons]
        rfl
  have htail :
      returnGapLeftTailMass μ d (R + 1) =
        returnListLaw μ (false :: w) := by
    calc
      returnGapLeftTailMass μ d (R + 1) =
          returnListLaw μ
            (List.replicate (R + 1) false ++ u) :=
        returnGapLeftTailMass_as_list μ d (R + 1)
      _ = returnListLaw μ (false :: w) := by
        rw [List.replicate_succ]
        rfl
  calc
    returnGapLeftTailMass μ d R = returnListLaw μ w :=
      returnGapLeftTailMass_as_list μ d R
    _ = returnListLaw μ (true :: w) +
          returnListLaw μ (false :: w) := hsplit
    _ = returnGapMass μ (Fin.cons R d) +
          returnGapLeftTailMass μ d (R + 1) := by
      rw [hnew, htail]

/-- Finite right return telescoping, with its unresolved zero tail.
Kamae (1973), Lemma 4.2, (4.20). -/
theorem returnGap_forward_finite (μ : BlockFamily Bool)
    {m : ℕ} (d : ReturnGapTuple m) (R : ℕ) :
    returnGapMass μ d =
      (∑ r ∈ Finset.range R,
        returnGapMass μ (Fin.snoc d r)) +
      returnGapRightTailMass μ d R := by
  induction R with
  | zero =>
      have hzero :
          returnGapRightTailMass μ d 0 = returnGapMass μ d := by
        rw [returnGapRightTailMass_as_list, returnGapMass_as_list]
        simp
      simpa only [Finset.sum_range_zero, zero_add] using hzero.symm
  | succ R ih =>
      calc
        returnGapMass μ d =
            (∑ r ∈ Finset.range R,
              returnGapMass μ (Fin.snoc d r)) +
            returnGapRightTailMass μ d R := ih
        _ = (∑ r ∈ Finset.range R,
              returnGapMass μ (Fin.snoc d r)) +
            (returnGapMass μ (Fin.snoc d R) +
              returnGapRightTailMass μ d (R + 1)) := by
            rw [returnGapRightTail_step]
        _ = (∑ r ∈ Finset.range (R + 1),
              returnGapMass μ (Fin.snoc d r)) +
            returnGapRightTailMass μ d (R + 1) := by
            rw [Finset.sum_range_succ]
            ac_rfl

/-- Finite left return telescoping, with its unresolved zero tail.
Kamae (1973), Lemma 4.2, (4.20). -/
theorem returnGap_backward_finite (μ : BlockFamily Bool)
    {m : ℕ} (d : ReturnGapTuple m) (R : ℕ) :
    returnGapMass μ d =
      (∑ r ∈ Finset.range R,
        returnGapMass μ (Fin.cons r d)) +
      returnGapLeftTailMass μ d R := by
  induction R with
  | zero =>
      have hzero :
          returnGapLeftTailMass μ d 0 = returnGapMass μ d := by
        rw [returnGapLeftTailMass_as_list, returnGapMass_as_list]
        simp
      simpa only [Finset.sum_range_zero, zero_add] using hzero.symm
  | succ R ih =>
      calc
        returnGapMass μ d =
            (∑ r ∈ Finset.range R,
              returnGapMass μ (Fin.cons r d)) +
            returnGapLeftTailMass μ d R := ih
        _ = (∑ r ∈ Finset.range R,
              returnGapMass μ (Fin.cons r d)) +
            (returnGapMass μ (Fin.cons R d) +
              returnGapLeftTailMass μ d (R + 1)) := by
            rw [returnGapLeftTail_step]
        _ = (∑ r ∈ Finset.range (R + 1),
              returnGapMass μ (Fin.cons r d)) +
            returnGapLeftTailMass μ d (R + 1) := by
            rw [Finset.sum_range_succ]
            ac_rfl

/-- Bounded nonnegative partial sums make the right return series summable.
Kamae (1973), Lemma 4.2, (4.20). -/
theorem returnGap_forward_summable (μ : BlockFamily Bool)
    {m : ℕ} (d : ReturnGapTuple m) :
    Summable (fun r : ℕ =>
      returnGapMass μ (Fin.snoc d r)) := by
  apply summable_of_sum_range_le
    (fun r => returnGapMass_nonneg μ (Fin.snoc d r))
  intro R
  have hsum := returnGap_forward_finite μ d R
  have htail := (returnGapRightTail_le μ d R).1
  linarith

/-- Bounded nonnegative partial sums make the left return series summable.
Kamae (1973), Lemma 4.2, (4.20). -/
theorem returnGap_backward_summable (μ : BlockFamily Bool)
    {m : ℕ} (d : ReturnGapTuple m) :
    Summable (fun r : ℕ =>
      returnGapMass μ (Fin.cons r d)) := by
  apply summable_of_sum_range_le
    (fun r => returnGapMass_nonneg μ (Fin.cons r d))
  intro R
  have hsum := returnGap_backward_finite μ d R
  have htail := (returnGapLeftTail_le μ d R).1
  linarith

/-- All right return fibers sum to the original cylinder mass.
Kamae (1973), Lemma 4.2, (4.20)–(4.23). -/
theorem returnGap_forward_tsum (μ : BlockFamily Bool)
    {m : ℕ} (d : ReturnGapTuple m) :
    (∑' r : ℕ, returnGapMass μ (Fin.snoc d r)) =
      returnGapMass μ d := by
  have hpartial :
      (fun R : ℕ =>
        ∑ r ∈ Finset.range R, returnGapMass μ (Fin.snoc d r)) =
      (fun R : ℕ =>
        returnGapMass μ d - returnGapRightTailMass μ d R) := by
    funext R
    have h := returnGap_forward_finite μ d R
    linarith
  have hlim :
      Tendsto
        (fun R : ℕ =>
          ∑ r ∈ Finset.range R, returnGapMass μ (Fin.snoc d r))
        atTop (𝓝 (returnGapMass μ d)) := by
    rw [hpartial]
    simpa only [sub_zero] using
      (tendsto_const_nhds.sub
        (returnGapRightTail_tendsto_zero μ d))
  exact tendsto_nhds_unique
    (returnGap_forward_summable μ d).hasSum.tendsto_sum_nat hlim

/-- All left return fibers sum to the original cylinder mass.
Kamae (1973), Lemma 4.2, (4.20)–(4.23). -/
theorem returnGap_backward_tsum (μ : BlockFamily Bool)
    {m : ℕ} (d : ReturnGapTuple m) :
    (∑' r : ℕ, returnGapMass μ (Fin.cons r d)) =
      returnGapMass μ d := by
  have hpartial :
      (fun R : ℕ =>
        ∑ r ∈ Finset.range R, returnGapMass μ (Fin.cons r d)) =
      (fun R : ℕ =>
        returnGapMass μ d - returnGapLeftTailMass μ d R) := by
    funext R
    have h := returnGap_backward_finite μ d R
    linarith
  have hlim :
      Tendsto
        (fun R : ℕ =>
          ∑ r ∈ Finset.range R, returnGapMass μ (Fin.cons r d))
        atTop (𝓝 (returnGapMass μ d)) := by
    rw [hpartial]
    simpa only [sub_zero] using
      (tendsto_const_nhds.sub
        (returnGapLeftTail_tendsto_zero μ d))
  exact tendsto_nhds_unique
    (returnGap_backward_summable μ d).hasSum.tendsto_sum_nat hlim

/-- A length-(m+1) tuple is the previous tuple and its last excess. -/
private def returnGapSnocEquiv (m : ℕ) :
    (ReturnGapTuple m × ℕ) ≃ ReturnGapTuple (m + 1) :=
  (Equiv.prodComm _ _).trans
    (Fin.snocEquiv (fun _ : Fin (m + 1) => ℕ))

private theorem returnGapSnocEquiv_apply
    (m : ℕ) (d : ReturnGapTuple m) (r : ℕ) :
    returnGapSnocEquiv m (d, r) = Fin.snoc d r := by
  rfl

/-- All return-cylinder masses of a prescribed tuple length are summable;
simultaneous induction also computes the total mass. -/
private theorem returnGapMass_summable_and_total
    (μ : BlockFamily Bool) :
    ∀ m : ℕ,
      Summable (fun d : ReturnGapTuple m => returnGapMass μ d) ∧
      (∑' d : ReturnGapTuple m, returnGapMass μ d) =
        returnGapOneMass μ := by
  intro m
  induction m with
  | zero =>
      constructor
      · classical
        letI : Unique (ReturnGapTuple 0) :=
          { default := fun i => i.elim0
            uniq := by
              intro d
              funext i
              exact i.elim0 }
        exact Summable.of_finite
      · exact returnGapMass_empty μ
  | succ m ih =>
      let f : (ReturnGapTuple m × ℕ) → ℝ :=
        fun z => returnGapMass μ (Fin.snoc z.1 z.2)
      have hf0 : ∀ z, 0 ≤ f z :=
        fun z => returnGapMass_nonneg μ (Fin.snoc z.1 z.2)
      have hfiber :
          Summable (fun d : ReturnGapTuple m =>
            ∑' r : ℕ, f (d, r)) := by
        have heq :
            (fun d : ReturnGapTuple m => ∑' r : ℕ, f (d, r)) =
              (fun d : ReturnGapTuple m => returnGapMass μ d) := by
          funext d
          exact returnGap_forward_tsum μ d
        rw [heq]
        exact ih.1
      have hprod : Summable f :=
        (summable_prod_of_nonneg hf0).2
          ⟨(fun d => returnGap_forward_summable μ d), hfiber⟩
      have hnext :
          Summable (fun d : ReturnGapTuple (m + 1) =>
            returnGapMass μ d) := by
        apply ((returnGapSnocEquiv m).summable_iff).mp
        change Summable f
        exact hprod
      constructor
      · exact hnext
      · calc
          (∑' d : ReturnGapTuple (m + 1), returnGapMass μ d) =
              ∑' z : ReturnGapTuple m × ℕ, f z := by
            exact ((returnGapSnocEquiv m).tsum_eq
              (fun d : ReturnGapTuple (m + 1) => returnGapMass μ d)).symm
          _ = ∑' d : ReturnGapTuple m, ∑' r : ℕ, f (d, r) :=
            hprod.tsum_prod
          _ = ∑' d : ReturnGapTuple m, returnGapMass μ d := by
            apply tsum_congr
            intro d
            exact returnGap_forward_tsum μ d
          _ = returnGapOneMass μ := ih.2

/-- All length-m exact-return cylinder masses are summable.
Kamae (1973), Lemma 4.2, (4.20)–(4.23). -/
theorem returnGapMass_summable (μ : BlockFamily Bool) (m : ℕ) :
    Summable (fun d : ReturnGapTuple m => returnGapMass μ d) :=
  (returnGapMass_summable_and_total μ m).1

/-- The total length-m mass equals the one-cylinder mass, for all m.
Kamae (1973), Lemma 4.2, (4.20)–(4.23). -/
theorem returnGapMass_total (μ : BlockFamily Bool) (m : ℕ) :
    (∑' d : ReturnGapTuple m, returnGapMass μ d) =
      returnGapOneMass μ :=
  (returnGapMass_summable_and_total μ m).2

/-- Normalize a return-cylinder mass by the one-cylinder mass. -/
noncomputable def returnGapProbability (μ : BlockFamily Bool)
    {m : ℕ} (d : ReturnGapTuple m) : ℝ :=
  returnGapMass μ d / returnGapOneMass μ

/-- Return probabilities are nonnegative when the initial one has
positive stationary mass. -/
theorem returnGapProbability_nonneg (μ : BlockFamily Bool)
    (hρ : 0 < returnGapOneMass μ)
    {m : ℕ} (d : ReturnGapTuple m) :
    0 ≤ returnGapProbability μ d := by
  unfold returnGapProbability
  exact div_nonneg (returnGapMass_nonneg μ d) hρ.le

/-- Dividing a summable return-cylinder family by a constant
preserves summability. -/
theorem returnGapProbability_summable (μ : BlockFamily Bool)
    (_hρ : 0 < returnGapOneMass μ) (m : ℕ) :
    Summable (fun d : ReturnGapTuple m =>
      returnGapProbability μ d) := by
  change Summable (fun d : ReturnGapTuple m =>
    returnGapMass μ d / returnGapOneMass μ)
  exact (returnGapMass_summable μ m).div_const _

/-- Every conditional finite return history has probability one in total.
Kamae (1973), Lemma 4.2, (4.23). -/
theorem returnGapProbability_total (μ : BlockFamily Bool)
    (hρ : 0 < returnGapOneMass μ) (m : ℕ) :
    (∑' d : ReturnGapTuple m, returnGapProbability μ d) = 1 := by
  change (∑' d : ReturnGapTuple m,
    (returnGapMass μ d / returnGapOneMass μ)) = 1
  rw [tsum_div_const, returnGapMass_total μ m]
  exact div_self (ne_of_gt hρ)

end Agafonov.Kamae1973

#print axioms Agafonov.Kamae1973.returnGapRightTail_step
#print axioms Agafonov.Kamae1973.returnGapLeftTail_step
#print axioms Agafonov.Kamae1973.returnGap_forward_finite
#print axioms Agafonov.Kamae1973.returnGap_backward_finite
#print axioms Agafonov.Kamae1973.returnGap_forward_summable
#print axioms Agafonov.Kamae1973.returnGap_backward_summable
#print axioms Agafonov.Kamae1973.returnGap_forward_tsum
#print axioms Agafonov.Kamae1973.returnGap_backward_tsum
#print axioms Agafonov.Kamae1973.returnGapMass_summable
#print axioms Agafonov.Kamae1973.returnGapMass_total
#print axioms Agafonov.Kamae1973.returnGapProbability_nonneg
#print axioms Agafonov.Kamae1973.returnGapProbability_summable
#print axioms Agafonov.Kamae1973.returnGapProbability_total
