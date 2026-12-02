import Agafonov.Kamae1973.ReturnGapMass
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Finite return-history sums

A completed return word followed by a fixed zero suffix admits the
same backward return resolution as a completed return word alone.
Repeated backward resolutions recover the stationary one-and-zeros
cylinder. These are finite-cylinder forms of Kamae (1973),
Lemma 4.2, equations (4.14) and (4.20)--(4.23).
-/

namespace Agafonov.Kamae1973

open Filter Topology
open scoped BigOperators

/-- The stationary cylinder mass of a Boolean list. -/
private noncomputable def historyListLaw
    (μ : BlockFamily Bool) (w : List Bool) : ℝ :=
  μ.law w.length (fun i : Fin w.length => w[i.val])

private theorem historyListLaw_ofFn
    (μ : BlockFamily Bool) {n : ℕ} (w : Fin n → Bool) :
    historyListLaw μ (List.ofFn w) = μ.law n w := by
  have key : ∀ (k : ℕ) (h : k = n) (u : Fin k → Bool),
      (∀ i : Fin k, u i = w (Fin.cast h i)) →
        μ.law k u = μ.law n w := by
    rintro k rfl u hu
    congr 1
    funext i
    exact hu i
  exact key _ List.length_ofFn _ (fun i => by simp [Fin.cast])

private theorem historyOfFn_cons (w : List Bool) (b : Bool) :
    List.ofFn (Fin.cons b (fun i : Fin w.length => w[i.val])) =
      b :: w := by
  rw [List.ofFn_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]
  rw [List.ofFn_getElem]

private theorem historyOfFn_snoc (w : List Bool) (b : Bool) :
    List.ofFn (Fin.snoc (fun i : Fin w.length => w[i.val]) b) =
      w ++ [b] := by
  rw [List.ofFn_succ_last]
  simp only [Fin.snoc_castSucc, Fin.snoc_last]
  rw [List.ofFn_getElem]

private theorem historyListLaw_cons
    (μ : BlockFamily Bool) (w : List Bool) (b : Bool) :
    historyListLaw μ (b :: w) =
      μ.law (w.length + 1)
        (Fin.cons b (fun i : Fin w.length => w[i.val])) := by
  rw [← historyOfFn_cons w b]
  exact historyListLaw_ofFn μ _

private theorem historyListLaw_snoc
    (μ : BlockFamily Bool) (w : List Bool) (b : Bool) :
    historyListLaw μ (w ++ [b]) =
      μ.law (w.length + 1)
        (Fin.snoc (fun i : Fin w.length => w[i.val]) b) := by
  rw [← historyOfFn_snoc w b]
  exact historyListLaw_ofFn μ _

private theorem historyListLaw_nonneg
    (μ : BlockFamily Bool) (w : List Bool) :
    0 ≤ historyListLaw μ w :=
  μ.nonneg w.length (fun i => w[i.val])

/-- Marginalizing a finite prefix extension accounts for both
possible preceding Boolean letters. -/
private theorem historyListLaw_prepend_resolution
    (μ : BlockFamily Bool) (w : List Bool) :
    (∑ b : Bool, historyListLaw μ (b :: w)) =
      historyListLaw μ w := by
  let v : Fin w.length → Bool := fun i => w[i.val]
  calc
    (∑ b : Bool, historyListLaw μ (b :: w)) =
        ∑ b : Bool, μ.law (w.length + 1) (Fin.cons b v) := by
      apply Finset.sum_congr rfl
      intro b _
      exact historyListLaw_cons μ w b
    _ = μ.law w.length v := μ.shift_invariant w.length v
    _ = historyListLaw μ w := rfl

private theorem historyListLaw_append_resolution
    (μ : BlockFamily Bool) (w : List Bool) :
    (∑ b : Bool, historyListLaw μ (w ++ [b])) =
      historyListLaw μ w := by
  let v : Fin w.length → Bool := fun i => w[i.val]
  calc
    (∑ b : Bool, historyListLaw μ (w ++ [b])) =
        ∑ b : Bool, μ.law (w.length + 1) (Fin.snoc v b) := by
      apply Finset.sum_congr rfl
      intro b _
      exact historyListLaw_snoc μ w b
    _ = μ.law w.length v := μ.prefix_consistent w.length v
    _ = historyListLaw μ w := rfl

private theorem historyListLaw_append_false_le
    (μ : BlockFamily Bool) (w : List Bool) :
    historyListLaw μ (w ++ [false]) ≤ historyListLaw μ w := by
  have h := historyListLaw_append_resolution μ w
  rw [Fintype.sum_bool] at h
  have ht : 0 ≤ historyListLaw μ (w ++ [true]) :=
    historyListLaw_nonneg μ _
  linarith

private theorem historyListLaw_append_zeros_le
    (μ : BlockFamily Bool) (w : List Bool) (R : ℕ) :
    historyListLaw μ (w ++ List.replicate R false) ≤
      historyListLaw μ w := by
  induction R with
  | zero =>
      simp
  | succ R ih =>
      calc
        historyListLaw μ (w ++ List.replicate (R + 1) false) =
            historyListLaw μ ((w ++ List.replicate R false) ++ [false]) := by
          rw [List.replicate_succ', List.append_assoc]
        _ ≤ historyListLaw μ (w ++ List.replicate R false) :=
          historyListLaw_append_false_le μ _
        _ ≤ historyListLaw μ w := ih

private theorem historyRightTail_as_list
    (μ : BlockFamily Bool) {m : ℕ}
    (d : ReturnGapTuple m) (R : ℕ) :
    returnGapRightTailMass μ d R =
      historyListLaw μ (List.ofFn (returnGapRightTailWord d R)) :=
  (historyListLaw_ofFn μ (returnGapRightTailWord d R)).symm

private theorem historyLeftTail_as_list
    (μ : BlockFamily Bool) {m : ℕ}
    (d : ReturnGapTuple m) (R : ℕ) :
    returnGapLeftTailMass μ d R =
      historyListLaw μ
        (List.replicate R false ++ List.ofFn (returnGapWord d)) := by
  calc
    returnGapLeftTailMass μ d R =
        historyListLaw μ (List.ofFn (returnGapLeftTailWord d R)) :=
      (historyListLaw_ofFn μ (returnGapLeftTailWord d R)).symm
    _ = historyListLaw μ
        (List.replicate R false ++ List.ofFn (returnGapWord d)) := by
      rw [returnGapLeftTailWord_list]

/-- Prepending one completed gap commutes with appending a fixed
zero suffix to its completed return word. -/
private theorem historyRightTail_cons_list
    {m : ℕ} (d : ReturnGapTuple m) (r R : ℕ) :
    List.ofFn (returnGapRightTailWord (Fin.cons r d) R) =
      true :: (List.replicate r false ++
        List.ofFn (returnGapRightTailWord d R)) := by
  calc
    List.ofFn (returnGapRightTailWord (Fin.cons r d) R) =
        List.ofFn (returnGapWord (Fin.cons r d)) ++
          List.replicate R false :=
      returnGapRightTailWord_list (Fin.cons r d) R
    _ = ([true] ++ List.replicate r false ++
          List.ofFn (returnGapWord d)) ++ List.replicate R false := by
      rw [returnGapWord_cons]
    _ = true :: (List.replicate r false ++
          List.ofFn (returnGapRightTailWord d R)) := by
      rw [returnGapRightTailWord_list]
      simp [List.append_assoc]

/-- At each finite depth the unresolved preceding zeros split into
an earlier completed return and one additional zero. -/
private theorem historyRightTail_backward_step
    (μ : BlockFamily Bool) {m : ℕ}
    (d : ReturnGapTuple m) (R D : ℕ) :
    historyListLaw μ
        (List.replicate D false ++
          List.ofFn (returnGapRightTailWord d R)) =
      returnGapRightTailMass μ (Fin.cons D d) R +
        historyListLaw μ
          (List.replicate (D + 1) false ++
            List.ofFn (returnGapRightTailWord d R)) := by
  let w := List.replicate D false ++
    List.ofFn (returnGapRightTailWord d R)
  have hsplit :
      historyListLaw μ w =
        historyListLaw μ (true :: w) +
          historyListLaw μ (false :: w) := by
    have h := historyListLaw_prepend_resolution μ w
    rw [Fintype.sum_bool] at h
    exact h.symm
  have hnew :
      returnGapRightTailMass μ (Fin.cons D d) R =
        historyListLaw μ (true :: w) := by
    calc
      returnGapRightTailMass μ (Fin.cons D d) R =
          historyListLaw μ
            (List.ofFn (returnGapRightTailWord (Fin.cons D d) R)) :=
        historyRightTail_as_list μ _ R
      _ = historyListLaw μ (true :: w) := by
        rw [historyRightTail_cons_list]
  have hrest :
      historyListLaw μ
          (List.replicate (D + 1) false ++
            List.ofFn (returnGapRightTailWord d R)) =
        historyListLaw μ (false :: w) := by
    rw [List.replicate_succ]
    rfl
  calc
    historyListLaw μ
        (List.replicate D false ++
          List.ofFn (returnGapRightTailWord d R)) =
        historyListLaw μ w := rfl
    _ = historyListLaw μ (true :: w) +
          historyListLaw μ (false :: w) := hsplit
    _ = returnGapRightTailMass μ (Fin.cons D d) R +
          historyListLaw μ
            (List.replicate (D + 1) false ++
              List.ofFn (returnGapRightTailWord d R)) := by
      rw [hnew, hrest]

private theorem historyRightTail_backward_finite
    (μ : BlockFamily Bool) {m : ℕ}
    (d : ReturnGapTuple m) (R D : ℕ) :
    returnGapRightTailMass μ d R =
      (∑ r ∈ Finset.range D,
        returnGapRightTailMass μ (Fin.cons r d) R) +
        historyListLaw μ
          (List.replicate D false ++
            List.ofFn (returnGapRightTailWord d R)) := by
  induction D with
  | zero =>
      simpa only [Finset.sum_range_zero, zero_add, List.replicate_zero,
        List.nil_append] using historyRightTail_as_list μ d R
  | succ D ih =>
      calc
        returnGapRightTailMass μ d R =
            (∑ r ∈ Finset.range D,
              returnGapRightTailMass μ (Fin.cons r d) R) +
              historyListLaw μ
                (List.replicate D false ++
                  List.ofFn (returnGapRightTailWord d R)) := ih
        _ = (∑ r ∈ Finset.range D,
              returnGapRightTailMass μ (Fin.cons r d) R) +
              (returnGapRightTailMass μ (Fin.cons D d) R +
                historyListLaw μ
                  (List.replicate (D + 1) false ++
                    List.ofFn (returnGapRightTailWord d R))) := by
            rw [historyRightTail_backward_step]
        _ = (∑ r ∈ Finset.range (D + 1),
              returnGapRightTailMass μ (Fin.cons r d) R) +
              historyListLaw μ
                (List.replicate (D + 1) false ++
                  List.ofFn (returnGapRightTailWord d R)) := by
            rw [Finset.sum_range_succ]
            ac_rfl

/-- The unresolved left zero prefix, even with a fixed right
zero suffix, is bounded by the corresponding left-tail cylinder. -/
private theorem historyRightTail_remainder_le
    (μ : BlockFamily Bool) {m : ℕ}
    (d : ReturnGapTuple m) (R D : ℕ) :
    historyListLaw μ
        (List.replicate D false ++
          List.ofFn (returnGapRightTailWord d R)) ≤
      returnGapLeftTailMass μ d D := by
  calc
    historyListLaw μ
        (List.replicate D false ++
          List.ofFn (returnGapRightTailWord d R)) =
        historyListLaw μ
          ((List.replicate D false ++ List.ofFn (returnGapWord d)) ++
            List.replicate R false) := by
      rw [returnGapRightTailWord_list, List.append_assoc]
    _ ≤ historyListLaw μ
          (List.replicate D false ++ List.ofFn (returnGapWord d)) :=
      historyListLaw_append_zeros_le μ _ R
    _ = returnGapLeftTailMass μ d D :=
      (historyLeftTail_as_list μ d D).symm

/-- Backward return extensions of a right-tail cylinder form a
summable nonnegative series; Kamae (1973), Lemma 4.2, (4.14). -/
theorem returnGapRightTail_backward_summable (μ : BlockFamily Bool)
    {m : ℕ} (d : ReturnGapTuple m) (R : ℕ) :
    Summable (fun r : ℕ => returnGapRightTailMass μ (Fin.cons r d) R) := by
  apply summable_of_sum_range_le
    (fun r => (returnGapRightTail_le μ (Fin.cons r d) R).1)
  intro D
  have hfinite := historyRightTail_backward_finite μ d R D
  have hrest : 0 ≤ historyListLaw μ
      (List.replicate D false ++
        List.ofFn (returnGapRightTailWord d R)) :=
    historyListLaw_nonneg μ _
  linarith

/-- Every completed predecessor of a right-tail cylinder is accounted
for: the missing zero prefix tends to zero, not to the all-zero mass.
Kamae (1973), Lemma 4.2, (4.14) and (4.20). -/
theorem returnGapRightTail_backward_tsum (μ : BlockFamily Bool)
    {m : ℕ} (d : ReturnGapTuple m) (R : ℕ) :
    (∑' r : ℕ, returnGapRightTailMass μ (Fin.cons r d) R) =
      returnGapRightTailMass μ d R := by
  have hlo (D : ℕ) :
      0 ≤ historyListLaw μ
        (List.replicate D false ++
          List.ofFn (returnGapRightTailWord d R)) :=
    historyListLaw_nonneg μ _
  have hhi (D : ℕ) :
      historyListLaw μ
        (List.replicate D false ++
          List.ofFn (returnGapRightTailWord d R)) ≤
        returnZerosThenOneMass μ D :=
    (historyRightTail_remainder_le μ d R D).trans
      (returnGapLeftTail_le μ d D).2
  have hrest :
      Tendsto
        (fun D : ℕ => historyListLaw μ
          (List.replicate D false ++
            List.ofFn (returnGapRightTailWord d R)))
        atTop (𝓝 0) :=
    squeeze_zero hlo hhi (returnZerosThenOne_tendsto_zero μ)
  have hpartial :
      (fun D : ℕ =>
        ∑ r ∈ Finset.range D,
          returnGapRightTailMass μ (Fin.cons r d) R) =
      (fun D : ℕ =>
        returnGapRightTailMass μ d R -
          historyListLaw μ
            (List.replicate D false ++
              List.ofFn (returnGapRightTailWord d R))) := by
    funext D
    have h := historyRightTail_backward_finite μ d R D
    linarith
  have hlim :
      Tendsto
        (fun D : ℕ =>
          ∑ r ∈ Finset.range D,
            returnGapRightTailMass μ (Fin.cons r d) R)
        atTop (𝓝 (returnGapRightTailMass μ d R)) := by
    rw [hpartial]
    simpa only [sub_zero] using
      (tendsto_const_nhds.sub hrest)
  exact tendsto_nhds_unique
    (returnGapRightTail_backward_summable μ d R).hasSum.tendsto_sum_nat hlim

/-- The unique empty return tuple has right-tail mass equal to
the cylinder one followed by R zeros. -/
private theorem historyRightTail_empty
    (μ : BlockFamily Bool) (R : ℕ) :
    returnGapRightTailMass μ (fun i : Fin 0 => i.elim0) R =
      returnOneThenZerosMass μ R := by
  let d : ReturnGapTuple 0 := fun i => i.elim0
  have hlen : returnGapWordLength d + R = R + 1 := by
    simp [returnGapWordLength, d]
    omega
  have hword :
      ∀ i : Fin (returnGapWordLength d + R),
        returnGapRightTailWord d R i = decide (i.val = 0) := by
    classical
    intro i
    have hiff :
        (∃ t : Fin 1, i.val = returnGapPrefix d t) ↔
          i.val = 0 := by
      constructor
      · rintro ⟨t, ht⟩
        simpa [returnGapPrefix] using ht
      · intro hi
        exact ⟨0, by simpa [returnGapPrefix] using hi⟩
    change decide (∃ t : Fin 1, i.val = returnGapPrefix d t) =
      decide (i.val = 0)
    simp only [hiff]
  have key :
      ∀ (n : ℕ) (w : Fin n → Bool),
        n = R + 1 →
        (∀ i, w i = decide (i.val = 0)) →
        μ.law n w =
          μ.law (R + 1) (fun i => decide (i.val = 0)) := by
    rintro n w rfl hw
    congr 1
    funext i
    exact hw i
  change μ.law (returnGapWordLength d + R)
      (returnGapRightTailWord d R) =
    μ.law (R + 1) (fun i => decide (i.val = 0))
  exact key _ _ hlen hword

/-- A return tuple with one extra predecessor is equivalent to its
most recent remaining tuple and the preceding excess. -/
private def historyConsEquiv (p : ℕ) :
    (ReturnGapTuple p × ℕ) ≃ ReturnGapTuple (p + 1) :=
  (Equiv.prodComm _ _).trans
    (Fin.consEquiv (fun _ : Fin (p + 1) => ℕ))

private theorem historyRightTail_summable_and_tsum
    (μ : BlockFamily Bool) (R : ℕ) :
    ∀ p : ℕ,
      Summable (fun d : ReturnGapTuple p => returnGapRightTailMass μ d R) ∧
      (∑' d : ReturnGapTuple p, returnGapRightTailMass μ d R) =
        returnOneThenZerosMass μ R := by
  intro p
  induction p with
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
      · classical
        let empty : ReturnGapTuple 0 := fun i => i.elim0
        rw [tsum_eq_single empty
          (fun d hd => absurd (funext fun i => i.elim0) hd)]
        exact historyRightTail_empty μ R
  | succ p ih =>
      let f : ReturnGapTuple p × ℕ → ℝ :=
        fun z => returnGapRightTailMass μ (Fin.cons z.2 z.1) R
      have hfnonneg : ∀ z, 0 ≤ f z :=
        fun z => (returnGapRightTail_le μ (Fin.cons z.2 z.1) R).1
      have hfiber :
          Summable (fun d : ReturnGapTuple p => ∑' r : ℕ, f (d, r)) := by
        have heq :
            (fun d : ReturnGapTuple p => ∑' r : ℕ, f (d, r)) =
              (fun d : ReturnGapTuple p => returnGapRightTailMass μ d R) := by
          funext d
          exact returnGapRightTail_backward_tsum μ d R
        rw [heq]
        exact ih.1
      have hprod : Summable f :=
        (summable_prod_of_nonneg hfnonneg).2
          ⟨(fun d => returnGapRightTail_backward_summable μ d R), hfiber⟩
      have hnext :
          Summable (fun d : ReturnGapTuple (p + 1) =>
            returnGapRightTailMass μ d R) := by
        apply ((historyConsEquiv p).summable_iff).mp
        change Summable f
        exact hprod
      constructor
      · exact hnext
      · calc
          (∑' d : ReturnGapTuple (p + 1), returnGapRightTailMass μ d R) =
              ∑' z : ReturnGapTuple p × ℕ, f z := by
            exact ((historyConsEquiv p).tsum_eq
              (fun d : ReturnGapTuple (p + 1) =>
                returnGapRightTailMass μ d R)).symm
          _ = ∑' d : ReturnGapTuple p, ∑' r : ℕ, f (d, r) :=
            hprod.tsum_prod
          _ = ∑' d : ReturnGapTuple p, returnGapRightTailMass μ d R := by
            apply tsum_congr
            intro d
            exact returnGapRightTail_backward_tsum μ d R
          _ = returnOneThenZerosMass μ R := ih.2

/-- The right-tail masses of all p-step predecessor histories are
summable, without a restriction on the all-zero component.
Kamae (1973), Lemma 4.2, (4.20)--(4.23). -/
theorem returnGapRightTail_history_summable (μ : BlockFamily Bool)
    (p R : ℕ) :
    Summable (fun d : ReturnGapTuple p => returnGapRightTailMass μ d R) :=
  (historyRightTail_summable_and_tsum μ R p).1

/-- All p-step predecessor histories ending in one followed by
R zeros sum to exactly that one-and-zeros cylinder mass.
Kamae (1973), Lemma 4.2, (4.20)--(4.23). -/
theorem returnGapRightTail_history_tsum (μ : BlockFamily Bool)
    (p R : ℕ) :
    (∑' d : ReturnGapTuple p, returnGapRightTailMass μ d R) =
      returnOneThenZerosMass μ R :=
  (historyRightTail_summable_and_tsum μ R p).2

/-- Completed predecessor histories followed by one fixed final
gap form a summable subfamily of the right-tail histories. -/
theorem returnGapMass_snoc_history_summable (μ : BlockFamily Bool)
    (p r : ℕ) :
    Summable (fun d : ReturnGapTuple p => returnGapMass μ (Fin.snoc d r)) := by
  refine Summable.of_nonneg_of_le ?_ ?_
    (returnGapRightTail_history_summable μ p r)
  · intro d
    exact returnGapMass_nonneg μ (Fin.snoc d r)
  · intro d
    have hstep := returnGapRightTail_step μ d r
    have htail := (returnGapRightTail_le μ d (r + 1)).1
    linarith

/-- Summing a fixed final return gap over arbitrarily many preceding
returns leaves the corresponding two-one cylinder mass.
Kamae (1973), Lemma 4.2, (4.20)--(4.23). -/
theorem returnGapMass_snoc_history_tsum (μ : BlockFamily Bool)
    (p r : ℕ) :
    (∑' d : ReturnGapTuple p, returnGapMass μ (Fin.snoc d r)) =
      returnGapMass μ (Fin.snoc (fun i : Fin 0 => i.elim0) r) := by
  have hbefore := returnGapRightTail_history_summable μ p r
  have hafter := returnGapRightTail_history_summable μ p (r + 1)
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
      hbefore.tsum_sub hafter
    _ = returnOneThenZerosMass μ r -
          returnOneThenZerosMass μ (r + 1) := by
      rw [returnGapRightTail_history_tsum μ p r,
        returnGapRightTail_history_tsum μ p (r + 1)]
    _ = returnGapMass μ (Fin.snoc (fun i : Fin 0 => i.elim0) r) := by
      have hstep := returnGapRightTail_step μ
        (fun i : Fin 0 => i.elim0) r
      rw [historyRightTail_empty μ r,
        historyRightTail_empty μ (r + 1)] at hstep
      linarith

end Agafonov.Kamae1973

#print axioms Agafonov.Kamae1973.returnGapRightTail_backward_summable
#print axioms Agafonov.Kamae1973.returnGapRightTail_backward_tsum
#print axioms Agafonov.Kamae1973.returnGapRightTail_history_summable
#print axioms Agafonov.Kamae1973.returnGapRightTail_history_tsum
#print axioms Agafonov.Kamae1973.returnGapMass_snoc_history_summable
#print axioms Agafonov.Kamae1973.returnGapMass_snoc_history_tsum
