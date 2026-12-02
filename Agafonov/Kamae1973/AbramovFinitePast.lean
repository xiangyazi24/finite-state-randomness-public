import Agafonov.Kamae1973.ReturnPastScannerError
import Agafonov.Kamae1973.AbramovAgeEntropy
import Agafonov.Kamae1973.AbramovReturnShortage
import Agafonov.Kamae1973.AbramovEntropyRateLimits
import Agafonov.Kamae1973.AbramovFiniteEntropyTools
import Agafonov.Kamae1973.BlockWindowMarginal
import Mathlib.Data.Finset.Interval
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Tactic.Linarith

/-!
# Finite binary-past scanners for return histories

A finite chronological word is scanned newest-first to obtain a bounded
age and a fixed number of preceding capped physical return gaps. The
resulting finite joint law is a deterministic coarsening of the complete
binary past. These are the finite-partition steps of Kamae (1973),
formula (4.24), as detailed in the finite-past argument of C12 §5.

Every entry of the finite scanner table differs from the infinite
age/history cylinder table by at most A times the shortage at horizon
T - A (C12 §5). The table entries therefore converge, the finite
conditional entropies converge, and the entropy rate is at most the
age/history conditional entropy.
-/

namespace Agafonov.Kamae1973

open Filter Topology
open scoped BigOperators

/-- Its entire finite joint table with the present bit. -/
noncomputable def returnFiniteHistoryJoint
    (μ : BlockFamily Bool) (T p K A : ℕ) :
    ReturnAgeAtom p K A × Bool → ℝ := by
  classical
  exact fun qb =>
    ∑ x : Fin T → Bool,
      if returnFiniteHistoryPartition T p K A x = qb.1 then
        μ.law (T + 1) (Fin.snoc x qb.2)
      else 0

/-- The binary past/present finite cylinder table. -/
def returnBinaryPastJoint
    (μ : BlockFamily Bool) (T : ℕ) :
    ((Fin T → Bool) × Bool) → ℝ :=
  fun xb => μ.law (T + 1) (Fin.snoc xb.1 xb.2)

noncomputable def returnBinaryPastConditionalEntropy
    (μ : BlockFamily Bool) (T : ℕ) : ℝ :=
  finiteConditionalEntropy (returnBinaryPastJoint μ T)

/-- Conditional entropy of the finite scanner's joint table. -/
noncomputable def returnFiniteHistoryConditionalEntropy
    (μ : BlockFamily Bool) (T p K A : ℕ) : ℝ :=
  finiteConditionalEntropy (returnFiniteHistoryJoint μ T p K A)

/-- Finite combinatorics: the scanner table is a deterministic coarsening.
This is the finite data-processing construction in Kamae (1973), (4.24). -/
theorem returnFiniteHistoryJoint_is_coarsening
    (μ : BlockFamily Bool) (T p K A : ℕ) :
    returnFiniteHistoryJoint μ T p K A =
      finiteJointCoarsen (returnFiniteHistoryPartition T p K A)
        (returnBinaryPastJoint μ T) := by
  classical
  funext qb
  unfold returnFiniteHistoryJoint finiteJointCoarsen
  refine Finset.sum_congr rfl (fun x _ => ?_)
  by_cases h : returnFiniteHistoryPartition T p K A x = qb.1 <;>
    simp [h, returnBinaryPastJoint]

/-- Appending a final bit is an equivalence between a past/present pair
and one longer binary word. -/
private def returnSnocPastEquiv (T : ℕ) :
    ((Fin T → Bool) × Bool) ≃ (Fin (T + 1) → Bool) :=
  (Equiv.prodComm _ _).trans
    (Fin.snocEquiv (fun _ : Fin (T + 1) => Bool))

private theorem returnSnocPastEquiv_apply (T : ℕ)
    (x : Fin T → Bool) (b : Bool) :
    returnSnocPastEquiv T (x, b) = Fin.snoc x b := by
  rfl

/-- The complete binary past/present table has mass one. -/
private theorem returnBinaryPastJoint_normalized
    (μ : BlockFamily Bool) (T : ℕ) :
    (∑ xb : (Fin T → Bool) × Bool,
      returnBinaryPastJoint μ T xb) = 1 := by
  classical
  calc
    (∑ xb : (Fin T → Bool) × Bool,
        returnBinaryPastJoint μ T xb) =
        ∑ xb : (Fin T → Bool) × Bool,
          μ.law (T + 1) (returnSnocPastEquiv T xb) := by
            apply Finset.sum_congr rfl
            intro xb _
            rcases xb with ⟨x, b⟩
            rfl
    _ = ∑ w : Fin (T + 1) → Bool, μ.law (T + 1) w :=
      Equiv.sum_comp (returnSnocPastEquiv T) (μ.law (T + 1))
    _ = 1 := μ.normalized (T + 1)

/-- Finite combinatorics: the binary-past conditional entropy is exactly
the length-T block entropy increment; Kamae (1973), (4.24). -/
theorem returnBinaryPastConditionalEntropy_eq_increment
    (μ : BlockFamily Bool) (T : ℕ) :
    returnBinaryPastConditionalEntropy μ T =
      μ.blockEntropy (T + 1) - μ.blockEntropy T := by
  classical
  have hjoint :
      finiteLawEntropy (returnBinaryPastJoint μ T) =
        μ.blockEntropy (T + 1) := by
    calc
      finiteLawEntropy (returnBinaryPastJoint μ T) =
          ∑ xb : (Fin T → Bool) × Bool,
            Real.negMulLog
              (μ.law (T + 1) (returnSnocPastEquiv T xb)) := by
                unfold finiteLawEntropy
                apply Finset.sum_congr rfl
                intro xb _
                rcases xb with ⟨x, b⟩
                rfl
      _ = μ.blockEntropy (T + 1) := by
        exact Equiv.sum_comp (returnSnocPastEquiv T)
          (fun w : Fin (T + 1) → Bool =>
            Real.negMulLog (μ.law (T + 1) w))
  have hmarg :
      finiteFstMarginal (returnBinaryPastJoint μ T) =
        μ.law T := by
    funext x
    change (∑ b : Bool,
      μ.law (T + 1) (Fin.snoc x b)) = μ.law T x
    exact μ.prefix_consistent T x
  unfold returnBinaryPastConditionalEntropy finiteConditionalEntropy
  rw [hjoint, hmarg]
  rfl

/-- Finite combinatorics: scanner tables are normalized. This is the
finite pushforward identity underlying C12 §5. -/
theorem returnFiniteHistoryJoint_normalized
    (μ : BlockFamily Bool) (T p K A : ℕ) :
    (∑ qb : ReturnAgeAtom p K A × Bool,
      returnFiniteHistoryJoint μ T p K A qb) = 1 := by
  classical
  rw [returnFiniteHistoryJoint_is_coarsening,
    finiteJointCoarsen_total]
  exact returnBinaryPastJoint_normalized μ T

/-- Finite combinatorics: the scanner's entropy is at least that of
the complete binary past, by data processing; Kamae (1973), (4.24). -/
theorem returnBinaryPastEntropy_le_finiteHistory
    (μ : BlockFamily Bool) (T p K A : ℕ) :
    returnBinaryPastConditionalEntropy μ T ≤
      returnFiniteHistoryConditionalEntropy μ T p K A := by
  classical
  unfold returnBinaryPastConditionalEntropy
    returnFiniteHistoryConditionalEntropy
  rw [returnFiniteHistoryJoint_is_coarsening]
  exact finiteConditionalEntropy_le_coarsen
    (returnFiniteHistoryPartition T p K A)
    (returnBinaryPastJoint μ T)
    (fun xb => μ.nonneg (T + 1) (Fin.snoc xb.1 xb.2))
    (returnBinaryPastJoint_normalized μ T)


/-- A terminal Boolean cylinder has the same mass when computed
inside a longer stationary block; Kamae (1973), §1 and C12 §5. -/
theorem returnFinitePast_suffix_cylinder
    (μ : BlockFamily Bool) (T M : ℕ) (hMT : M ≤ T + 1)
    (u : Fin M → Bool) :
    (∑ w : Fin (T + 1) → Bool,
      if (fun j : Fin M =>
        w ⟨T + 1 - M + j.val, by omega⟩) = u then
        μ.law (T + 1) w else 0) =
      μ.law M u := by
  classical
  have hwindow : (T + 1 - M) + M ≤ T + 1 := by omega
  have hmain :=
    BlockFamily.sum_law_mul_window μ
      (i := T + 1 - M) (M := M) (L := T + 1) hwindow
      (fun v : Fin M → Bool => if v = u then (1 : ℝ) else 0)
  calc
    (∑ w : Fin (T + 1) → Bool,
      if (fun j : Fin M =>
        w ⟨T + 1 - M + j.val, by omega⟩) = u then
          μ.law (T + 1) w else 0) =
        ∑ w : Fin (T + 1) → Bool,
          μ.law (T + 1) w *
            (if (fun j : Fin M =>
              w ⟨T + 1 - M + j.val, by omega⟩) = u then
                (1 : ℝ) else 0) := by
      apply Finset.sum_congr rfl
      intro w _
      by_cases hw :
          (fun j : Fin M =>
            w ⟨T + 1 - M + j.val, by omega⟩) = u <;> simp [hw]
    _ = ∑ v : Fin M → Bool,
          μ.law M v * (if v = u then (1 : ℝ) else 0) := hmain
    _ = ∑ v : Fin M → Bool,
          if v = u then μ.law M v else 0 := by
      apply Finset.sum_congr rfl
      intro v _
      by_cases hv : v = u <;> simp [hv]
    _ = μ.law M u := by simp

/-- The finite set of resolved excess-gap tuples whose positive-gap total is
at most the physical horizon R. -/
private noncomputable def returnResolvedHistorySet (p R : ℕ) :
    Finset (ReturnGapTuple p) :=
  (((Finset.univ : Finset (Fin p → Fin (R + 1))).filter
    (fun d => (∑ i : Fin p, ((d i).val + 1)) ≤ R)).image
      (fun d i => (d i).val))

private theorem returnResolvedHistorySet_mem_iff
    (p R : ℕ) (d : ReturnGapTuple p) :
    d ∈ returnResolvedHistorySet p R ↔
      (∑ i : Fin p, (d i + 1)) ≤ R := by
  classical
  unfold returnResolvedHistorySet
  constructor
  · intro h
    obtain ⟨v, hv, hval⟩ := Finset.mem_image.mp h
    have hspan := (Finset.mem_filter.mp hv).2
    have hd : (fun i : Fin p => (v i).val) = d := hval
    subst d
    exact hspan
  · intro hspan
    let v : Fin p → Fin (R + 1) := fun i =>
      ⟨d i, by
        have hterm : d i + 1 ≤ ∑ j : Fin p, (d j + 1) := by
          apply Finset.single_le_sum
            (f := fun j : Fin p => d j + 1)
            (fun j _ => Nat.zero_le _)
            (Finset.mem_univ i)
        omega⟩
    refine Finset.mem_image.mpr ⟨v, ?_, ?_⟩
    · apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ v, ?_⟩
      simpa only [v, Fin.val_mk] using hspan
    · funext i
      rfl

private theorem returnShortageMass_eq_resolved_sum
    (μ : BlockFamily Bool) (p R : ℕ) :
    returnShortageMass μ p R =
      returnGapOneMass μ -
        ∑ d ∈ returnResolvedHistorySet p R, returnGapMass μ d := by
  classical
  let s : Finset (Fin p → Fin (R + 1)) :=
    (Finset.univ : Finset (Fin p → Fin (R + 1))).filter
      (fun v => (∑ i : Fin p, ((v i).val + 1)) ≤ R)
  let embed : (Fin p → Fin (R + 1)) → ReturnGapTuple p :=
    fun v i => (v i).val
  have hinj : Function.Injective embed := by
    intro v w h
    funext i
    apply Fin.ext
    exact congrFun h i
  have himage :
      (∑ d ∈ s.image embed, returnGapMass μ d) =
        ∑ v ∈ s, returnGapMass μ (embed v) :=
    Finset.sum_image (fun v _ w _ h => hinj h)
  have hfilter :
      (∑ v : Fin p → Fin (R + 1),
          if (∑ i : Fin p, ((v i).val + 1)) ≤ R then
            returnGapMass μ (embed v) else 0) =
        ∑ v ∈ s, returnGapMass μ (embed v) := by
    dsimp [s]
    rw [Finset.sum_filter]
  unfold returnShortageMass
  change returnGapOneMass μ -
      (∑ v : Fin p → Fin (R + 1),
        if (∑ i : Fin p, ((v i).val + 1)) ≤ R then
          returnGapMass μ (embed v) else 0) =
      returnGapOneMass μ -
        (∑ d ∈ s.image embed, returnGapMass μ d)
  rw [hfilter, himage]


/-- The resolved and unresolved completed-return families are both
summable by comparison with the stationary return cylinder mass. -/
private theorem returnResolvedHistory_summable
    (μ : BlockFamily Bool) (p R : ℕ) :
    Summable (fun d : ReturnGapTuple p =>
      if d ∈ returnResolvedHistorySet p R then
        returnGapMass μ d else 0) := by
  classical
  refine Summable.of_nonneg_of_le ?_ ?_ (returnGapMass_summable μ p)
  · intro d
    by_cases hd : d ∈ returnResolvedHistorySet p R
    · simp only [if_pos hd]
      exact returnGapMass_nonneg μ d
    · simp only [if_neg hd]
      exact le_rfl
  · intro d
    by_cases hd : d ∈ returnResolvedHistorySet p R
    · simp only [if_pos hd]
      exact le_rfl
    · simp only [if_neg hd]
      exact returnGapMass_nonneg μ d

private theorem returnUnresolvedHistory_summable
    (μ : BlockFamily Bool) (p R : ℕ) :
    Summable (fun d : ReturnGapTuple p =>
      if d ∈ returnResolvedHistorySet p R then
        (0 : ℝ) else returnGapMass μ d) := by
  classical
  refine Summable.of_nonneg_of_le ?_ ?_ (returnGapMass_summable μ p)
  · intro d
    by_cases hd : d ∈ returnResolvedHistorySet p R
    · simp only [if_pos hd]
      exact le_rfl
    · simp only [if_neg hd]
      exact returnGapMass_nonneg μ d
  · intro d
    by_cases hd : d ∈ returnResolvedHistorySet p R
    · simp only [if_pos hd]
      exact returnGapMass_nonneg μ d
    · simp only [if_neg hd]
      exact le_rfl

/-- The resolved part of the series is a finite cylinder sum. -/
private theorem returnResolvedHistory_tsum
    (μ : BlockFamily Bool) (p R : ℕ) :
    (∑' d : ReturnGapTuple p,
      if d ∈ returnResolvedHistorySet p R then
        returnGapMass μ d else 0) =
      ∑ d ∈ returnResolvedHistorySet p R, returnGapMass μ d := by
  classical
  let s := returnResolvedHistorySet p R
  change
    (∑' d : ReturnGapTuple p,
      if d ∈ s then returnGapMass μ d else 0) =
    ∑ d ∈ s, returnGapMass μ d
  calc
    (∑' d : ReturnGapTuple p,
      if d ∈ s then returnGapMass μ d else 0) =
        ∑ d ∈ s, (if d ∈ s then returnGapMass μ d else 0) :=
      tsum_eq_sum (s := s) (fun d hd => if_neg hd)
    _ = ∑ d ∈ s, returnGapMass μ d := by
      apply Finset.sum_congr rfl
      intro d hd
      exact if_pos hd

/-- The unresolved exact predecessor tuples have total mass exactly
equal to the physical shortage B_(p,R); Kamae (1973), (4.14). -/
private theorem returnUnresolvedHistory_tsum_eq_shortage
    (μ : BlockFamily Bool) (p R : ℕ) :
    (∑' d : ReturnGapTuple p,
      if d ∈ returnResolvedHistorySet p R then
        (0 : ℝ) else returnGapMass μ d) =
      returnShortageMass μ p R := by
  classical
  let s := returnResolvedHistorySet p R
  have hr :
      Summable (fun d : ReturnGapTuple p =>
        if d ∈ s then returnGapMass μ d else 0) :=
    returnResolvedHistory_summable μ p R
  have hc :
      Summable (fun d : ReturnGapTuple p =>
        if d ∈ s then (0 : ℝ) else returnGapMass μ d) :=
    returnUnresolvedHistory_summable μ p R
  have hsplit :
      (∑' d : ReturnGapTuple p,
        if d ∈ s then returnGapMass μ d else 0) +
      (∑' d : ReturnGapTuple p,
        if d ∈ s then (0 : ℝ) else returnGapMass μ d) =
      returnGapOneMass μ := by
    calc
      _ = ∑' d : ReturnGapTuple p,
          ((if d ∈ s then returnGapMass μ d else 0) +
           (if d ∈ s then (0 : ℝ) else returnGapMass μ d)) :=
        (hr.tsum_add hc).symm
      _ = ∑' d : ReturnGapTuple p, returnGapMass μ d := by
        apply tsum_congr
        intro d
        by_cases hd : d ∈ s <;> simp [hd]
      _ = returnGapOneMass μ := returnGapMass_total μ p
  calc
    (∑' d : ReturnGapTuple p,
      if d ∈ returnResolvedHistorySet p R then
        (0 : ℝ) else returnGapMass μ d) =
      returnGapOneMass μ -
        (∑' d : ReturnGapTuple p,
          if d ∈ s then returnGapMass μ d else 0) := by
      linarith [hsplit]
    _ = returnGapOneMass μ -
        (∑ d ∈ s, returnGapMass μ d) := by
      rw [returnResolvedHistory_tsum μ p R]
    _ = returnShortageMass μ p R :=
      (returnShortageMass_eq_resolved_sum μ p R).symm

/-- Any nonnegative subfamily of the unobserved return histories has
mass at most the shortage; Kamae (1973), (4.14), C12 §5. -/
theorem returnOmittedHistoryMass_le_shortage
    (μ : BlockFamily Bool) (p R : ℕ)
    (f : ReturnGapTuple p → ℝ)
    (hf0 : ∀ d, 0 ≤ f d)
    (hfle : ∀ d, f d ≤ returnGapMass μ d) :
    (∑' d : ReturnGapTuple p,
      if (∑ i : Fin p, (d i + 1)) ≤ R then
        (0 : ℝ) else f d) ≤ returnShortageMass μ p R := by
  classical
  have hf :
      Summable (fun d : ReturnGapTuple p =>
        if (∑ i : Fin p, (d i + 1)) ≤ R then (0 : ℝ) else f d) := by
    refine Summable.of_nonneg_of_le ?_ ?_ (returnGapMass_summable μ p)
    · intro d
      by_cases hd : (∑ i : Fin p, (d i + 1)) ≤ R
      · simp only [if_pos hd]
        exact le_rfl
      · simp only [if_neg hd]
        exact hf0 d
    · intro d
      by_cases hd : (∑ i : Fin p, (d i + 1)) ≤ R
      · simp only [if_pos hd]
        exact returnGapMass_nonneg μ d
      · simp only [if_neg hd]
        exact hfle d
  have hg := returnUnresolvedHistory_summable μ p R
  have hpoint (d : ReturnGapTuple p) :
      (if (∑ i : Fin p, (d i + 1)) ≤ R then (0 : ℝ) else f d) ≤
        if d ∈ returnResolvedHistorySet p R then
          (0 : ℝ) else returnGapMass μ d := by
    by_cases hd : (∑ i : Fin p, (d i + 1)) ≤ R
    · have hm : d ∈ returnResolvedHistorySet p R :=
        (returnResolvedHistorySet_mem_iff p R d).2 hd
      simp only [if_pos hd, if_pos hm, le_refl]
    · have hm : d ∉ returnResolvedHistorySet p R :=
        fun h => hd ((returnResolvedHistorySet_mem_iff p R d).1 h)
      simpa only [if_neg hd, if_neg hm] using hfle d
  calc
    (∑' d : ReturnGapTuple p,
      if (∑ i : Fin p, (d i + 1)) ≤ R then
        (0 : ℝ) else f d) ≤
      (∑' d : ReturnGapTuple p,
        if d ∈ returnResolvedHistorySet p R then
          (0 : ℝ) else returnGapMass μ d) :=
      hf.tsum_le_tsum hpoint hg
    _ = returnShortageMass μ p R :=
      returnUnresolvedHistory_tsum_eq_shortage μ p R

/-- A return word with a fixed right zero tail is a subcylinder of
its completed predecessor word. -/
private theorem returnFinitePastTail_le_parent
    (μ : BlockFamily Bool) {p : ℕ}
    (d : ReturnGapTuple p) (R : ℕ) :
    returnGapRightTailMass μ d R ≤ returnGapMass μ d := by
  have hsplit := returnGap_forward_finite μ d R
  have hsum :
      0 ≤ ∑ r ∈ Finset.range R, returnGapMass μ (Fin.snoc d r) :=
    Finset.sum_nonneg (fun r _ => returnGapMass_nonneg μ (Fin.snoc d r))
  linarith

/-- An exact next-hit cylinder is a subcylinder of its completed
predecessor word. -/
private theorem returnFinitePastHit_le_parent
    (μ : BlockFamily Bool) {p : ℕ}
    (d : ReturnGapTuple p) (r : ℕ) :
    returnGapMass μ (Fin.snoc d r) ≤ returnGapMass μ d := by
  have hsplit := returnGap_forward_finite μ d (r + 1)
  have hsingle :
      returnGapMass μ (Fin.snoc d r) ≤
        ∑ k ∈ Finset.range (r + 1),
          returnGapMass μ (Fin.snoc d k) := by
    apply Finset.single_le_sum (f := fun k => returnGapMass μ (Fin.snoc d k))
    · intro k _
      exact returnGapMass_nonneg μ (Fin.snoc d k)
    · exact Finset.mem_range.mpr (Nat.lt_succ_self r)
  have htail := (returnGapRightTail_le μ d (r + 1)).1
  linarith

/-- The omitted exact predecessors in a fixed capped-history and bit
fiber are bounded by the shortage; Kamae (1973), (4.20)–(4.24), C12 §5. -/
theorem returnOmittedCappedHistoryMass_le_shortage
    (μ : BlockFamily Bool) (p K A T : ℕ)
    (a : Fin A) (v : Fin p → Fin (K + 1)) (b : Bool) :
    (∑' d : ReturnGapTuple p,
      if (∑ i : Fin p, (d i + 1)) ≤ T - (a.val + 1) then
        (0 : ℝ)
      else if returnGapCapTuple K d = v then
        if b then returnGapMass μ (Fin.snoc d a.val)
        else returnGapRightTailMass μ d (a.val + 1)
      else 0) ≤
        returnShortageMass μ p (T - (a.val + 1)) := by
  classical
  refine returnOmittedHistoryMass_le_shortage μ p (T - (a.val + 1))
    (fun d => if returnGapCapTuple K d = v then
      if b then returnGapMass μ (Fin.snoc d a.val)
      else returnGapRightTailMass μ d (a.val + 1)
      else 0) ?_ ?_
  · intro d
    by_cases hv : returnGapCapTuple K d = v
    · cases b with
      | false =>
          simpa [hv] using (returnGapRightTail_le μ d (a.val + 1)).1
      | true =>
          simpa [hv] using returnGapMass_nonneg μ (Fin.snoc d a.val)
    · simp only [if_neg hv]
      exact le_rfl
  · intro d
    by_cases hv : returnGapCapTuple K d = v
    · cases b with
      | false =>
          simpa [hv] using
            returnFinitePastTail_le_parent μ d (a.val + 1)
      | true =>
          simpa [hv] using returnFinitePastHit_le_parent μ d a.val
    · simp only [if_neg hv]
      exact returnGapMass_nonneg μ d

/-- Every age a+1 at most A admits the common shortage bound
at horizon T-A; Kamae (1973), C12 §5. -/
theorem returnOmittedCappedHistoryMass_le_uniform
    (μ : BlockFamily Bool) (p K A T : ℕ)
    (_hAT : A ≤ T)
    (a : Fin A) (v : Fin p → Fin (K + 1)) (b : Bool) :
    (∑' d : ReturnGapTuple p,
      if (∑ i : Fin p, (d i + 1)) ≤ T - (a.val + 1) then
        (0 : ℝ)
      else if returnGapCapTuple K d = v then
        if b then returnGapMass μ (Fin.snoc d a.val)
        else returnGapRightTailMass μ d (a.val + 1)
      else 0) ≤ returnShortageMass μ p (T - A) := by
  calc
    _ ≤ returnShortageMass μ p (T - (a.val + 1)) :=
      returnOmittedCappedHistoryMass_le_shortage μ p K A T a v b
    _ ≤ returnShortageMass μ p (T - A) :=
      (returnShortageMass_antitone μ p) (by omega)

/-- The quantitative scanner/cylinder comparison required in C12 §5.
Keeping this interface explicit separates the finite-cylinder bridge from
the analytical convergence argument. -/
private def returnFinitePastErrorBound
    (μ : BlockFamily Bool) (p K A : ℕ) : Prop :=
  ∀ T : ℕ, A ≤ T →
    ∀ qb : ReturnAgeAtom p K A × Bool,
      |returnFiniteHistoryJoint μ T p K A qb -
        returnAgeHistoryJoint μ p K A qb| ≤
        (A : ℝ) * returnShortageMass μ p (T - A)

/-- Once the quantitative cylinder comparison is available, each
finite scanner entry converges to the age/history cylinder sum.
This is the continuity reduction in C12 §5. -/
private theorem returnFiniteHistoryJoint_tendsto_of_bound
    (μ : BlockFamily Bool) (p K A : ℕ)
    (hBound : returnFinitePastErrorBound μ p K A)
    (qb : ReturnAgeAtom p K A × Bool) :
    Tendsto (fun T => returnFiniteHistoryJoint μ T p K A qb)
      atTop (𝓝 (returnAgeHistoryJoint μ p K A qb)) := by
  have hmajor :
      Tendsto (fun R : ℕ => (A : ℝ) * returnShortageMass μ p R)
        atTop (𝓝 0) := by
    have hconstant :
        Tendsto (fun _ : ℕ => (A : ℝ)) atTop (𝓝 (A : ℝ)) :=
      tendsto_const_nhds
    simpa only [mul_zero] using
      hconstant.mul (returnShortageMass_tendsto_zero μ p)
  have hshift :
      Tendsto
        (fun R : ℕ => returnFiniteHistoryJoint μ (R + A) p K A qb)
        atTop (𝓝 (returnAgeHistoryJoint μ p K A qb)) := by
    have hpoint (R : ℕ) :
        ‖returnFiniteHistoryJoint μ (R + A) p K A qb -
            returnAgeHistoryJoint μ p K A qb‖ ≤
          (A : ℝ) * returnShortageMass μ p R := by
      have hAT : A ≤ R + A := by omega
      have hsub : R + A - A = R := by omega
      have h := hBound (R + A) hAT qb
      simpa only [Real.norm_eq_abs, hsub] using h
    have hnorm :
        Tendsto
          (fun R : ℕ =>
            ‖returnFiniteHistoryJoint μ (R + A) p K A qb -
              returnAgeHistoryJoint μ p K A qb‖)
          atTop (𝓝 0) :=
      squeeze_zero (fun R => norm_nonneg _) hpoint hmajor
    exact tendsto_iff_norm_sub_tendsto_zero.mpr hnorm
  exact (tendsto_add_atTop_iff_nat
    (f := fun T : ℕ => returnFiniteHistoryJoint μ T p K A qb) A).1
      hshift

/-- Entrywise comparison and finite Shannon continuity imply convergence
of the scanner conditional entropy; C12 §5. -/
private theorem returnFiniteHistoryConditionalEntropy_tendsto_of_bound
    (μ : BlockFamily Bool) (p K A : ℕ)
    (hBound : returnFinitePastErrorBound μ p K A) :
    Tendsto (fun T =>
      returnFiniteHistoryConditionalEntropy μ T p K A)
      atTop (𝓝 (returnAgeConditionalEntropy μ p K A)) := by
  change Tendsto
    (fun T => finiteConditionalEntropy
      (returnFiniteHistoryJoint μ T p K A))
    atTop (𝓝 (finiteConditionalEntropy
      (returnAgeHistoryJoint μ p K A)))
  exact finiteConditionalEntropy_entrywise_tendsto
    (fun T => returnFiniteHistoryJoint μ T p K A)
    (returnAgeHistoryJoint μ p K A)
    (fun qb => returnFiniteHistoryJoint_tendsto_of_bound
      μ p K A hBound qb)

/-- Conditional on the finite-cylinder comparison, the entropy-rate
lower bound follows from data processing and finite-table continuity;
Kamae (1973), (4.24), and C12 §5. -/
private theorem returnEntropyRate_le_ageConditionalEntropy_of_bound
    (μ : BlockFamily Bool) (p K A : ℕ)
    (hBound : returnFinitePastErrorBound μ p K A) :
    μ.entropyRate ≤ returnAgeConditionalEntropy μ p K A := by
  have hle (T : ℕ) :
      μ.entropyRate ≤
        returnFiniteHistoryConditionalEntropy μ T p K A := by
    calc
      μ.entropyRate ≤
          μ.blockEntropy (T + 1) - μ.blockEntropy T :=
        entropyRate_le_increment μ T
      _ = returnBinaryPastConditionalEntropy μ T :=
        (returnBinaryPastConditionalEntropy_eq_increment μ T).symm
      _ ≤ returnFiniteHistoryConditionalEntropy μ T p K A :=
        returnBinaryPastEntropy_le_finiteHistory μ T p K A
  exact ge_of_tendsto
    (returnFiniteHistoryConditionalEntropy_tendsto_of_bound
      μ p K A hBound)
    (Filter.Eventually.of_forall hle)

/-- Each finite scanner entry is within A times the shortage of the
infinite age/history cylinder table; Kamae (1973), (4.24), C12 §5. -/
theorem returnFiniteHistoryJoint_error_le
    (μ : BlockFamily Bool) (p K A T : ℕ)
    (hAT : A ≤ T) (qb : ReturnAgeAtom p K A × Bool) :
    |returnFiniteHistoryJoint μ T p K A qb -
      returnAgeHistoryJoint μ p K A qb| ≤
      (A : ℝ) * returnShortageMass μ p (T - A) := by
  classical
  have hS0 : 0 ≤ returnShortageMass μ p (T - A) :=
    returnShortageMass_nonneg μ p (T - A)
  rcases qb with ⟨q, b⟩
  rcases q with _ | ⟨a, v⟩
  · have hj :
        returnFiniteHistoryJoint μ T p K A (none, b) =
          ∑ x : Fin T → Bool,
            if returnFiniteHistoryPartition T p K A x = none then
              μ.law (T + 1) (Fin.snoc x b) else 0 := by
      unfold returnFiniteHistoryJoint
      refine Finset.sum_congr rfl (fun x _ => ?_)
      by_cases h : returnFiniteHistoryPartition T p K A x = none <;>
        simp [h]
    have ht :
        returnAgeHistoryJoint μ p K A (none, b) =
          if b then returnZerosThenOneMass μ A
          else returnAllZeroMass μ (A + 1) := by
      cases b <;> rfl
    rw [hj, returnFiniteHistory_none_mass μ T p K A hAT b, ht,
      sub_self, abs_zero]
    exact mul_nonneg (Nat.cast_nonneg A) hS0
  · have hA : (1 : ℝ) ≤ (A : ℝ) := by
      exact_mod_cast Nat.one_le_of_lt a.isLt
    have hj :
        returnFiniteHistoryJoint μ T p K A (some (a, v), b) =
          ∑ x : Fin T → Bool,
            if returnFiniteHistoryPartition T p K A x = some (a, v) then
              μ.law (T + 1) (Fin.snoc x b) else 0 := by
      unfold returnFiniteHistoryJoint
      refine Finset.sum_congr rfl (fun x _ => ?_)
      by_cases h : returnFiniteHistoryPartition T p K A x = some (a, v) <;>
        simp [h]
    have ht :
        returnAgeHistoryJoint μ p K A (some (a, v), b) =
          ∑' d : ReturnGapTuple p,
            if returnGapCapTuple K d = v then
              (if b then returnGapMass μ (Fin.snoc d a.val)
               else returnGapRightTailMass μ d (a.val + 1))
            else 0 := by
      cases b
      · refine tsum_congr (fun d => ?_)
        by_cases hd : returnGapCapTuple K d = v <;> simp [hd]
      · refine tsum_congr (fun d => ?_)
        by_cases hd : returnGapCapTuple K d = v <;> simp [hd]
    calc
      |returnFiniteHistoryJoint μ T p K A (some (a, v), b) -
          returnAgeHistoryJoint μ p K A (some (a, v), b)| ≤
          returnShortageMass μ p (T - (a.val + 1)) := by
        rw [hj, ht]
        exact returnFiniteHistory_some_error_le μ T p K A hAT a v b
      _ ≤ returnShortageMass μ p (T - A) :=
        (returnShortageMass_antitone μ p) (by omega)
      _ ≤ (A : ℝ) * returnShortageMass μ p (T - A) :=
        le_mul_of_one_le_left hS0 hA

private theorem returnFinitePastErrorBound_holds
    (μ : BlockFamily Bool) (p K A : ℕ) :
    returnFinitePastErrorBound μ p K A :=
  fun T hAT qb => returnFiniteHistoryJoint_error_le μ p K A T hAT qb

/-- Every fixed entry of the finite scanner table converges to the
age/history cylinder table; C12 §5. -/
theorem returnFiniteHistoryJoint_tendsto
    (μ : BlockFamily Bool) (p K A : ℕ)
    (qb : ReturnAgeAtom p K A × Bool) :
    Tendsto (fun T => returnFiniteHistoryJoint μ T p K A qb)
      atTop (𝓝 (returnAgeHistoryJoint μ p K A qb)) :=
  returnFiniteHistoryJoint_tendsto_of_bound μ p K A
    (returnFinitePastErrorBound_holds μ p K A) qb

/-- The finite scanner conditional entropies converge to the
age/history conditional entropy; C12 §5. -/
theorem returnFiniteHistoryConditionalEntropy_tendsto
    (μ : BlockFamily Bool) (p K A : ℕ) :
    Tendsto (fun T => returnFiniteHistoryConditionalEntropy μ T p K A)
      atTop (𝓝 (returnAgeConditionalEntropy μ p K A)) :=
  returnFiniteHistoryConditionalEntropy_tendsto_of_bound μ p K A
    (returnFinitePastErrorBound_holds μ p K A)

/-- A finite age/history partition cannot outperform the full binary
past; Kamae (1973), (4.24), C12 §5. -/
theorem returnEntropyRate_le_ageConditionalEntropy
    (μ : BlockFamily Bool) (p K A : ℕ) :
    μ.entropyRate ≤ returnAgeConditionalEntropy μ p K A :=
  returnEntropyRate_le_ageConditionalEntropy_of_bound μ p K A
    (returnFinitePastErrorBound_holds μ p K A)

end Agafonov.Kamae1973

#print axioms Agafonov.Kamae1973.returnFiniteHistoryJoint_is_coarsening
#print axioms Agafonov.Kamae1973.returnBinaryPastConditionalEntropy_eq_increment
#print axioms Agafonov.Kamae1973.returnFiniteHistoryJoint_normalized
#print axioms Agafonov.Kamae1973.returnBinaryPastEntropy_le_finiteHistory

#print axioms Agafonov.Kamae1973.returnFinitePast_suffix_cylinder
#print axioms Agafonov.Kamae1973.returnOmittedHistoryMass_le_shortage
#print axioms Agafonov.Kamae1973.returnOmittedCappedHistoryMass_le_shortage
#print axioms Agafonov.Kamae1973.returnOmittedCappedHistoryMass_le_uniform
#print axioms Agafonov.Kamae1973.returnFiniteHistoryJoint_error_le
#print axioms Agafonov.Kamae1973.returnFiniteHistoryJoint_tendsto
#print axioms Agafonov.Kamae1973.returnFiniteHistoryConditionalEntropy_tendsto
#print axioms Agafonov.Kamae1973.returnEntropyRate_le_ageConditionalEntropy
