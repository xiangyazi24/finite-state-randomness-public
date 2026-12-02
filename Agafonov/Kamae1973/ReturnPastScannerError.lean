import Agafonov.Kamae1973.ReturnPastScannerMass
import Mathlib.Data.List.OfFn
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Tactic.Linarith

/-!
# The finite-past scanner error

The finite scanner's star cell is a zero-suffix cylinder. For each
non-star cell, complete predecessor histories are enumerated by finite
return words, and the remaining mass is bounded by a backward-return
shortage. This is the finite-cylinder comparison of Kamae (1973),
Lemma 4.2 and (4.24), expanded in the cold proof, section 5.
-/

namespace Agafonov.Kamae1973

open scoped BigOperators

private theorem returnScanner_age_bit {T A : ℕ} (hAT : A ≤ T)
    (x : Fin T → Bool) (a : Fin A) :
    returnPastBit x (a.val + 1) =
      x ⟨T - (a.val + 1), by omega⟩ := by
  have ha : 0 < a.val + 1 ∧ a.val + 1 ≤ T := by omega
  simp [returnPastBit, ha]

/-- The filter defining the latest age is empty exactly when every
tested age is a zero. Kamae (1973), (4.24), C12 §5. -/
private theorem returnScanner_latest_none_iff_bits {T A : ℕ}
    (x : Fin T → Bool) :
    returnPastLatestAge T A x = none ↔
      ∀ a : Fin A, returnPastBit x (a.val + 1) = false := by
  classical
  let s : Finset (Fin A) :=
    Finset.univ.filter
      (fun a => returnPastBit x (a.val + 1) = true)
  have hdef :
      returnPastLatestAge T A x =
        if h : s.Nonempty then some (s.min' h) else none := rfl
  rw [hdef]
  constructor
  · intro hn a
    by_cases hb : returnPastBit x (a.val + 1) = true
    · have hs : s.Nonempty := by
        refine ⟨a, ?_⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ a, hb⟩
      simp [hs] at hn
    · cases hbit : returnPastBit x (a.val + 1) with
      | false => rfl
      | true => exact False.elim (hb hbit)
  · intro hz
    have hs : ¬ s.Nonempty := by
      rintro ⟨a, ha⟩
      have hbit : returnPastBit x (a.val + 1) = true :=
        (Finset.mem_filter.mp ha).2
      rw [hz a] at hbit
      contradiction
    simp [hs]

private theorem returnScanner_zero_suffix_iff {T A : ℕ}
    (hAT : A ≤ T) (x : Fin T → Bool) :
    ((List.ofFn x).drop (T - A) = List.replicate A false) ↔
      ∀ j : Fin A,
        x ⟨T - A + j.val, by omega⟩ = false := by
  constructor
  · intro hw j
    have hj : j.val < ((List.ofFn x).drop (T - A)).length := by
      simp only [List.length_drop, List.length_ofFn]
      omega
    have hval :
        ((List.ofFn x).drop (T - A))[j.val]'hj = false := by
      simp [hw]
    simpa only [List.getElem_drop, List.getElem_ofFn] using hval
  · intro hz
    apply List.ext_getElem
    · simp only [List.length_drop, List.length_ofFn, List.length_replicate]
      omega
    · intro j _ hj
      have hjA : j < A := by
        simpa only [List.length_replicate] using hj
      have hval := hz ⟨j, hjA⟩
      simpa only [List.getElem_drop, List.getElem_ofFn,
        List.getElem_replicate] using hval

private theorem returnScanner_ages_eq_suffix {T A : ℕ}
    (hAT : A ≤ T) (x : Fin T → Bool) :
    (∀ a : Fin A, returnPastBit x (a.val + 1) = false) ↔
      ∀ j : Fin A,
        x ⟨T - A + j.val, by omega⟩ = false := by
  constructor
  · intro hz j
    let a : Fin A := ⟨A - (j.val + 1), by omega⟩
    have hval := hz a
    rw [returnScanner_age_bit hAT x a] at hval
    have heq :
        (⟨T - (a.val + 1), by omega⟩ : Fin T) =
          ⟨T - A + j.val, by omega⟩ := by
      apply Fin.ext
      dsimp [a]
      omega
    rw [heq] at hval
    exact hval
  · intro hz a
    let j : Fin A := ⟨A - (a.val + 1), by omega⟩
    rw [returnScanner_age_bit hAT x a]
    have heq :
        (⟨T - (a.val + 1), by omega⟩ : Fin T) =
          ⟨T - A + j.val, by omega⟩ := by
      apply Fin.ext
      dsimp [j]
      omega
    rw [heq]
    exact hz j

/-- No one among the last A bits: the window ends in A zeros.
Kamae (1973), (4.24), C12 §5. -/
theorem returnPastLatestAge_eq_none_iff {T A : ℕ} (hAT : A ≤ T)
    (x : Fin T → Bool) :
    returnPastLatestAge T A x = none ↔
      (List.ofFn x).drop (T - A) = List.replicate A false := by
  exact (returnScanner_latest_none_iff_bits x).trans
    ((returnScanner_ages_eq_suffix hAT x).trans
      (returnScanner_zero_suffix_iff hAT x).symm)

private theorem returnScanner_partition_none_iff
    (T p K A : ℕ) (x : Fin T → Bool) :
    returnFiniteHistoryPartition T p K A x = none ↔
      returnPastLatestAge T A x = none := by
  cases h : returnPastLatestAge T A x with
  | none => simp [returnFiniteHistoryPartition, h]
  | some a => simp [returnFiniteHistoryPartition, h]

private theorem returnScanner_snoc_zeros (A : ℕ) :
    Fin.snoc (fun _ : Fin A => false) false =
      (fun _ : Fin (A + 1) => false) := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp
  · simp

private theorem returnScanner_snoc_final_one (A : ℕ) :
    Fin.snoc (fun _ : Fin A => false) true =
      (fun i : Fin (A + 1) => decide (i.val = A)) := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp
  · simp [Nat.ne_of_lt j.isLt]

/-- The scanner's residual atom has exactly the all-zero window mass.
Kamae (1973), (4.14) and (4.24), C12 §5. -/
theorem returnFiniteHistory_none_mass (μ : BlockFamily Bool)
    (T p K A : ℕ) (hAT : A ≤ T) (b : Bool) :
    (∑ x : Fin T → Bool,
      if returnFiniteHistoryPartition T p K A x = none then
        μ.law (T + 1) (Fin.snoc x b) else 0) =
      if b then returnZerosThenOneMass μ A
      else returnAllZeroMass μ (A + 1) := by
  classical
  have hpart (x : Fin T → Bool) :
      returnFiniteHistoryPartition T p K A x = none ↔
        (List.ofFn x).drop (T - A) = List.replicate A false :=
    (returnScanner_partition_none_iff T p K A x).trans
      (returnPastLatestAge_eq_none_iff hAT x)
  calc
    (∑ x : Fin T → Bool,
        if returnFiniteHistoryPartition T p K A x = none then
          μ.law (T + 1) (Fin.snoc x b) else 0) =
      ∑ x : Fin T → Bool,
        if (List.ofFn x).drop (T - A) = List.replicate A false then
          μ.law (T + 1) (Fin.snoc x b) else 0 := by
      apply Finset.sum_congr rfl
      intro x _
      by_cases h : returnFiniteHistoryPartition T p K A x = none
      · rw [if_pos h, if_pos ((hpart x).1 h)]
      · rw [if_neg h, if_neg (fun h' => h ((hpart x).2 h'))]
    _ = μ.law (A + 1) (Fin.snoc (fun _ : Fin A => false) b) := by
      simpa only [List.ofFn_const] using
        (returnPastWindow_suffix_sum μ hAT
          (fun _ : Fin A => false) b)
    _ = if b then returnZerosThenOneMass μ A
        else returnAllZeroMass μ (A + 1) := by
      cases b with
      | false =>
          simp only [Bool.false_eq_true, if_false, returnAllZeroMass]
          rw [returnScanner_snoc_zeros]
      | true =>
          rw [if_pos rfl]
          unfold returnZerosThenOneMass
          rw [returnScanner_snoc_final_one]

/-- Appending a bit to a finite vector appends the same bit to its
list representation. -/
private theorem returnScanner_list_snoc {n : ℕ}
    (w : Fin n → Bool) (b : Bool) :
    List.ofFn (Fin.snoc w b) = List.ofFn w ++ [b] := by
  rw [List.ofFn_succ_last]
  simp only [Fin.snoc_castSucc, Fin.snoc_last]

/-- A length-changing equality of list presentations gives an
equality of stationary cylinder masses, with no rewriting inside an
indexed law. -/
private theorem returnScanner_law_of_list
    (μ : BlockFamily Bool) {m n : ℕ}
    (u : Fin m → Bool) (v : Fin n → Bool)
    (h : List.ofFn u = List.ofFn v) :
    μ.law m u = μ.law n v := by
  have hlen : m = n := by
    have hlength := congrArg List.length h
    simpa only [List.length_ofFn] using hlength
  subst n
  have huv : u = v := List.ofFn_injective h
  rw [huv]

/-- Present bit appended to a right-tail word, as a cylinder mass.
Kamae (1973), Lemma 4.2, (4.20), C12 §5. -/
theorem returnGapRightTail_snoc_mass (μ : BlockFamily Bool) {p : ℕ}
    (d : ReturnGapTuple p) (a : ℕ) (b : Bool) :
    μ.law (returnGapWordLength d + a + 1)
        (Fin.snoc (returnGapRightTailWord d a) b) =
      if b then returnGapMass μ (Fin.snoc d a)
      else returnGapRightTailMass μ d (a + 1) := by
  classical
  cases b with
  | false =>
      change
        μ.law (returnGapWordLength d + a + 1)
            (Fin.snoc (returnGapRightTailWord d a) false) =
          μ.law (returnGapWordLength d + (a + 1))
            (returnGapRightTailWord d (a + 1))
      apply returnScanner_law_of_list
      simp only [returnScanner_list_snoc, returnGapRightTailWord_list,
        List.replicate_succ', List.append_assoc]
  | true =>
      change
        μ.law (returnGapWordLength d + a + 1)
            (Fin.snoc (returnGapRightTailWord d a) true) =
          μ.law (returnGapWordLength (Fin.snoc d a))
            (returnGapWord (Fin.snoc d a))
      apply returnScanner_law_of_list
      simp only [returnScanner_list_snoc, returnGapRightTailWord_list,
        returnGapWord_snoc, List.append_assoc]

/-- The cylinder of an exact next gap lies inside its completed
predecessor cylinder; Kamae (1973), Lemma 4.2, (4.20). -/
private theorem returnScanner_hit_le_parent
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

private theorem returnScanner_tail_le_parent
    (μ : BlockFamily Bool) {p : ℕ}
    (d : ReturnGapTuple p) (R : ℕ) :
    returnGapRightTailMass μ d R ≤ returnGapMass μ d := by
  have hsplit := returnGap_forward_finite μ d R
  have hsum :
      0 ≤ ∑ r ∈ Finset.range R, returnGapMass μ (Fin.snoc d r) :=
    Finset.sum_nonneg (fun r _ => returnGapMass_nonneg μ (Fin.snoc d r))
  linarith

/-- The mass of a cap-selected stationary-time age/bit cylinder. -/
private noncomputable def returnScannerAtomMass
    (μ : BlockFamily Bool) {p : ℕ} (K r : ℕ)
    (v : Fin p → Fin (K + 1)) (b : Bool)
    (d : ReturnGapTuple p) : ℝ :=
  if returnGapCapTuple K d = v then
    if b then returnGapMass μ (Fin.snoc d r)
    else returnGapRightTailMass μ d (r + 1)
  else 0

/-- Every cap-selected atom mass lies between zero and its completed
predecessor mass, as in Kamae (1973), (4.20). -/
private theorem returnScannerAtomMass_bounds
    (μ : BlockFamily Bool) {p : ℕ} (K r : ℕ)
    (v : Fin p → Fin (K + 1)) (b : Bool) (d : ReturnGapTuple p) :
    0 ≤ returnScannerAtomMass μ K r v b d ∧
      returnScannerAtomMass μ K r v b d ≤ returnGapMass μ d := by
  unfold returnScannerAtomMass
  by_cases hv : returnGapCapTuple K d = v
  · simp only [if_pos hv]
    cases b with
    | false =>
        exact ⟨(returnGapRightTail_le μ d (r + 1)).1,
          returnScanner_tail_le_parent μ d (r + 1)⟩
    | true =>
        exact ⟨returnGapMass_nonneg μ (Fin.snoc d r),
          returnScanner_hit_le_parent μ d r⟩
  · simp only [if_neg hv]
    exact ⟨le_rfl, returnGapMass_nonneg μ d⟩

/-- Cap-selected stationary-time history masses are summable by
comparison with completed-return masses. -/
private theorem returnScannerAtomMass_summable
    (μ : BlockFamily Bool) {p : ℕ} (K r : ℕ)
    (v : Fin p → Fin (K + 1)) (b : Bool) :
    Summable (returnScannerAtomMass μ K r v b) := by
  refine Summable.of_nonneg_of_le ?_ ?_ (returnGapMass_summable μ p)
  · intro d
    exact (returnScannerAtomMass_bounds μ K r v b d).1
  · intro d
    exact (returnScannerAtomMass_bounds μ K r v b d).2

/-- Split a nonnegative summable return-history family into the
finite resolved set and its countable complement. -/
private theorem returnScanner_tsum_split
    {α : Type*} [DecidableEq α] (s : Finset α) (f : α → ℝ)
    (hf : Summable f) (h0 : ∀ a, 0 ≤ f a) :
    (∑' a : α, f a) =
      (∑ a ∈ s, f a) +
        ∑' a : α, if a ∈ s then (0 : ℝ) else f a := by
  classical
  have hin :
      Summable (fun a : α => if a ∈ s then f a else 0) := by
    refine Summable.of_nonneg_of_le ?_ ?_ hf
    · intro a
      by_cases ha : a ∈ s
      · simp only [if_pos ha]
        exact h0 a
      · simp only [if_neg ha]
        exact le_rfl
    · intro a
      by_cases ha : a ∈ s
      · simp only [if_pos ha]
        exact le_rfl
      · simp only [if_neg ha]
        exact h0 a
  have hout :
      Summable (fun a : α => if a ∈ s then (0 : ℝ) else f a) := by
    refine Summable.of_nonneg_of_le ?_ ?_ hf
    · intro a
      by_cases ha : a ∈ s
      · simp only [if_pos ha]
        exact le_rfl
      · simp only [if_neg ha]
        exact h0 a
    · intro a
      by_cases ha : a ∈ s
      · simp only [if_pos ha]
        exact h0 a
      · simp only [if_neg ha]
        exact le_rfl
  have hfin :
      (∑' a : α, if a ∈ s then f a else 0) =
        ∑ a ∈ s, f a := by
    calc
      _ = ∑ a ∈ s, (if a ∈ s then f a else 0) :=
        tsum_eq_sum (s := s) (fun a ha => if_neg ha)
      _ = ∑ a ∈ s, f a := by
        apply Finset.sum_congr rfl
        intro a ha
        exact if_pos ha
  calc
    (∑' a : α, f a) =
        ∑' a : α,
          ((if a ∈ s then f a else 0) +
            (if a ∈ s then (0 : ℝ) else f a)) := by
      apply tsum_congr
      intro a
      by_cases ha : a ∈ s <;> simp [ha]
    _ = (∑' a : α, if a ∈ s then f a else 0) +
          (∑' a : α, if a ∈ s then (0 : ℝ) else f a) :=
      hin.tsum_add hout
    _ = (∑ a ∈ s, f a) +
          (∑' a : α, if a ∈ s then (0 : ℝ) else f a) := by
      rw [hfin]

/-- The in-span completed return mass agrees with the finite
normalizing sum in the shortage definition. Kamae (1973), (4.14). -/
private theorem returnScanner_span_mass
    (μ : BlockFamily Bool) (p R : ℕ) :
    (∑ d ∈ returnGapSpanSet p R, returnGapMass μ d) =
      returnGapOneMass μ - returnShortageMass μ p R := by
  classical
  let s : Finset (Fin p → Fin (R + 1)) :=
    (Finset.univ : Finset (Fin p → Fin (R + 1))).filter
      (fun e => (∑ i : Fin p, ((e i).val + 1)) ≤ R)
  let embed : (Fin p → Fin (R + 1)) → ReturnGapTuple p :=
    fun e i => (e i).val
  have hinj : Function.Injective embed := by
    intro v w h
    funext i
    apply Fin.ext
    exact congrFun h i
  have himage :
      (∑ d ∈ s.image embed, returnGapMass μ d) =
        ∑ e ∈ s, returnGapMass μ (embed e) :=
    Finset.sum_image (fun e _ f _ h => hinj h)
  have hfilter :
      (∑ e : Fin p → Fin (R + 1),
        if (∑ i : Fin p, ((e i).val + 1)) ≤ R then
          returnGapMass μ (embed e) else 0) =
        ∑ e ∈ s, returnGapMass μ (embed e) := by
    dsimp [s]
    rw [Finset.sum_filter]
  have hset : returnGapSpanSet p R = s.image embed := rfl
  rw [hset, himage, ← hfilter]
  unfold returnShortageMass
  ring

/-- The mass of completed predecessor tuples outside the finite
physical horizon equals the shortage, C12 §5. -/
private theorem returnScanner_shortage_complement
    (μ : BlockFamily Bool) (p R : ℕ) :
    (∑' d : ReturnGapTuple p,
      if d ∈ returnGapSpanSet p R then (0 : ℝ)
      else returnGapMass μ d) =
      returnShortageMass μ p R := by
  have hsplit :=
    returnScanner_tsum_split (returnGapSpanSet p R)
      (fun d : ReturnGapTuple p => returnGapMass μ d)
      (returnGapMass_summable μ p)
      (fun d => returnGapMass_nonneg μ d)
  rw [returnGapMass_total μ p] at hsplit
  calc
    (∑' d : ReturnGapTuple p,
        if d ∈ returnGapSpanSet p R then (0 : ℝ)
        else returnGapMass μ d) =
        returnGapOneMass μ -
          (∑ d ∈ returnGapSpanSet p R, returnGapMass μ d) := by
      linarith
    _ = returnShortageMass μ p R := by
      rw [returnScanner_span_mass]
      ring

/-- The omitted part of any nonnegative capped-history/bit fiber lies
between zero and the physical-return shortage. -/
private theorem returnScanner_omitted_bounds
    (μ : BlockFamily Bool) {p : ℕ} (K r : ℕ)
    (v : Fin p → Fin (K + 1)) (b : Bool) (R : ℕ) :
    0 ≤ (∑' d : ReturnGapTuple p,
        if d ∈ returnGapSpanSet p R then (0 : ℝ)
        else returnScannerAtomMass μ K r v b d) ∧
      (∑' d : ReturnGapTuple p,
        if d ∈ returnGapSpanSet p R then (0 : ℝ)
        else returnScannerAtomMass μ K r v b d) ≤
          returnShortageMass μ p R := by
  classical
  let s := returnGapSpanSet p R
  let f : ReturnGapTuple p → ℝ := returnScannerAtomMass μ K r v b
  have hf0 (d : ReturnGapTuple p) : 0 ≤ f d :=
    (returnScannerAtomMass_bounds μ K r v b d).1
  have hfle (d : ReturnGapTuple p) : f d ≤ returnGapMass μ d :=
    (returnScannerAtomMass_bounds μ K r v b d).2
  have hzero :
      ∀ d : ReturnGapTuple p,
        0 ≤ (if d ∈ s then (0 : ℝ) else f d) := by
    intro d
    by_cases hd : d ∈ s
    · simp only [if_pos hd]
      exact le_rfl
    · simp only [if_neg hd]
      exact hf0 d
  have hs :
      Summable (fun d : ReturnGapTuple p =>
        if d ∈ s then (0 : ℝ) else f d) := by
    refine Summable.of_nonneg_of_le hzero ?_
      (returnGapMass_summable μ p)
    intro d
    by_cases hd : d ∈ s
    · simp only [if_pos hd]
      exact returnGapMass_nonneg μ d
    · simp only [if_neg hd]
      exact hfle d
  have hp :
      Summable (fun d : ReturnGapTuple p =>
        if d ∈ s then (0 : ℝ) else returnGapMass μ d) := by
    refine Summable.of_nonneg_of_le ?_ ?_
      (returnGapMass_summable μ p)
    · intro d
      by_cases hd : d ∈ s
      · simp only [if_pos hd]
        exact le_rfl
      · simp only [if_neg hd]
        exact returnGapMass_nonneg μ d
    · intro d
      by_cases hd : d ∈ s
      · simp only [if_pos hd]
        exact returnGapMass_nonneg μ d
      · simp only [if_neg hd]
        exact le_rfl
  have hpoint (d : ReturnGapTuple p) :
      (if d ∈ s then (0 : ℝ) else f d) ≤
        (if d ∈ s then (0 : ℝ) else returnGapMass μ d) := by
    by_cases hd : d ∈ s
    · simp only [if_pos hd]
      exact le_rfl
    · simpa only [if_neg hd] using hfle d
  refine ⟨tsum_nonneg hzero, ?_⟩
  calc
    (∑' d : ReturnGapTuple p,
        if d ∈ s then (0 : ℝ) else f d) ≤
        (∑' d : ReturnGapTuple p,
          if d ∈ s then (0 : ℝ) else returnGapMass μ d) :=
      hs.tsum_le_tsum hpoint hp
    _ = returnShortageMass μ p R :=
      returnScanner_shortage_complement μ p R

/-- A scanner cell with a recorded history has the latest-one age
claimed by the cell. -/
private theorem returnScanner_some_latest
    (T p K A : ℕ) (x : Fin T → Bool)
    (a : Fin A) (v : Fin p → Fin (K + 1))
    (h : returnFiniteHistoryPartition T p K A x = some (a, v)) :
    returnPastLatestAge T A x = some a := by
  cases hage : returnPastLatestAge T A x with
  | none =>
      simp [returnFiniteHistoryPartition, hage] at h
  | some c =>
      have hpair :
          (c, returnPastHistoryTuple T p K A x c) = (a, v) := by
        have hs :
            some (c, returnPastHistoryTuple T p K A x c) =
              some (a, v) := by
          simpa only [returnFiniteHistoryPartition, hage] using h
        exact Option.some.inj hs
      have hc : c = a := congrArg Prod.fst hpair
      rw [← hc]

/-- Each present-bit cylinder is bounded by its past cylinder.
Kamae (1973), §1 finite consistency. -/
private theorem returnScanner_snoc_le_prefix
    (μ : BlockFamily Bool) {T : ℕ}
    (x : Fin T → Bool) (b : Bool) :
    μ.law (T + 1) (Fin.snoc x b) ≤ μ.law T x := by
  have hle :
      μ.law (T + 1) (Fin.snoc x b) ≤
        ∑ c : Bool, μ.law (T + 1) (Fin.snoc x c) := by
    apply Finset.single_le_sum (f := fun c => μ.law (T + 1) (Fin.snoc x c))
    · intro c _
      exact μ.nonneg _ _
    · exact Finset.mem_univ b
  exact hle.trans (μ.prefix_consistent T x).le

/-- A found-or-unfound scanner atom differs from its infinite cylinder sum
by at most the shortage at horizon T - (a + 1).
Kamae (1973), (4.24), C12 §5. -/
theorem returnFiniteHistory_some_error_le (μ : BlockFamily Bool)
    (T p K A : ℕ) (hAT : A ≤ T) (a : Fin A)
    (v : Fin p → Fin (K + 1)) (b : Bool) :
    |(∑ x : Fin T → Bool,
        if returnFiniteHistoryPartition T p K A x = some (a, v) then
          μ.law (T + 1) (Fin.snoc x b) else 0) -
      ∑' d : ReturnGapTuple p,
        if returnGapCapTuple K d = v then
          (if b then returnGapMass μ (Fin.snoc d a.val)
           else returnGapRightTailMass μ d (a.val + 1))
        else 0| ≤
      returnShortageMass μ p (T - (a.val + 1)) := by
  classical
  let s := returnGapSpanSet p (T - (a.val + 1))
  let f : ReturnGapTuple p → ℝ :=
    returnScannerAtomMass μ K a.val v b
  let unfound : ℝ :=
    ∑ x : Fin T → Bool,
      if returnFiniteHistoryPartition T p K A x = some (a, v) ∧
          (returnPastAgeChain T x (a.val + 1) p).isNone then
        μ.law (T + 1) (Fin.snoc x b)
      else 0
  let omitted : ℝ :=
    ∑' d : ReturnGapTuple p,
      if d ∈ s then (0 : ℝ) else f d
  have hparts :
      (∑ x : Fin T → Bool,
        if returnFiniteHistoryPartition T p K A x = some (a, v) then
          μ.law (T + 1) (Fin.snoc x b) else 0) =
      (∑ x : Fin T → Bool,
        if returnFiniteHistoryPartition T p K A x = some (a, v) ∧
            (returnPastAgeChain T x (a.val + 1) p).isSome then
          μ.law (T + 1) (Fin.snoc x b) else 0) +
        unfound := by
    dsimp [unfound]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro x _
    by_cases hcell :
        returnFiniteHistoryPartition T p K A x = some (a, v)
    · cases hc : returnPastAgeChain T x (a.val + 1) p with
      | none => simp [hcell]
      | some r => simp [hcell]
    · simp [hcell]
  have hfound :
      (∑ x : Fin T → Bool,
        if returnFiniteHistoryPartition T p K A x = some (a, v) ∧
            (returnPastAgeChain T x (a.val + 1) p).isSome then
          μ.law (T + 1) (Fin.snoc x b) else 0) =
        ∑ d ∈ s, f d := by
    calc
      _ = ∑ d ∈ returnGapSpanSet p (T - (a.val + 1)),
          if returnGapCapTuple K d = v then
            μ.law (returnGapWordLength d + a.val + 1)
              (Fin.snoc (returnGapRightTailWord d a.val) b)
          else 0 :=
        returnFiniteHistory_found_mass μ T p K A hAT a v b
      _ = ∑ d ∈ s, f d := by
        apply Finset.sum_congr rfl
        intro d _
        change
          (if returnGapCapTuple K d = v then
            μ.law (returnGapWordLength d + a.val + 1)
              (Fin.snoc (returnGapRightTailWord d a.val) b)
           else 0) =
          (if returnGapCapTuple K d = v then
            (if b then returnGapMass μ (Fin.snoc d a.val)
             else returnGapRightTailMass μ d (a.val + 1))
           else 0)
        by_cases hv : returnGapCapTuple K d = v
        · simp only [if_pos hv]
          exact returnGapRightTail_snoc_mass μ d a.val b
        · simp only [if_neg hv]
  have hunfound_nonneg : 0 ≤ unfound := by
    dsimp [unfound]
    apply Finset.sum_nonneg
    intro x _
    split_ifs
    · exact μ.nonneg _ _
    · exact le_rfl
  have hunfound_le :
      unfound ≤ returnShortageMass μ p (T - (a.val + 1)) := by
    have hpoint :
        unfound ≤
          (∑ x : Fin T → Bool,
            if returnPastLatestAge T A x = some a ∧
                (returnPastAgeChain T x (a.val + 1) p).isNone then
              μ.law T x else 0) := by
      dsimp [unfound]
      apply Finset.sum_le_sum
      intro x _
      by_cases hx :
          returnFiniteHistoryPartition T p K A x = some (a, v) ∧
            (returnPastAgeChain T x (a.val + 1) p).isNone
      · have hright :
            returnPastLatestAge T A x = some a ∧
              (returnPastAgeChain T x (a.val + 1) p).isNone :=
          ⟨returnScanner_some_latest T p K A x a v hx.1, hx.2⟩
        simp only [if_pos hx, if_pos hright]
        exact returnScanner_snoc_le_prefix μ x b
      · simp only [if_neg hx]
        by_cases hright :
            returnPastLatestAge T A x = some a ∧
              (returnPastAgeChain T x (a.val + 1) p).isNone
        · simp only [if_pos hright]
          exact μ.nonneg _ _
        · simp only [if_neg hright]
          exact le_rfl
    exact hpoint.trans
      (returnFiniteHistory_unfound_mass_le μ T p A hAT a)
  have hfs : Summable f :=
    returnScannerAtomMass_summable μ K a.val v b
  have hf0 (d : ReturnGapTuple p) : 0 ≤ f d :=
    (returnScannerAtomMass_bounds μ K a.val v b d).1
  have htarget :
      (∑' d : ReturnGapTuple p, f d) =
        (∑ d ∈ s, f d) + omitted :=
    returnScanner_tsum_split s f hfs hf0
  have homitted :
      0 ≤ omitted ∧
        omitted ≤ returnShortageMass μ p (T - (a.val + 1)) :=
    returnScanner_omitted_bounds μ K a.val v b (T - (a.val + 1))
  have hdiff :
      (∑ x : Fin T → Bool,
        if returnFiniteHistoryPartition T p K A x = some (a, v) then
          μ.law (T + 1) (Fin.snoc x b) else 0) -
        (∑' d : ReturnGapTuple p, f d) = unfound - omitted := by
    rw [hparts, hfound, htarget]
    ring
  change
    |(∑ x : Fin T → Bool,
        if returnFiniteHistoryPartition T p K A x = some (a, v) then
          μ.law (T + 1) (Fin.snoc x b) else 0) -
      (∑' d : ReturnGapTuple p, f d)| ≤
        returnShortageMass μ p (T - (a.val + 1))
  rw [hdiff]
  apply abs_le.mpr
  constructor
  · linarith [hunfound_nonneg, hunfound_le, homitted.1, homitted.2]
  · linarith [hunfound_nonneg, hunfound_le, homitted.1, homitted.2]

end Agafonov.Kamae1973

#print axioms Agafonov.Kamae1973.returnPastLatestAge_eq_none_iff
#print axioms Agafonov.Kamae1973.returnFiniteHistory_none_mass
#print axioms Agafonov.Kamae1973.returnGapRightTail_snoc_mass
#print axioms Agafonov.Kamae1973.returnFiniteHistory_some_error_le
