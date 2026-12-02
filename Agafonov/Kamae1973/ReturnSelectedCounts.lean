import Agafonov.Kamae1973.ReturnGapWords
import Agafonov.Kamae1973.SpliceDefinitions
import Agafonov.Kamae1973.ErgodicBlockPainting
import Agafonov.Kamae1973.CappedGapGeometry
import Agafonov.Kamae1973.SelectorCounts

/-!
# Exact counts at selected positions

Return words encode successive positive gaps, and occurrences of such
words starting below a physical cutoff correspond exactly to gap tuples
starting below the associated selected cutoff. This is the finite
counting step in Kamae (1973), Lemma 4.2, pp. 142–143, and in the
proof of the induced-profile statement, §3.1–3.3.
-/

namespace Agafonov.Kamae1973

open Filter Topology
open scoped BigOperators

/-- The number of selected positions strictly below a physical cutoff,
as in Kamae (1973), Lemma 4.2, p. 143. -/
noncomputable def returnSelectedCount (τ : ℕ → ℕ) (N : ℕ) : ℕ :=
  countBelow (Set.range τ) N

/-- The image of the physical cutoff set under the selected clock,
as in Kamae (1973), Lemma 4.2, p. 143. -/
def returnSelectedCutoffs (τ : ℕ → ℕ)
    (S : Set ℕ) : Set ℕ :=
  returnSelectedCount τ '' S

/-- The excess return lengths after the selected index j, as in
Kamae (1973), equation (4.20). -/
def selectorReturnTuple (τ : ℕ → ℕ)
    (j m : ℕ) : ReturnGapTuple m :=
  fun t => selectorGap τ (j + t.val) - 1

/-- The number of occurrences of a prescribed gap tuple among the
first returnSelectedCount τ N selected starts. Kamae (1973), §4.2. -/
noncomputable def selectedGapHitCount (τ : ℕ → ℕ)
    (N : ℕ) {m : ℕ} (d : ReturnGapTuple m) : ℕ := by
  classical
  exact
    ((Finset.range (returnSelectedCount τ N)).filter
      (fun j => selectorReturnTuple τ j m = d)).card

/-- The empirical distribution of exact gap tuples on the selected
clock, with the standard totalized zero-cutoff convention. -/
noncomputable def selectedGapEmpirical (τ : ℕ → ℕ)
    (N : ℕ) {m : ℕ} (d : ReturnGapTuple m) : ℝ :=
  (selectedGapHitCount τ N d : ℝ) /
    (returnSelectedCount τ N : ℝ)

/-- The selected clock is the existing range-indicator one-count
(Kamae 1973, Lemma 4.2, §3.1). -/
theorem returnSelectedCount_eq_rangeOneCount
    (τ : ℕ → ℕ) (N : ℕ) :
    returnSelectedCount τ N = rangeOneCount τ N := by
  classical
  unfold returnSelectedCount countBelow rangeOneCount
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_range]
  exact and_congr_right fun _ => (rangeIndicator_eq_true_iff τ i).symm

private theorem returnCountP_range_filter (p : ℕ → Bool) (N : ℕ) :
    ((Finset.range N).filter fun i => p i = true).card =
      (List.range N).countP p := by
  induction N with
  | zero => simp
  | succ N ih =>
      cases hp : p N <;>
        simp [Finset.range_add_one, Finset.filter_insert, List.range_succ, ih, hp]

private theorem returnWordCount_ofFn_card
    {D : Type*} [DecidableEq D] (x : ℕ → D)
    {n : ℕ} (w : Fin n → D) (N : ℕ) :
    wordCount x (List.ofFn w) N =
      ((Finset.range N).filter (fun i => wordAt x i n = w)).card := by
  classical
  have hpred (i : ℕ) :
      (prefixList (fun j => x (i + j)) n =
        List.ofFn w) ↔ wordAt x i n = w := by
    simp only [prefixList]
    exact List.ofFn_inj
  calc
    wordCount x (List.ofFn w) N =
        (List.range N).countP (fun i => decide (wordAt x i n = w)) := by
      unfold wordCount
      simp only [List.length_ofFn]
      congr 1
      funext i
      exact (decide_eq_decide).2 (hpred i)
    _ = ((Finset.range N).filter (fun i => wordAt x i n = w)).card := by
      rw [← returnCountP_range_filter
        (fun i => decide (wordAt x i n = w)) N]
      congr 1
      ext i
      simp

/-- The number of one-letter true occurrences equals the selected
position count, including at cutoff zero. Kamae (1973), §3.1. -/
theorem returnSelectedCount_eq_wordCount
    (τ : ℕ → ℕ) (N : ℕ) :
    returnSelectedCount τ N =
      wordCount (rangeIndicator τ) [true] N := by
  classical
  have hpred (i : ℕ) :
      (wordAt (rangeIndicator τ) i 1 = (fun _ => true)) ↔
        rangeIndicator τ i = true := by
    constructor
    · intro h
      have hi := congrFun h (0 : Fin 1)
      simpa [wordAt] using hi
    · intro h
      funext t
      have ht : t = (0 : Fin 1) := Subsingleton.elim _ _
      subst t
      simpa [wordAt] using h
  calc
    returnSelectedCount τ N = rangeOneCount τ N :=
      returnSelectedCount_eq_rangeOneCount τ N
    _ = ((Finset.range N).filter
        (fun i => wordAt (rangeIndicator τ) i 1 = fun _ => true)).card := by
      unfold rangeOneCount
      congr 1
      ext i
      simp only [Finset.mem_filter, Finset.mem_range]
      exact and_congr_right fun _ => (hpred i).symm
    _ = wordCount (rangeIndicator τ) [true] N := by
      have h := returnWordCount_ofFn_card (rangeIndicator τ)
        (fun _ : Fin 1 => true) N
      have hlist : List.ofFn (fun _ : Fin 1 => true) = [true] := by
        simp
      rw [hlist] at h
      exact h.symm

/-- The number of selected positions cannot exceed the physical cutoff.
This is the elementary clock inequality in Kamae (1973), §3.1. -/
theorem returnSelectedCount_le (τ : ℕ → ℕ) (N : ℕ) :
    returnSelectedCount τ N ≤ N := by
  rw [returnSelectedCount_eq_rangeOneCount]
  exact rangeOneCount_le τ N

/-- Strictly below τ j there are exactly j selected positions.
This is the strict cutoff convention of Kamae (1973), §3.1. -/
theorem returnSelectedCount_at_image (τ : ℕ → ℕ)
    (hτ : StrictMono τ) (j : ℕ) :
    returnSelectedCount τ (τ j) = j := by
  rw [returnSelectedCount_eq_rangeOneCount]
  exact rangeIndicator_count_below hτ j

/-- The selected clock diverges for any strictly increasing selector,
as in the finite return-time identification of Kamae (1973), §3.1. -/
theorem returnSelectedCount_tendsto_atTop
    (τ : ℕ → ℕ) (hτ : StrictMono τ) :
    Tendsto (returnSelectedCount τ) atTop atTop := by
  have hfun : returnSelectedCount τ = rangeOneCount τ :=
    funext (returnSelectedCount_eq_rangeOneCount τ)
  rw [hfun]
  exact rangeOneCount_tendsto_atTop τ hτ

/-- Undoing the subtraction by one in an exact selector gap recovers
the strictly positive physical gap (Kamae 1973, §3.1). -/
theorem selectorReturnTuple_gap (τ : ℕ → ℕ)
    (hτ : StrictMono τ) (j m : ℕ) (t : Fin m) :
    selectorGap τ (j + t.val) =
      (selectorReturnTuple τ j m) t + 1 := by
  unfold selectorReturnTuple
  have hpos := selectorGap_pos τ hτ (j + t.val)
  omega

/-- Truncating the positive gaps in the return tuple agrees with the
selected capped-gap sequence (Kamae 1973, §3.1). -/
theorem selectorReturnTuple_cap (τ : ℕ → ℕ)
    (hτ : StrictMono τ) (L j m : ℕ) :
    returnGapCapTuple L (selectorReturnTuple τ j m) =
      wordAt (cappedGap τ L) j m := by
  funext t
  apply Fin.ext
  change min ((selectorReturnTuple τ j m) t + 1) L =
    min (selectorGap τ (j + t.val)) L
  rw [← selectorReturnTuple_gap τ hτ j m t]

private theorem returnGapPrefix_zero
    {m : ℕ} (d : ReturnGapTuple m) :
    returnGapPrefix d (0 : Fin (m + 1)) = 0 := by
  simp [returnGapPrefix]

private theorem returnGapPrefix_step
    {m : ℕ} (d : ReturnGapTuple m) (t : ℕ) (ht : t < m) :
    returnGapPrefix d ⟨t + 1, by omega⟩ =
      returnGapPrefix d ⟨t, by omega⟩ +
        d ⟨t, ht⟩ + 1 := by
  classical
  let u : Fin m := ⟨t, ht⟩
  have hterm (i : Fin m) :
      (if i.val < t + 1 then d i + 1 else 0) =
        (if i.val < t then d i + 1 else 0) +
          (if i = u then d i + 1 else 0) := by
    by_cases hi : i.val < t
    · have hi' : i.val < t + 1 := by omega
      have hne : i ≠ u := by
        intro heq
        have he := congrArg Fin.val heq
        dsimp [u] at he
        omega
      simp [hi, hi', hne]
    · by_cases he : i.val = t
      · have hieq : i = u := Fin.ext he
        subst i
        simp [u]
      · have hi' : ¬ i.val < t + 1 := by omega
        have hne : i ≠ u := by
          intro heq
          have hv := congrArg Fin.val heq
          dsimp [u] at hv
          omega
        simp [hi, hi', hne]
  change
    (∑ i : Fin m, (if i.val < t + 1 then d i + 1 else 0)) =
      (∑ i : Fin m, (if i.val < t then d i + 1 else 0)) + d u + 1
  calc
    (∑ i : Fin m, (if i.val < t + 1 then d i + 1 else 0)) =
      ∑ i : Fin m,
        ((if i.val < t then d i + 1 else 0) +
          (if i = u then d i + 1 else 0)) := by
      apply Finset.sum_congr rfl
      intro i _
      exact hterm i
    _ = (∑ i : Fin m, (if i.val < t then d i + 1 else 0)) +
        (∑ i : Fin m, (if i = u then d i + 1 else 0)) :=
      Finset.sum_add_distrib
    _ = (∑ i : Fin m, (if i.val < t then d i + 1 else 0)) +
        d u + 1 := by
      simp [add_assoc]

private theorem returnGapPrefix_mono
    {m : ℕ} (d : ReturnGapTuple m) :
    Monotone (returnGapPrefix d) := by
  intro t u htu
  have hval : t.val ≤ u.val := htu
  unfold returnGapPrefix
  apply Finset.sum_le_sum
  intro i _
  by_cases hit : i.val < t.val
  · have hiu : i.val < u.val := lt_of_lt_of_le hit hval
    simp [hit, hiu]
  · by_cases hiu : i.val < u.val
    · simp [hit, hiu]
    · simp [hit, hiu]

private theorem returnGapPrefix_strictMono
    {m : ℕ} (d : ReturnGapTuple m) :
    StrictMono (returnGapPrefix d) := by
  intro t u htu
  have ht : t.val < m := by
    have hh : t.val < u.val := htu
    have hu := u.isLt
    omega
  let v : Fin (m + 1) := ⟨t.val + 1, by omega⟩
  have hstep := returnGapPrefix_step d t.val ht
  have hfirst : returnGapPrefix d t < returnGapPrefix d v := by
    change returnGapPrefix d v =
      returnGapPrefix d t + d ⟨t.val, ht⟩ + 1 at hstep
    omega
  have hle : v ≤ u := by
    change t.val + 1 ≤ u.val
    have hh : t.val < u.val := htu
    omega
  exact hfirst.trans_le (returnGapPrefix_mono d hle)

private theorem returnGapPrefix_lt_length
    {m : ℕ} (d : ReturnGapTuple m) (t : Fin (m + 1)) :
    returnGapPrefix d t < returnGapWordLength d := by
  have hle :
      returnGapPrefix d t ≤ ∑ i : Fin m, (d i + 1) := by
    unfold returnGapPrefix
    apply Finset.sum_le_sum
    intro i _
    by_cases h : i.val < t.val
    · simp [h]
    · simp [h]
  unfold returnGapWordLength
  omega

private theorem returnGapWord_at_prefix
    {m : ℕ} (d : ReturnGapTuple m) (t : Fin (m + 1)) :
    returnGapWord d
      ⟨returnGapPrefix d t, returnGapPrefix_lt_length d t⟩ = true := by
  classical
  have h : ∃ v : Fin (m + 1), returnGapPrefix d t = returnGapPrefix d v :=
    ⟨t, rfl⟩
  simp [returnGapWord, h]

private theorem returnGapWord_at_zero
    {m : ℕ} (d : ReturnGapTuple m) :
    returnGapWord d ⟨0, returnGapWordLength_pos d⟩ = true := by
  classical
  have h : ∃ t : Fin (m + 1), 0 = returnGapPrefix d t :=
    ⟨0, (returnGapPrefix_zero d).symm⟩
  simp [returnGapWord, h]

private theorem returnGapPrefix_alignment_of_tuple
    (τ : ℕ → ℕ) (hτ : StrictMono τ) (j : ℕ)
    {m : ℕ} (d : ReturnGapTuple m)
    (hd : selectorReturnTuple τ j m = d) :
    ∀ t : Fin (m + 1),
      τ (j + t.val) = τ j + returnGapPrefix d t := by
  have hrec : ∀ (t : ℕ) (ht : t ≤ m),
      τ (j + t) = τ j +
        returnGapPrefix d ⟨t, Nat.lt_succ_of_le ht⟩ := by
    intro t
    induction t with
    | zero =>
        intro _ht
        simp [returnGapPrefix_zero]
    | succ t ih =>
        intro ht
        have htlt : t < m := by omega
        have hprev := ih (by omega)
        have hstep := returnGapPrefix_step d t htlt
        have hgap : selectorGap τ (j + t) = d ⟨t, htlt⟩ + 1 := by
          rw [selectorReturnTuple_gap τ hτ j m ⟨t, htlt⟩]
          rw [congrFun hd ⟨t, htlt⟩]
        have hnext : τ (j + (t + 1)) =
            τ (j + t) + selectorGap τ (j + t) := by
          unfold selectorGap
          have hle : τ (j + t) ≤ τ (j + (t + 1)) :=
            hτ.monotone (by omega)
          have hidx : j + t + 1 = j + (t + 1) := by omega
          rw [hidx]
          omega
        omega
  intro t
  exact hrec t.val (by omega)

private theorem returnGapWord_eq_of_prefix_alignment
    (τ : ℕ → ℕ) (hτ : StrictMono τ) (j : ℕ)
    {m : ℕ} (d : ReturnGapTuple m)
    (h : ∀ t : Fin (m + 1),
      τ (j + t.val) = τ j + returnGapPrefix d t) :
    wordAt (rangeIndicator τ) (τ j) (returnGapWordLength d) =
      returnGapWord d := by
  classical
  funext i
  change decide ((τ j + i.val) ∈ Set.range τ) =
    decide (∃ t : Fin (m + 1), i.val = returnGapPrefix d t)
  apply (decide_eq_decide).2
  constructor
  · rintro ⟨l, hl⟩
    have hlj : j ≤ l := by
      by_contra hn
      have hlt : l < j := by omega
      have hx := hτ hlt
      omega
    have hlast := h (Fin.last m)
    have hlength := returnGapPrefix_last d
    have hupper : l ≤ j + m := by
      by_contra hn
      have hlt : j + m < l := by omega
      have hx := hτ hlt
      have hlastVal : (Fin.last m).val = m := rfl
      rw [hlastVal] at hlast
      omega
    let t : Fin (m + 1) := ⟨l - j, by omega⟩
    refine ⟨t, ?_⟩
    have hidx : j + t.val = l := by
      dsimp [t]
      omega
    have ht := h t
    rw [hidx] at ht
    omega
  · rintro ⟨t, ht⟩
    refine ⟨j + t.val, ?_⟩
    rw [h t, ← ht]

private theorem returnGapPrefix_alignment_of_word
    (τ : ℕ → ℕ) (hτ : StrictMono τ) (j : ℕ)
    {m : ℕ} (d : ReturnGapTuple m)
    (hw : wordAt (rangeIndicator τ) (τ j) (returnGapWordLength d) =
      returnGapWord d) :
    ∀ t : Fin (m + 1),
      τ (j + t.val) = τ j + returnGapPrefix d t := by
  classical
  have hmono := returnGapPrefix_strictMono d
  have hbits (t : Fin (m + 1)) :
      rangeIndicator τ (τ j + returnGapPrefix d t) = true := by
    let i : Fin (returnGapWordLength d) :=
      ⟨returnGapPrefix d t, returnGapPrefix_lt_length d t⟩
    have hb : returnGapWord d i = true :=
      returnGapWord_at_prefix d t
    have heq := congrFun hw i
    change rangeIndicator τ (τ j + i.val) = returnGapWord d i at heq
    rw [hb] at heq
    exact heq
  have hrec : ∀ (t : ℕ) (ht : t ≤ m),
      τ (j + t) = τ j +
        returnGapPrefix d ⟨t, Nat.lt_succ_of_le ht⟩ := by
    intro t
    induction t with
    | zero =>
        intro _ht
        simp [returnGapPrefix_zero]
    | succ t ih =>
        intro ht
        have htlt : t < m := by omega
        let v : Fin (m + 1) := ⟨t, by omega⟩
        let v' : Fin (m + 1) := ⟨t + 1, by omega⟩
        have hprev := ih (by omega)
        have hprefixLt : returnGapPrefix d v < returnGapPrefix d v' :=
          hmono (by change t < t + 1; omega)
        obtain ⟨l, hl⟩ :=
          (rangeIndicator_eq_true_iff τ
            (τ j + returnGapPrefix d v')).mp (hbits v')
        have hprevValue :
            τ (j + t) = τ j + returnGapPrefix d v := hprev
        have hvalue : τ (j + t) < τ l := by
          rw [hprevValue, hl]
          exact Nat.add_lt_add_left hprefixLt (τ j)
        have hjl : j + t < l := by
          by_contra hn
          have hle : l ≤ j + t := by omega
          exact (not_le_of_gt hvalue) (hτ.monotone hle)
        have hnextLe : τ (j + (t + 1)) ≤
            τ j + returnGapPrefix d v' := by
          calc
            τ (j + (t + 1)) ≤ τ l :=
              hτ.monotone (by omega)
            _ = τ j + returnGapPrefix d v' := hl
        by_cases heq : τ (j + (t + 1)) =
            τ j + returnGapPrefix d v'
        · exact heq
        · exfalso
          have hnextLt : τ (j + (t + 1)) <
              τ j + returnGapPrefix d v' :=
            lt_of_le_of_ne hnextLe heq
          have hcurrentLt :
              τ (j + t) < τ (j + (t + 1)) :=
            hτ (by omega)
          have hstart : τ j ≤ τ (j + (t + 1)) :=
            hτ.monotone (by omega)
          let x := τ (j + (t + 1)) - τ j
          have hxValue : τ j + x = τ (j + (t + 1)) := by
            dsimp [x]
            omega
          have hx : returnGapPrefix d v < x ∧
              x < returnGapPrefix d v' := by
            omega
          have hxlen : x < returnGapWordLength d :=
            hx.2.trans (returnGapPrefix_lt_length d v')
          have hhit : rangeIndicator τ (τ j + x) = true := by
            apply (rangeIndicator_eq_true_iff τ (τ j + x)).2
            exact ⟨j + (t + 1), hxValue.symm⟩
          have hwordBit : returnGapWord d ⟨x, hxlen⟩ = true := by
            have hwordEq := congrFun hw ⟨x, hxlen⟩
            change rangeIndicator τ (τ j + x) =
              returnGapWord d ⟨x, hxlen⟩ at hwordEq
            exact hwordEq.symm.trans hhit
          have hsome : ∃ z : Fin (m + 1),
              x = returnGapPrefix d z := by
            simpa [returnGapWord] using hwordBit
          obtain ⟨z, hz⟩ := hsome
          have hbelow : v < z :=
            (hmono.lt_iff_lt).mp (by omega)
          have habove : z < v' :=
            (hmono.lt_iff_lt).mp (by omega)
          have hlt : t < z.val := hbelow
          have hgt : z.val < t + 1 := habove
          omega
  intro t
  exact hrec t.val (by omega)

/-- The physical return word at a selected point is exactly the
specified return word if and only if its next m positive gap excesses
are the given tuple. This is Kamae (1973), (4.20)–(4.23), §3.2. -/
theorem returnGapWord_at_selected_iff (τ : ℕ → ℕ)
    (hτ : StrictMono τ) (j : ℕ)
    {m : ℕ} (d : ReturnGapTuple m) :
    wordAt (rangeIndicator τ) (τ j) (returnGapWordLength d) =
      returnGapWord d ↔
        selectorReturnTuple τ j m = d := by
  constructor
  · intro hw
    have h := returnGapPrefix_alignment_of_word τ hτ j d hw
    funext t
    have hstart := h ⟨t.val, by omega⟩
    have hend := h ⟨t.val + 1, by omega⟩
    have hstep := returnGapPrefix_step d t.val t.isLt
    have hidx : j + (t.val + 1) = j + t.val + 1 := by omega
    rw [hidx] at hend
    have hd : d ⟨t.val, t.isLt⟩ = d t :=
      congrArg d (Fin.ext rfl)
    rw [hd] at hstep
    change selectorGap τ (j + t.val) - 1 = d t
    unfold selectorGap
    have hpositive := selectorGap_pos τ hτ (j + t.val)
    unfold selectorGap at hpositive
    have hs : τ (j + t.val) = τ j + returnGapPrefix d ⟨t.val, by omega⟩ := hstart
    have he : τ (j + t.val + 1) =
        τ j + returnGapPrefix d ⟨t.val + 1, by omega⟩ := hend
    omega
  · intro hd
    exact returnGapWord_eq_of_prefix_alignment τ hτ j d
      (returnGapPrefix_alignment_of_tuple τ hτ j d hd)

private theorem returnSelectedIndex_lt_count_iff
    (τ : ℕ → ℕ) (hτ : StrictMono τ) (j N : ℕ) :
    j < returnSelectedCount τ N ↔ τ j < N := by
  constructor
  · intro hj
    by_contra hn
    have hN : N ≤ τ j := by omega
    have hcount := countBelow_mono (Set.range τ) hN
    change returnSelectedCount τ N ≤ returnSelectedCount τ (τ j) at hcount
    rw [returnSelectedCount_at_image τ hτ j] at hcount
    omega
  · intro hj
    have hcount := countBelow_mono (Set.range τ)
      (show τ j + 1 ≤ N by omega)
    change returnSelectedCount τ (τ j + 1) ≤
      returnSelectedCount τ N at hcount
    have heq : returnSelectedCount τ (τ j + 1) = j + 1 := by
      rw [returnSelectedCount_eq_rangeOneCount]
      exact rangeOneCount_succ_at_image τ hτ j
    rw [heq] at hcount
    omega

/-- The binary sliding count of a completed return word is exactly
the number of matching selected-gap tuples below the selected cutoff.
Windows may extend past the physical cutoff (Kamae 1973, §3.2). -/
theorem returnGapWord_wordCount_eq (τ : ℕ → ℕ)
    (hτ : StrictMono τ) (N : ℕ)
    {m : ℕ} (d : ReturnGapTuple m) :
    wordCount (rangeIndicator τ)
      (List.ofFn (returnGapWord d)) N =
        selectedGapHitCount τ N d := by
  classical
  let P : Finset ℕ :=
    (Finset.range N).filter
      (fun i => wordAt (rangeIndicator τ) i (returnGapWordLength d) =
        returnGapWord d)
  let T : Finset ℕ :=
    (Finset.range (returnSelectedCount τ N)).filter
      (fun j => selectorReturnTuple τ j m = d)
  have hfirst : P = T.image τ := by
    ext i
    simp only [P, T, Finset.mem_filter, Finset.mem_range, Finset.mem_image]
    constructor
    · rintro ⟨hi, hword⟩
      have hbit := congrFun hword
        (⟨0, returnGapWordLength_pos d⟩ : Fin (returnGapWordLength d))
      have hzero := returnGapWord_at_zero d
      have htrue : rangeIndicator τ i = true := by
        change rangeIndicator τ (i + 0) =
          returnGapWord d ⟨0, returnGapWordLength_pos d⟩ at hbit
        simpa [hzero] using hbit
      obtain ⟨j, rfl⟩ :=
        (rangeIndicator_eq_true_iff τ i).mp htrue
      refine ⟨j, ?_, rfl⟩
      exact ⟨(returnSelectedIndex_lt_count_iff τ hτ j N).2 hi,
        (returnGapWord_at_selected_iff τ hτ j d).1 hword⟩
    · rintro ⟨j, hj, rfl⟩
      rcases hj with ⟨hjCount, hjTuple⟩
      exact ⟨(returnSelectedIndex_lt_count_iff τ hτ j N).1 hjCount,
        (returnGapWord_at_selected_iff τ hτ j d).2 hjTuple⟩
  calc
    wordCount (rangeIndicator τ) (List.ofFn (returnGapWord d)) N =
        P.card := returnWordCount_ofFn_card
          (rangeIndicator τ) (returnGapWord d) N
    _ = (T.image τ).card := congrArg Finset.card hfirst
    _ = T.card := Finset.card_image_of_injective T hτ.injective
    _ = selectedGapHitCount τ N d := rfl

/-- The empirical exact-gap mass is nonnegative, including at a zero
selected cutoff (Kamae 1973, §3.3). -/
theorem selectedGapEmpirical_nonneg (τ : ℕ → ℕ)
    (N : ℕ) {m : ℕ} (d : ReturnGapTuple m) :
    0 ≤ selectedGapEmpirical τ N d := by
  unfold selectedGapEmpirical
  exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

/-- The exact-gap tuples seen below a selected cutoff form a finite
support for the empirical mass function (Kamae 1973, §3.3). -/
private noncomputable def selectedGapSupport (τ : ℕ → ℕ)
    (N m : ℕ) : Finset (ReturnGapTuple m) := by
  classical
  exact (Finset.range (returnSelectedCount τ N)).image
    (fun j => selectorReturnTuple τ j m)

/-- Outside the finite set of observed return tuples, empirical mass
vanishes (Kamae 1973, §3.3). -/
private theorem selectedGapEmpirical_zero_of_not_mem
    (τ : ℕ → ℕ) (N m : ℕ) (d : ReturnGapTuple m)
    (hd : d ∉ selectedGapSupport τ N m) :
    selectedGapEmpirical τ N d = 0 := by
  classical
  have hzero : selectedGapHitCount τ N d = 0 := by
    by_contra hn
    have hnpos : 0 < selectedGapHitCount τ N d :=
      Nat.pos_of_ne_zero hn
    unfold selectedGapHitCount at hnpos
    obtain ⟨j, hj⟩ := Finset.card_pos.mp hnpos
    have hmem :
        j ∈ (Finset.range (returnSelectedCount τ N)).filter
          (fun j => selectorReturnTuple τ j m = d) := hj
    obtain ⟨hjr, hjd⟩ := Finset.mem_filter.mp hmem
    apply hd
    exact Finset.mem_image.mpr ⟨j, hjr, hjd⟩
  simp [selectedGapEmpirical, hzero]

/-- Every finite-cutoff exact-gap empirical mass family is summable
because only finitely many tuples are seen (Kamae 1973, §3.3). -/
theorem selectedGapEmpirical_summable (τ : ℕ → ℕ)
    (N m : ℕ) :
    Summable (fun d : ReturnGapTuple m =>
      selectedGapEmpirical τ N d) := by
  classical
  exact summable_of_ne_finset_zero
    (s := selectedGapSupport τ N m)
    (fun d hd => selectedGapEmpirical_zero_of_not_mem τ N m d hd)

/-- Summing the multiplicities of all distinct observed gap tuples
recovers the number of selected starts (Kamae 1973, §3.3). -/
private theorem selectedGapHitCount_sum (τ : ℕ → ℕ) (N m : ℕ) :
    (∑ d ∈ selectedGapSupport τ N m, selectedGapHitCount τ N d) =
      returnSelectedCount τ N := by
  classical
  have hmap :
      (Finset.range (returnSelectedCount τ N) : Set ℕ).MapsTo
        (fun j => selectorReturnTuple τ j m)
        (selectedGapSupport τ N m : Set (ReturnGapTuple m)) := by
    intro j hj
    exact Finset.mem_image.mpr ⟨j, hj, rfl⟩
  have hsum := Finset.card_eq_sum_card_fiberwise hmap
  simpa [selectedGapHitCount, selectedGapSupport] using hsum.symm

/-- At any positive selected cutoff, exact-gap empirical mass sums to
one, including the empty tuple (Kamae 1973, §3.3). -/
theorem selectedGapEmpirical_total (τ : ℕ → ℕ)
    {N : ℕ} (hN : 0 < returnSelectedCount τ N) (m : ℕ) :
    (∑' d : ReturnGapTuple m, selectedGapEmpirical τ N d) = 1 := by
  classical
  let T := selectedGapSupport τ N m
  have hzero : ∀ d ∉ T, selectedGapEmpirical τ N d = 0 :=
    fun d hd => selectedGapEmpirical_zero_of_not_mem τ N m d hd
  calc
    (∑' d : ReturnGapTuple m, selectedGapEmpirical τ N d) =
        ∑ d ∈ T, selectedGapEmpirical τ N d :=
      tsum_eq_sum (s := T) hzero
    _ = (∑ d ∈ T, (selectedGapHitCount τ N d : ℝ)) /
          (returnSelectedCount τ N : ℝ) := by
        simp only [selectedGapEmpirical, div_eq_mul_inv]
        rw [← Finset.sum_mul]
    _ = 1 := by
        rw [← Nat.cast_sum, selectedGapHitCount_sum τ N m]
        exact div_self (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN))

/-- The exact-gap empirical mass is the binary return-cylinder count,
normalized by the number of selected starts (Kamae 1973, §3.3). -/
theorem selectedGapEmpirical_eq_binary_count (τ : ℕ → ℕ)
    (hτ : StrictMono τ) (N : ℕ)
    {m : ℕ} (d : ReturnGapTuple m) :
    selectedGapEmpirical τ N d =
      (wordCount (rangeIndicator τ)
        (List.ofFn (returnGapWord d)) N : ℝ) /
        (returnSelectedCount τ N : ℝ) := by
  unfold selectedGapEmpirical
  rw [returnGapWord_wordCount_eq τ hτ N d]

end Agafonov.Kamae1973

#print axioms Agafonov.Kamae1973.returnSelectedCount_eq_rangeOneCount
#print axioms Agafonov.Kamae1973.returnSelectedCount_eq_wordCount
#print axioms Agafonov.Kamae1973.returnSelectedCount_le
#print axioms Agafonov.Kamae1973.returnSelectedCount_at_image
#print axioms Agafonov.Kamae1973.returnSelectedCount_tendsto_atTop
#print axioms Agafonov.Kamae1973.selectorReturnTuple_gap
#print axioms Agafonov.Kamae1973.selectorReturnTuple_cap
#print axioms Agafonov.Kamae1973.returnGapWord_at_selected_iff
#print axioms Agafonov.Kamae1973.returnGapWord_wordCount_eq
#print axioms Agafonov.Kamae1973.selectedGapEmpirical_nonneg
#print axioms Agafonov.Kamae1973.selectedGapEmpirical_summable
#print axioms Agafonov.Kamae1973.selectedGapEmpirical_total
#print axioms Agafonov.Kamae1973.selectedGapEmpirical_eq_binary_count
