module
public import Agafonov.Algthermo.MirrorStageGeometry
public import Agafonov.NivenCounts
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
@[expose] public section

/-! Within-word occurrence counts for the lexicographic stages and their mirrors. -/

namespace Agafonov.Algthermo.Storage

open scoped BigOperators

/-- An offset in a concatenation of equal-length words can be read in its own word. -/
private theorem equalLength_flatMap_getElem? {A B : Type} (f : A → List B) (xs : List A)
    (j : Nat) (hf : ∀ a, (f a).length = j) (m i : Nat) (hm : m < xs.length) (hi : i < j) :
    (xs.flatMap f)[m*j+i]? = (f xs[m])[i]? := by
  induction xs generalizing m with
  | nil => simp at hm
  | cons x xs ih =>
    cases m with
    | zero =>
      simp only [Nat.zero_mul, Nat.zero_add, List.flatMap_cons, List.getElem_cons_zero]
      rw [List.getElem?_append_left (by rwa [hf])]
    | succ m =>
      have he : ((m+1)*j+i) = (f x).length+(m*j+i) := by
        rw [hf, Nat.add_mul, Nat.one_mul]
        omega
      simp only [List.flatMap_cons, List.getElem_cons_succ]
      rw [he, List.getElem?_append_right (Nat.le_add_right _ _)]
      simpa using ih m (by simpa using hm)

/-- A lexicographic stage digit is the bit of its word index at the reversed offset. -/
theorem lexStage_getElem? (j m i : Nat) (hm : m < 2^j) (hi : i < j) :
    (lexStage j)[m*j+i]? = some (if m.testBit (j-1-i) then 1 else 0 : Bit) := by
  unfold lexStage
  rw [equalLength_flatMap_getElem? _ _ j (fun _ => List.length_ofFn) m i (by simpa using hm) hi]
  simp [hi]

/-- The integer encoded by a fixed-length slice within one word of a lexicographic stage. -/
def lexSliceRank (m j u r : Nat) : Nat := (m / 2^(j-u-r)) % 2^r

/-- A digit in a within-word slice can be read from its slice rank. -/
theorem lexStage_slice_getElem? (j m u r i : Nat)
    (hm : m < 2^j) (hu : u+r ≤ j) (hi : i < r) :
    (lexStage j)[m*j+(u+i)]? =
      some (if (lexSliceRank m j u r).testBit (r-1-i) then 1 else 0 : Bit) := by
  have hs : r-1-i < r := by omega
  have hp : r-1-i+(j-u-r) = j-1-(u+i) := by omega
  rw [lexStage_getElem? j m (u+i) hm (by omega)]
  simp [lexSliceRank, hs, Nat.testBit_div_two_pow, hp]

private theorem lexSlice_period_factor (j u r : Nat) (hu : u+r ≤ j) :
    (2 : Nat)^(j-u) = 2^(j-u-r)*2^r := by
  rw [← Nat.pow_add]
  congr 1
  omega

/-- A slice rank is periodic in the word index, with the period of its highest digit. -/
theorem lexSliceRank_period (m j u r : Nat) (hu : u+r ≤ j) :
    lexSliceRank (m + 2^(j-u)) j u r = lexSliceRank m j u r := by
  unfold lexSliceRank
  rw [lexSlice_period_factor j u r hu, Nat.add_mul_div_left _ _ (Nat.two_pow_pos _)]
  exact Nat.add_mod_right _ _

/-- Inside a period, a specified slice rank occupies one integer interval. -/
theorem lexSliceRank_eq_iff (m j u r v : Nat) (hu : u+r ≤ j) (hm : m < 2^(j-u)) :
    lexSliceRank m j u r = v ↔
      v*2^(j-u-r) ≤ m ∧ m < (v+1)*2^(j-u-r) := by
  have hp : 0 < (2 : Nat)^(j-u-r) := Nat.two_pow_pos _
  have hdiv : m / 2^(j-u-r) < 2^r := by
    rw [Nat.div_lt_iff_lt_mul hp, Nat.mul_comm]
    exact (lexSlice_period_factor j u r hu) ▸ hm
  rw [lexSliceRank, Nat.mod_eq_of_lt hdiv, ← Nat.le_div_iff_mul_le hp,
    ← Nat.div_lt_iff_lt_mul hp]
  omega

/-- Every given slice rank occurs equally often in one entire period. -/
theorem lexSliceRank_period_count (j u r v : Nat) (hu : u+r ≤ j) (hv : v < 2^r) :
    ((Finset.range (2^(j-u))).filter (fun m => lexSliceRank m j u r = v)).card =
      2^(j-u-r) := by
  have hupper : (v+1)*2^(j-u-r) ≤ 2^(j-u) := by
    rw [lexSlice_period_factor j u r hu, Nat.mul_comm (2^(j-u-r))]
    exact Nat.mul_le_mul_right _ (by omega)
  have hset : (Finset.range (2^(j-u))).filter (fun m => lexSliceRank m j u r = v) =
      Finset.Ico (v*2^(j-u-r)) ((v+1)*2^(j-u-r)) := by
    ext m
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
    constructor
    · rintro ⟨hm, hr⟩
      exact (lexSliceRank_eq_iff m j u r v hu hm).mp hr
    · intro H
      have hm := H.2.trans_le hupper
      exact ⟨hm, (lexSliceRank_eq_iff m j u r v hu hm).mpr H⟩
  rw [hset, Nat.card_Ico, Nat.add_mul, Nat.one_mul, Nat.add_sub_cancel_left]

/-- Counting a target slice rank among the first `m` lexicographic words. -/
def lexSliceCount (j u r v m : Nat) : Nat :=
  ((Finset.range m).filter (fun a => lexSliceRank a j u r = v)).card

private theorem lexSliceCount_sum (j u r v m : Nat) :
    lexSliceCount j u r v m =
      ∑ a ∈ Finset.range m, (if lexSliceRank a j u r = v then 1 else 0 : Nat) := by
  rw [lexSliceCount, Finset.card_eq_sum_ones, Finset.sum_filter]

private theorem lexSliceRank_add_periods (m j u r q : Nat) (hu : u+r ≤ j) :
    lexSliceRank (m + q * 2^(j-u)) j u r = lexSliceRank m j u r := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.succ_mul, ← Nat.add_assoc, lexSliceRank_period _ _ _ _ hu, ih]

private theorem lexSliceCount_add_periods (j u r v q m : Nat) (hu : u+r ≤ j) (hv : v < 2^r) :
    lexSliceCount j u r v (q*2^(j-u) + m) =
      q*2^(j-u-r) + lexSliceCount j u r v m := by
  have step (t : Nat) :
      lexSliceCount j u r v (t*2^(j-u) + m) =
        lexSliceCount j u r v (t*2^(j-u)) + lexSliceCount j u r v m := by
    rw [lexSliceCount_sum, Finset.sum_range_add, lexSliceCount_sum, lexSliceCount_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro x _
    rw [Nat.add_comm, lexSliceRank_add_periods _ _ _ _ _ hu]
  have full (t : Nat) : lexSliceCount j u r v (t*2^(j-u)) = t*2^(j-u-r) := by
    induction t with
    | zero => simp [lexSliceCount]
    | succ t ih =>
      rw [Nat.succ_mul, Nat.succ_mul, lexSliceCount_sum, Finset.sum_range_add]
      simp only [Nat.add_comm (t*2^(j-u)), lexSliceRank_add_periods _ _ _ _ _ hu,
        ← lexSliceCount_sum, ih]
      exact congrArg (fun n => t*2^(j-u-r) + n) (lexSliceRank_period_count j u r v hu hv)
  rw [step, full]

/-- Partial periods contribute at most their entire period to the scaled count discrepancy. -/
theorem lexSliceCount_discrepancy (j u r v m : Nat) (hu : u+r ≤ j) (hv : v < 2^r) :
    2^r * lexSliceCount j u r v m ≤ m + 2^(j-u) ∧
      m ≤ 2^r * lexSliceCount j u r v m + 2^(j-u) := by
  let p := 2^(j-u)
  let q := m/p
  let t := m%p
  have hmp : q*p+t = m := by
    dsimp [q,p,t]
    rw [Nat.mul_comm (m / 2^(j-u)), Nat.div_add_mod]
  have ht : t < p := Nat.mod_lt _ (Nat.two_pow_pos _)
  have hc : lexSliceCount j u r v t ≤ 2^(j-u-r) := by
    rw [← lexSliceRank_period_count j u r v hu hv]
    exact Finset.card_le_card (Finset.filter_subset_filter _
      (Finset.range_subset_range.mpr (Nat.le_of_lt ht)))
  have hp : p = 2^(j-u-r)*2^r := lexSlice_period_factor j u r hu
  have he : 2^r*(q*2^(j-u-r)) = q*p := by
    rw [hp]
    ac_rfl
  have eq : lexSliceCount j u r v m = q*2^(j-u-r) + lexSliceCount j u r v t := by
    rw [← hmp]
    exact lexSliceCount_add_periods j u r v q t hu hv
  have hbound : 2^r * lexSliceCount j u r v t ≤ p := by
    rw [hp, Nat.mul_comm (2^(j-u-r))]
    exact Nat.mul_le_mul_left _ hc
  rw [eq, Nat.mul_add, he]
  change q*p + 2^r*lexSliceCount j u r v t ≤ m+p ∧
    m ≤ q*p + 2^r*lexSliceCount j u r v t + p
  omega

/-- Read a finite binary word as a natural number, most significant bit first. -/
def mirrorWordRank : Word → Nat
  | [] => 0
  | b :: w => 2^w.length*b.val + mirrorWordRank w

/-- A binary word fits inside the power of two given by its length. -/
theorem mirrorWordRank_lt (w : Word) : mirrorWordRank w < 2^w.length := by
  induction w with
  | nil => decide
  | cons b w ih =>
    have h := b.isLt
    rcases (show b.val = 0 ∨ b.val = 1 by omega) with h | h
    · simp only [mirrorWordRank, List.length_cons, h, Nat.mul_zero, Nat.zero_add,
        Nat.pow_succ]
      omega
    · simp only [mirrorWordRank, List.length_cons, h, Nat.mul_one, Nat.pow_succ]
      omega

/-- Integer rank recovers all the letters of the word. -/
theorem mirrorWordRank_bit (w : Word) (i : Nat) (hi : i < w.length) :
    (if (mirrorWordRank w).testBit (w.length-1-i) then 1 else 0 : Bit) = w[i] := by
  induction w generalizing i with
  | nil => simp at hi
  | cons b w ih =>
    simp only [mirrorWordRank, List.length_cons, Nat.succ_sub_one,
      Nat.testBit_two_pow_mul_add _ (mirrorWordRank_lt w)]
    cases i with
    | zero =>
      simp only [Nat.sub_zero, lt_self_iff_false, ite_false, List.getElem_cons_zero]
      have hb := b.isLt
      rcases (show b.val = 0 ∨ b.val = 1 by omega) with hh | hh
      · have he : b = 0 := Fin.ext hh
        simp [he]
      · have he : b = 1 := Fin.ext hh
        simp [he]
    | succ i =>
      have hlt : i < w.length := by simpa using hi
      have h' : w.length-1-i < w.length := by omega
      have h'' : w.length-(i+1) = w.length-1-i := by omega
      simp only [ite_eq_left h', h'', List.getElem_cons_succ]
      exact ih i hlt

/-- The actual letters in a slice of a lexicographic word. -/
def lexWordSlice (j m u r : Nat) : Word :=
  List.ofFn fun i : Fin r => ((lexStage j)[m*j+(u+i.val)]?).getD 0

/-- Equality to a target word is equivalent to equality of the corresponding ranks. -/
theorem lexWordSlice_eq_iff (j m u : Nat) (w : Word)
    (hm : m < 2^j) (hu : u+w.length ≤ j) :
    lexWordSlice j m u w.length = w ↔ lexSliceRank m j u w.length = mirrorWordRank w := by
  constructor
  · intro H
    apply Nat.eq_of_testBit_eq
    intro a
    by_cases ha : a < w.length
    · let i := w.length-1-a
      have hi : i < w.length := by dsimp [i]; omega
      have hidx : w.length-1-i = a := by dsimp [i]; omega
      have hlen : i < (lexWordSlice j m u w.length).length := by simp [lexWordSlice, hi]
      have hget : (lexWordSlice j m u w.length)[i] = w[i] := by
        have h := congrArg (fun z : Word => z[i]?) H
        rw [List.getElem?_eq_getElem hlen, List.getElem?_eq_getElem hi] at h
        exact Option.some.inj h
      rw [← mirrorWordRank_bit w i hi] at hget
      simp only [lexWordSlice, List.getElem_ofFn, lexStage_slice_getElem? j m u w.length i hm hu hi,
        Option.getD_some, hidx] at hget
      cases hl : (lexSliceRank m j u w.length).testBit a <;>
        cases hr : (mirrorWordRank w).testBit a <;> simp [hl, hr] at hget ⊢
    · have hw : 2^w.length ≤ (2 : Nat)^a := Nat.pow_le_pow_right (by decide) (by omega)
      have hs : lexSliceRank m j u w.length < 2^w.length := Nat.mod_lt _ (Nat.two_pow_pos _)
      rw [Nat.testBit_lt_two_pow (hs.trans_le hw),
        Nat.testBit_lt_two_pow ((mirrorWordRank_lt w).trans_le hw)]
  · intro H
    apply List.ext_getElem (by simp [lexWordSlice])
    intro i _ hi
    simp only [lexWordSlice, List.getElem_ofFn,
      lexStage_slice_getElem? j m u w.length i hm hu hi, Option.getD_some, H]
    exact mirrorWordRank_bit w i hi

/-- The rank-period bound counts an arbitrary binary test word at a fixed within-word offset. -/
theorem lexWordSlice_frequency_discrepancy (j u M : Nat) (w : Word)
    (hu : u+w.length ≤ j) (hM : M ≤ 2^j) :
    let cnt := ((Finset.range M).filter (fun m => lexWordSlice j m u w.length = w)).card
    2^w.length * cnt ≤ M+2^(j-u) ∧ M ≤ 2^w.length * cnt + 2^(j-u) := by
  have he : (Finset.range M).filter (fun m => lexWordSlice j m u w.length = w) =
      (Finset.range M).filter (fun m => lexSliceRank m j u w.length = mirrorWordRank w) := by
    ext m
    simp only [Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨hm, h⟩
      exact ⟨hm, (lexWordSlice_eq_iff j m u w (hm.trans_le hM) hu).mp h⟩
    · rintro ⟨hm,h⟩
      exact ⟨hm, (lexWordSlice_eq_iff j m u w (hm.trans_le hM) hu).mpr h⟩
  dsimp only
  rw [he]
  exact lexSliceCount_discrepancy j u w.length (mirrorWordRank w) M hu (mirrorWordRank_lt w)

private theorem sum_binaryPowers (j : Nat) :
    (∑ i ∈ Finset.range j, (2 : Nat)^i) + 1 = 2^j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Finset.sum_range_succ, Nat.pow_succ]
    omega

private theorem sum_slicePeriods_le {r j : Nat} (h : r ≤ j+1) :
    (∑ u ∈ Finset.range r, (2 : Nat)^(j-u)) ≤ 2^(j+1) := by
  calc
    _ ≤ ∑ u ∈ Finset.range (j+1), (2 : Nat)^(j-u) :=
      Finset.sum_le_sum_of_subset (Finset.range_subset_range.mpr h)
    _ = ∑ u ∈ Finset.range (j+1), (2 : Nat)^u := by
      simpa only [Nat.add_sub_cancel] using
        (Finset.sum_range_reflect (fun i => (2 : Nat)^i) (j+1))
    _ ≤ _ := by have H := sum_binaryPowers (j+1); omega

/-- Occurrences fully contained in one of the first `M` lexicographic words. -/
def lexInteriorCount (j M : Nat) (w : Word) : Nat :=
  ∑ u ∈ Finset.range (j+1-w.length),
    ((Finset.range M).filter (fun m => lexWordSlice j m u w.length = w)).card

/-- The errors from all within-word offsets have a geometric, not linear, total. -/
theorem lexInteriorCount_discrepancy (j M : Nat) (w : Word)
    (hw : w.length ≤ j) (hM : M ≤ 2^j) :
    let slots := M*(j+1-w.length)
    2^w.length*lexInteriorCount j M w ≤ slots+2^(j+1) ∧
      slots ≤ 2^w.length*lexInteriorCount j M w+2^(j+1) := by
  let offsets := Finset.range (j+1-w.length)
  let count (u : Nat) :=
    ((Finset.range M).filter (fun m => lexWordSlice j m u w.length = w)).card
  have hr (u : Nat) (hu : u ∈ offsets) :
      2^w.length*count u ≤ M + 2^(j-u) ∧ M ≤ 2^w.length*count u + 2^(j-u) :=
    lexWordSlice_frequency_discrepancy j u M w
      (by have h := Finset.mem_range.mp hu; omega) hM
  have hn : (∑ _u ∈ offsets, M) = M*(j+1-w.length) := by
    rw [Finset.sum_const]
    change (Finset.range (j+1-w.length)).card * M = _
    rw [Finset.card_range, Nat.mul_comm]
  have hp : (∑ u ∈ offsets, (2 : Nat)^(j-u)) ≤ 2^(j+1) :=
    sum_slicePeriods_le (Nat.sub_le _ _)
  dsimp only
  change (2^w.length*(∑ u ∈ offsets, count u) ≤ _ ∧
    _ ≤ 2^w.length*(∑ u ∈ offsets, count u)+_)
  rw [Finset.mul_sum]
  constructor
  · have h := Finset.sum_le_sum (fun u hu => (hr u hu).1)
    rw [Finset.sum_add_distrib, hn] at h
    omega
  · have h := Finset.sum_le_sum (fun u hu => (hr u hu).2)
    rw [Finset.sum_add_distrib, hn] at h
    omega

/-- The word starting at a position of a finite list, padded with zeros if necessary. -/
def finiteWordWindow (v : Word) (n r : Nat) : Word :=
  List.ofFn fun i : Fin r => (v[n+i.val]?).getD 0

/-- Count starts below a cutoff in a finite list, using the padded windows. -/
def finiteWordStartCount (v : Word) (n : Nat) (w : Word) : Nat :=
  ∑ a ∈ Finset.range n, (if finiteWordWindow v a w.length = w then 1 else 0 : Nat)

/-- The word from a stage-local position, padded with zeros beyond the stage. -/
abbrev lexStageWindow (j n r : Nat) : Word := finiteWordWindow (lexStage j) n r

/-- Count all starts below the indicated cutoff, including starts crossing a word boundary. -/
abbrev lexStageStartCount (j n : Nat) (w : Word) : Nat := finiteWordStartCount (lexStage j) n w

private theorem lexStageStartCount_split (j M r : Nat) (w : Word)
    (h : r ≤ j) :
    lexStageStartCount j (M*j) w =
      (∑ u ∈ Finset.range r,
        ((Finset.range M).filter (fun m => lexWordSlice j m u w.length = w)).card) +
      ∑ u ∈ Finset.range (j-r),
        ((Finset.range M).filter (fun m => lexWordSlice j m (r+u) w.length = w)).card := by
  rw [lexStageStartCount, finiteWordStartCount, sum_range_mul_eq_blocks, Finset.sum_comm]
  have hd : j = r+(j-r) := by omega
  conv_lhs =>
    arg 1
    rw [hd]
  simp only [Finset.sum_range_add, Finset.card_eq_sum_ones]
  simp_rw [Finset.sum_filter]
  simp only [finiteWordWindow, lexWordSlice, Nat.add_assoc]
  rfl

/-- Before the end of a stage, the scaled occurrence-count error is bounded by the
within-word geometric error and the number of uncounted boundary starts. -/
theorem lexStageStartCount_discrepancy (j n : Nat) (w : Word)
    (hw : 0 < w.length) (hr : w.length ≤ j) (hn : n ≤ (lexStage j).length) :
    let E := 2^(j+1)+2^w.length*(2^j*(w.length-1)+j)
    2^w.length*lexStageStartCount j n w ≤ n+E ∧
      n ≤ 2^w.length*lexStageStartCount j n w+E := by
  dsimp only
  let M := n/j
  let r := j+1-w.length
  let t := n%j
  let e := M*(w.length-1)+t
  have hj : 0 < j := by omega
  have hM : M ≤ 2^j := by
    have hdiv := Nat.div_le_div_right (c := j) hn
    rw [lexStage_length, Nat.mul_div_cancel_left _ hj] at hdiv
    exact hdiv
  have ht : t < j := Nat.mod_lt _ hj
  have hsplit : M*j+t = n := by
    dsimp [M,t]
    rw [Nat.mul_comm (n/j), Nat.div_add_mod]
  have hshift : r+(w.length-1) = j := by dsimp [r]; omega
  have hslots : M*r+e = n := by
    dsimp only [e]
    rw [← Nat.add_assoc, ← Nat.mul_add, hshift, hsplit]
  have hbound : e ≤ 2^j*(w.length-1)+j := by
    dsimp [e]
    exact Nat.add_le_add (Nat.mul_le_mul_right _ hM) (Nat.le_of_lt ht)
  have hsmall : lexInteriorCount j M w ≤ lexStageStartCount j n w ∧
      lexStageStartCount j n w ≤ lexInteriorCount j M w+e := by
    have he : lexStageStartCount j n w = lexInteriorCount j M w +
        (∑ u ∈ Finset.range (j-r),
          ((Finset.range M).filter (fun m => lexWordSlice j m (r+u) w.length = w)).card) +
        ∑ u ∈ Finset.range t,
          (if lexStageWindow j (M*j+u) w.length = w then 1 else 0 : Nat) := by
      conv_lhs =>
        rw [← hsplit, lexStageStartCount, finiteWordStartCount, Finset.sum_range_add]
      rw [← finiteWordStartCount, ← lexStageStartCount, lexStageStartCount_split j M r w (by dsimp [r]; omega)]
      rfl
    have hfirst : (∑ u ∈ Finset.range (j-r),
        ((Finset.range M).filter (fun m => lexWordSlice j m (r+u) w.length = w)).card) ≤
        M*(w.length-1) := by
      calc
        _ ≤ ∑ _u ∈ Finset.range (j-r), M :=
          Finset.sum_le_sum (fun _ _ => (Finset.card_filter_le _ _).trans_eq (Finset.card_range M))
        _ = _ := by
          rw [Finset.sum_const]
          change (Finset.range (j-r)).card*M = _
          rw [Finset.card_range, Nat.mul_comm]
          congr 1
          omega
    have hlast : (∑ u ∈ Finset.range t,
          (if lexStageWindow j (M*j+u) w.length = w then 1 else 0 : Nat)) ≤ t := by
      calc
        _ ≤ ∑ _u ∈ Finset.range t, 1 := Finset.sum_le_sum (by intro i hi; split <;> omega)
        _ = t := by simp
    constructor
    · omega
    · dsimp only [e]; omega
  have hscaled := Nat.mul_le_mul_left (2^w.length) hsmall.2
  rw [Nat.mul_add] at hscaled
  have hscaled' := Nat.mul_le_mul_left (2^w.length) hsmall.1
  have hbe := Nat.mul_le_mul_left (2^w.length) hbound
  have hterm := lexInteriorCount_discrepancy j M w hr hM
  change 2^w.length*lexInteriorCount j M w ≤ M*r+2^(j+1) ∧
    M*r ≤ 2^w.length*lexInteriorCount j M w+2^(j+1) at hterm
  have hi : e ≤ 2^w.length*(2^j*(w.length-1)+j) :=
    hbound.trans (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _))
  omega

/-- A contained window in a reversed word is a reflected window in the original. -/
theorem finiteWordWindow_reverse (v : Word) (n r : Nat) (h : n+r ≤ v.length) :
    finiteWordWindow v.reverse n r =
      (finiteWordWindow v (v.length-r-n) r).reverse := by
  apply List.ext_getElem (by simp [finiteWordWindow])
  intro i hi hi'
  have hir : i < r := by simpa [finiteWordWindow] using hi
  rw [List.getElem_reverse hi']
  simp only [finiteWordWindow, List.getElem_ofFn, List.length_ofFn]
  rw [List.getElem?_reverse (by omega)]
  congr 2
  omega

/-- Within the unpadded range, reverse prefix counts are forward suffix counts. -/
theorem finiteWordStartCount_reverse (v w : Word) (n : Nat)
    (h : n ≤ v.length+1-w.length) (hw : w.length ≤ v.length) :
    finiteWordStartCount v.reverse n w +
      finiteWordStartCount v (v.length+1-w.length-n) w.reverse =
      finiteWordStartCount v (v.length+1-w.length) w.reverse := by
  let D := v.length+1-w.length-n
  have hD : D+n=v.length+1-w.length := by dsimp [D]; omega
  change finiteWordStartCount v.reverse n w + finiteWordStartCount v D w.reverse = _
  conv_rhs => rw [← hD]
  simp only [finiteWordStartCount, Finset.sum_range_add]
  rw [Nat.add_comm]
  congr 1
  rw [← Finset.sum_range_reflect (fun x =>
    if finiteWordWindow v (D+x) w.reverse.length = w.reverse then (1:Nat) else 0) n]
  apply Finset.sum_congr rfl
  intro x hx
  have htt : x < n := Finset.mem_range.mp hx
  have hwin : x+w.length ≤ v.length := by omega
  have hs : D+(n-1-x) = v.length-w.length-x := by dsimp [D]; omega
  rw [finiteWordWindow_reverse v x w.length hwin, List.length_reverse, hs]
  simp only [List.reverse_eq_iff]

/-- Increasing the cutoff adds at most one occurrence per additional start. -/
theorem finiteWordStartCount_extension (v w : Word) {m n : Nat} (hm : m ≤ n) :
    finiteWordStartCount v m w ≤ finiteWordStartCount v n w ∧
      finiteWordStartCount v n w ≤ finiteWordStartCount v m w+(n-m) := by
  have hadd : m+(n-m)=n := Nat.add_sub_of_le hm
  have hsum : finiteWordStartCount v n w = finiteWordStartCount v m w +
      ∑ i ∈ Finset.range (n-m),
        (if finiteWordWindow v (m+i) w.length = w then 1 else 0 : Nat) := by
    conv_lhs => rw [← hadd]
    exact Finset.sum_range_add (fun i =>
      if finiteWordWindow v i w.length = w then 1 else 0) m (n-m)
  have hb : (∑ i ∈ Finset.range (n-m),
      (if finiteWordWindow v (m+i) w.length = w then 1 else 0 : Nat)) ≤ n-m := by
    calc
      _ ≤ ∑ _i ∈ Finset.range (n-m), 1 := Finset.sum_le_sum (by intro i hi; split <;> omega)
      _ = _ := by simp
  omega

/-- Reverse portions of a lexicographic stage have controlled discrepancy at every cutoff. -/
theorem reverseLexStageStartCount_discrepancy (j n : Nat) (w : Word)
    (hw : 0 < w.length) (hr : w.length ≤ j) (hn : n ≤ (lexStage j).length) :
    let E := 2^(j+1)+2^w.length*(2^j*(w.length-1)+j)
    2^w.length*finiteWordStartCount (lexStage j).reverse n w ≤ n+2*E+2^w.length*w.length ∧
      n ≤ 2^w.length*finiteWordStartCount (lexStage j).reverse n w+2*E+2^w.length*w.length := by
  dsimp only
  let L := (lexStage j).length
  let r := w.length
  let D := L+1-r
  let m := min n D
  let E := 2^(j+1)+2^w.length*(2^j*(w.length-1)+j)
  have hd : D ≤ L := by dsimp [D,r]; omega
  have hm : m ≤ D := min_le_right _ _
  have hln : r ≤ L := by
    dsimp only [r,L]
    rw [lexStage_length]
    exact hr.trans (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))
  have he := finiteWordStartCount_reverse (lexStage j) w m hm hln
  change finiteWordStartCount (lexStage j).reverse m w +
    lexStageStartCount j (D-m) w.reverse = lexStageStartCount j D w.reverse at he
  have hlow := lexStageStartCount_discrepancy j (D-m) w.reverse
    (by simpa using hw) (by simpa using hr) ((Nat.sub_le _ _).trans hd)
  have hhigh := lexStageStartCount_discrepancy j D w.reverse
    (by simpa using hw) (by simpa using hr) hd
  simp only [List.length_reverse] at hlow hhigh
  have hscaled := congrArg (fun a : Nat => 2^w.length*a) he
  rw [Nat.mul_add] at hscaled
  have hpart := finiteWordStartCount_extension (lexStage j).reverse w (min_le_left n D)
  have hu := Nat.mul_le_mul_left (2^w.length) hpart.2
  rw [Nat.mul_add] at hu
  have hl := Nat.mul_le_mul_left (2^w.length) hpart.1
  change 2^w.length*finiteWordStartCount (lexStage j).reverse n w ≤
    2^w.length*finiteWordStartCount (lexStage j).reverse m w + 2^w.length*(n-m) at hu
  change 2^w.length*finiteWordStartCount (lexStage j).reverse m w ≤
    2^w.length*finiteWordStartCount (lexStage j).reverse n w at hl
  have ht : n-m ≤ r := by
    dsimp [m,D,L,r]
    omega
  have ht' := Nat.mul_le_mul_left (2^w.length) ht
  have hsc : r ≤ 2^w.length*w.length := Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)
  change _ ≤ n+2*E+2^w.length*w.length ∧ n ≤ _+2*E+2^w.length*w.length
  dsimp only [E,r] at *
  omega

/-- A uniform geometric constant for scaled forward or reverse stage discrepancies. -/
def stageHalfError (w : Word) : Nat := 4 + 4*(2^w.length*w.length)

/-- Every forward or reverse lexicographic stage prefix has the same geometric error bound. -/
theorem stageHalf_error (j n : Nat) (w : Word) (d : Bool)
    (hw : 0 < w.length) (hn : n ≤ (lexStage j).length) :
    let c := finiteWordStartCount (if d then (lexStage j).reverse else lexStage j) n w
    2^w.length*c ≤ n+stageHalfError w*2^j ∧
      n ≤ 2^w.length*c+stageHalfError w*2^j := by
  dsimp only
  have hj : j ≤ 2^j := by
    clear hn
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Nat.pow_succ]
      have h := Nat.two_pow_pos j
      omega
  by_cases hr : w.length ≤ j
  ·
    have H := Nat.mul_le_mul_left (2^w.length)
      (show 2^j*(w.length-1)+j ≤ 2^j*w.length from by
        have h : w.length = (w.length-1)+1 := by omega
        conv_rhs => rw [h]
        rw [Nat.mul_add, Nat.mul_one]
        omega)
    have hk : 2^w.length*w.length ≤ 2^w.length*w.length*2^j :=
      Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)
    have H' : 2^w.length*(2^j*(w.length-1)+j) ≤ (2^w.length*w.length)*2^j :=
      H.trans_eq (by ac_rfl)
    cases d
    · simpa only [Bool.false_eq_true, ite_false] using (by
        have h := lexStageStartCount_discrepancy j n w hw hr hn
        dsimp only at h
        rw [stageHalfError, Nat.add_mul, Nat.mul_assoc]
        rw [Nat.pow_succ] at h
        omega : 2^w.length*lexStageStartCount j n w ≤ n+stageHalfError w*2^j ∧
          n ≤ 2^w.length*lexStageStartCount j n w+stageHalfError w*2^j)
    · simpa only [ite_true] using (by
        have h := reverseLexStageStartCount_discrepancy j n w hw hr hn
        dsimp only at h
        rw [stageHalfError, Nat.add_mul, Nat.mul_assoc]
        rw [Nat.pow_succ] at h
        omega : 2^w.length*finiteWordStartCount (lexStage j).reverse n w ≤
          n+stageHalfError w*2^j ∧
          n ≤ 2^w.length*finiteWordStartCount (lexStage j).reverse n w+stageHalfError w*2^j)
  · let v := if d then (lexStage j).reverse else lexStage j
    have h := (finiteWordStartCount_extension v w (Nat.zero_le n)).2
    have h : finiteWordStartCount v n w ≤ n := by
      simpa only [finiteWordStartCount, Finset.sum_range_zero, Nat.zero_add, Nat.sub_zero] using h
    have hb : n ≤ w.length*2^j := by
      rw [lexStage_length] at hn
      exact hn.trans (Nat.mul_le_mul_right _ (by omega))
    have hh := Nat.mul_le_mul_left (2^w.length) (h.trans hb)
    rw [← Nat.mul_assoc] at hh
    have hn' := hb.trans (Nat.le_mul_of_pos_left (w.length*2^j) (Nat.two_pow_pos w.length))
    rw [← Nat.mul_assoc] at hn'
    change 2^w.length*finiteWordStartCount v n w ≤ _ ∧ _ ≤
      2^w.length*finiteWordStartCount v n w+_
    rw [stageHalfError, Nat.add_mul, Nat.mul_assoc]
    omega

end Agafonov.Algthermo.Storage
