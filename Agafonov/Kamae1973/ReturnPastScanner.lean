import Agafonov.Kamae1973.AbramovAgeHistoryTable
import Agafonov.Kamae1973.AbramovReturnShortage

/-!
# Finite past scanners and return-word normal form

The one-based backward scanner identifies a finite return word by
its ordered preceding ones. This is the finite-cylinder normal form
for Kamae (1973), equation (4.24).
-/

namespace Agafonov.Kamae1973

open scoped BigOperators

/-- A one-based age lookup in a finite chronological binary past. -/
noncomputable def returnPastBit {T : ℕ}
    (x : Fin T → Bool) (age : ℕ) : Bool := by
  classical
  exact if h : 0 < age ∧ age ≤ T then
    x ⟨T - age, by omega⟩
  else false

/-- The most recent one among the last A bits. -/
noncomputable def returnPastLatestAge (T A : ℕ)
    (x : Fin T → Bool) : Option (Fin A) := by
  classical
  let s : Finset (Fin A) :=
    Finset.univ.filter
      (fun a => returnPastBit x (a.val + 1) = true)
  exact if h : s.Nonempty then some (s.min' h) else none

/-- The nearest earlier one, measured by its positive age. -/
noncomputable def returnPastPreviousAge (T : ℕ)
    (x : Fin T → Bool) (age : ℕ) : Option ℕ := by
  classical
  let s : Finset ℕ :=
    (Finset.range (T + 1)).filter
      (fun b => age < b ∧ returnPastBit x b = true)
  exact if h : s.Nonempty then some (s.min' h) else none

/-- The j-th predecessor age, including the initial age at j=0. -/
noncomputable def returnPastAgeChain
    (T : ℕ) (x : Fin T → Bool) (age : ℕ) : ℕ → Option ℕ
  | 0 => some age
  | j + 1 =>
      (returnPastAgeChain T x age j).bind (returnPastPreviousAge T x)

/-- The p capped predecessor gaps, from oldest to newest. -/
noncomputable def returnPastHistoryTuple
    (T p K A : ℕ) (x : Fin T → Bool) (a : Fin A) :
    Fin p → Fin (K + 1) :=
  fun i =>
    let older :=
      (returnPastAgeChain T x (a.val + 1) (p - i.val)).getD 0
    let newer :=
      (returnPastAgeChain T x (a.val + 1) (p - i.val - 1)).getD 0
    ⟨min (older - newer) K,
      Nat.lt_succ_of_le (min_le_right _ _)⟩

/-- The finite approximation to the stationary-time age/history partition. -/
noncomputable def returnFiniteHistoryPartition
    (T p K A : ℕ) (x : Fin T → Bool) :
    ReturnAgeAtom p K A :=
  match returnPastLatestAge T A x with
  | none => none
  | some a => some (a, returnPastHistoryTuple T p K A x a)

/-- Exact gap tuples whose total positive span is at most R, as a finite set. -/
noncomputable def returnGapSpanSet (p R : ℕ) : Finset (ReturnGapTuple p) :=
  ((Finset.univ : Finset (Fin p → Fin (R + 1))).filter
    (fun e => (∑ i : Fin p, ((e i).val + 1)) ≤ R)).image
      (fun e i => (e i).val)

/-- Membership is equivalent to the physical span bound; Kamae (1973), (4.24). -/
theorem mem_returnGapSpanSet (p R : ℕ) (d : ReturnGapTuple p) :
    d ∈ returnGapSpanSet p R ↔ (∑ i : Fin p, (d i + 1)) ≤ R := by
  classical
  unfold returnGapSpanSet
  constructor
  · intro h
    obtain ⟨e, he, hval⟩ := Finset.mem_image.mp h
    have hspan := (Finset.mem_filter.mp he).2
    have hd : (fun i : Fin p => (e i).val) = d := hval
    subst d
    exact hspan
  · intro hspan
    let e : Fin p → Fin (R + 1) := fun i =>
      ⟨d i, by
        have hterm : d i + 1 ≤ ∑ j : Fin p, (d j + 1) := by
          apply Finset.single_le_sum
            (f := fun j : Fin p => d j + 1)
            (fun j _ => Nat.zero_le _)
            (Finset.mem_univ i)
        omega⟩
    refine Finset.mem_image.mpr ⟨e, ?_, ?_⟩
    · apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ e, ?_⟩
      simpa only [e, Fin.val_mk] using hspan
    · funext i
      rfl

/-- Every marked age lies in the finite window. -/
private theorem returnPastBit_true_bounds {T : ℕ}
    (x : Fin T → Bool) (b : ℕ)
    (hb : returnPastBit x b = true) : 0 < b ∧ b ≤ T := by
  unfold returnPastBit at hb
  split_ifs at hb with h
  · exact h

/-- The least recent marked age is characterized by the marked
location and the absence of younger marks. -/
private theorem returnPastLatestAge_some_iff {T A : ℕ}
    (x : Fin T → Bool) (a : Fin A) :
    returnPastLatestAge T A x = some a ↔
      returnPastBit x (a.val + 1) = true ∧
      ∀ b : ℕ, 0 < b → b < a.val + 1 →
        returnPastBit x b = false := by
  classical
  let s : Finset (Fin A) :=
    Finset.univ.filter (fun v => returnPastBit x (v.val + 1) = true)
  have hsdef :
      returnPastLatestAge T A x =
        if h : s.Nonempty then some (s.min' h) else none := rfl
  rw [hsdef]
  constructor
  · intro h
    split_ifs at h with hs
    · have hmin : s.min' hs = a := Option.some.inj h
      have ha : a ∈ s := hmin ▸ Finset.min'_mem s hs
      have haBit : returnPastBit x (a.val + 1) = true :=
        (Finset.mem_filter.mp ha).2
      refine ⟨haBit, ?_⟩
      intro b hb hba
      have hbA : b - 1 < A := by
        have haA := a.isLt
        omega
      let v : Fin A := ⟨b - 1, hbA⟩
      have hv : v.val + 1 = b := by
        dsimp [v]
        omega
      by_cases hbBit : returnPastBit x b = true
      · have hvMem : v ∈ s := by
          simp [s, hv, hbBit]
        have hminle := Finset.min'_le s v hvMem
        rw [hmin] at hminle
        have hvl : v < a := by
          change b - 1 < a.val
          omega
        exact (not_le_of_gt hvl hminle).elim
      · cases hbit : returnPastBit x b with
        | false => rfl
        | true => exact (hbBit hbit).elim
  · rintro ⟨haBit, hYoung⟩
    have haMem : a ∈ s := by simp [s, haBit]
    have hs : s.Nonempty := ⟨a, haMem⟩
    have heq : s.min' hs = a := by
      apply le_antisymm
      · exact Finset.min'_le s a haMem
      · by_contra h
        have hlt : s.min' hs < a := lt_of_not_ge h
        have hmemb := Finset.min'_mem s hs
        have hmark : returnPastBit x ((s.min' hs).val + 1) = true :=
          (Finset.mem_filter.mp hmemb).2
        have hzero := hYoung ((s.min' hs).val + 1)
          (Nat.succ_pos _) (by have hv : (s.min' hs).val < a.val := hlt; omega)
        rw [hmark] at hzero
        cases hzero
    simp [hs, heq]

/-- The preceding marked age is exactly the next marked point, with
no marks at intermediate ages. -/
private theorem returnPastPreviousAge_some_iff {T : ℕ}
    (x : Fin T → Bool) (age b : ℕ) :
    returnPastPreviousAge T x age = some b ↔
      age < b ∧ b ≤ T ∧ returnPastBit x b = true ∧
      ∀ c : ℕ, age < c → c < b → returnPastBit x c = false := by
  classical
  let s : Finset ℕ :=
    (Finset.range (T + 1)).filter
      (fun v => age < v ∧ returnPastBit x v = true)
  have hsdef :
      returnPastPreviousAge T x age =
        if h : s.Nonempty then some (s.min' h) else none := rfl
  rw [hsdef]
  constructor
  · intro h
    split_ifs at h with hs
    · have hmin : s.min' hs = b := Option.some.inj h
      have hbmem : b ∈ s := hmin ▸ Finset.min'_mem s hs
      have hbdata := Finset.mem_filter.mp hbmem
      have hbT : b ≤ T := by
        have hlt : b < T + 1 := Finset.mem_range.mp hbdata.1
        omega
      refine ⟨hbdata.2.1, hbT, hbdata.2.2, ?_⟩
      intro c hc hcb
      by_cases hmark : returnPastBit x c = true
      · have hcmem : c ∈ s := by
          apply Finset.mem_filter.mpr
          exact ⟨Finset.mem_range.mpr (by omega), ⟨hc, hmark⟩⟩
        have hminle := Finset.min'_le s c hcmem
        rw [hmin] at hminle
        omega
      · cases hv : returnPastBit x c with
        | false => rfl
        | true => exact (hmark hv).elim
  · rintro ⟨hab, hbT, hbBit, hbetween⟩
    have hbmem : b ∈ s := by
      apply Finset.mem_filter.mpr
      exact ⟨Finset.mem_range.mpr (by omega), ⟨hab, hbBit⟩⟩
    have hs : s.Nonempty := ⟨b, hbmem⟩
    have heq : s.min' hs = b := by
      apply le_antisymm
      · exact Finset.min'_le s b hbmem
      · by_contra h
        have hlt : s.min' hs < b := lt_of_not_ge h
        have hmemb := Finset.mem_filter.mp (Finset.min'_mem s hs)
        have hmark : returnPastBit x (s.min' hs) = true := hmemb.2.2
        have hz := hbetween (s.min' hs) hmemb.2.1 hlt
        rw [hmark] at hz
        cases hz
    simp [hs, heq]

/-- A return prefix is at most the position of the last one. -/
private theorem returnPastPrefix_le_last {p : ℕ}
    (d : ReturnGapTuple p) (t : Fin (p + 1)) :
    returnGapPrefix d t ≤ returnGapPrefix d (Fin.last p) := by
  have hlast :
      returnGapPrefix d (Fin.last p) =
        ∑ i : Fin p, (d i + 1) := by
    simp [returnGapPrefix]
  rw [hlast]
  unfold returnGapPrefix
  apply Finset.sum_le_sum
  intro i _
  split_ifs <;> omega

/-- Advancing a return prefix adds one positive gap. -/
private theorem returnPastPrefix_step {p : ℕ}
    (d : ReturnGapTuple p) (t : ℕ) (ht : t < p) :
    returnGapPrefix d ⟨t + 1, by omega⟩ =
      returnGapPrefix d ⟨t, by omega⟩ + d ⟨t, ht⟩ + 1 := by
  classical
  let u : Fin p := ⟨t, ht⟩
  have hterm (i : Fin p) :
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
    (∑ i : Fin p, (if i.val < t + 1 then d i + 1 else 0)) =
      (∑ i : Fin p, (if i.val < t then d i + 1 else 0)) + d u + 1
  calc
    (∑ i : Fin p, (if i.val < t + 1 then d i + 1 else 0)) =
      ∑ i : Fin p,
        ((if i.val < t then d i + 1 else 0) +
          (if i = u then d i + 1 else 0)) := by
      apply Finset.sum_congr rfl
      intro i _
      exact hterm i
    _ = (∑ i : Fin p, (if i.val < t then d i + 1 else 0)) +
        (∑ i : Fin p, (if i = u then d i + 1 else 0)) :=
      Finset.sum_add_distrib
    _ = (∑ i : Fin p, (if i.val < t then d i + 1 else 0)) +
        d u + 1 := by
      simp [add_assoc]

/-- Return prefix positions increase strictly with their indices. -/
private theorem returnPastPrefix_strictMono {p : ℕ}
    (d : ReturnGapTuple p) : StrictMono (returnGapPrefix d) := by
  have hmono : Monotone (returnGapPrefix d) := by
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
  intro t u htu
  have ht : t.val < p := by
    have hh : t.val < u.val := htu
    have hu := u.isLt
    omega
  let v : Fin (p + 1) := ⟨t.val + 1, by omega⟩
  have hstep := returnPastPrefix_step d t.val ht
  have hfirst : returnGapPrefix d t < returnGapPrefix d v := by
    change returnGapPrefix d v =
      returnGapPrefix d t + d ⟨t.val, ht⟩ + 1 at hstep
    omega
  have hle : v ≤ u := by
    change t.val + 1 ≤ u.val
    have hh : t.val < u.val := htu
    omega
  exact hfirst.trans_le (hmono hle)

/-- The age of the j-th most recent one in a return word with a
trailing zero string. The reversal accounts for oldest-first tuples. -/
private def returnPastTargetAge {p : ℕ}
    (d : ReturnGapTuple p) (a : ℕ) (j : Fin (p + 1)) : ℕ :=
  a + 1 +
    (returnGapPrefix d (Fin.last p) -
      returnGapPrefix d (Fin.rev j))

private theorem returnPastTargetAge_zero {p : ℕ}
    (d : ReturnGapTuple p) (a : ℕ) :
    returnPastTargetAge d a 0 = a + 1 := by
  have hrev :
      Fin.rev (0 : Fin (p + 1)) = Fin.last p := by
    apply Fin.ext
    simp only [Fin.val_rev, Fin.val_zero, Fin.val_last]
    omega
  unfold returnPastTargetAge
  rw [hrev, Nat.sub_self, Nat.add_zero]

private theorem returnPastTargetAge_last {p : ℕ}
    (d : ReturnGapTuple p) (a : ℕ) :
    returnPastTargetAge d a (Fin.last p) =
      returnGapWordLength d + a := by
  have hrev :
      Fin.rev (Fin.last p) = (0 : Fin (p + 1)) := by
    apply Fin.ext
    simp only [Fin.val_rev, Fin.val_last, Fin.val_zero]
    omega
  have hz : returnGapPrefix d (0 : Fin (p + 1)) = 0 := by
    simp [returnGapPrefix]
  have hlast := returnGapPrefix_last d
  unfold returnPastTargetAge
  rw [hrev, hz]
  omega

private theorem returnPastTargetAge_lower {p : ℕ}
    (d : ReturnGapTuple p) (a : ℕ) (j : Fin (p + 1)) :
    a + 1 ≤ returnPastTargetAge d a j := by
  unfold returnPastTargetAge
  omega

private theorem returnPastTargetAge_upper {p : ℕ}
    (d : ReturnGapTuple p) (a : ℕ) (j : Fin (p + 1)) :
    returnPastTargetAge d a j ≤ returnGapWordLength d + a := by
  have hlast := returnGapPrefix_last d
  have hprefix := returnPastPrefix_le_last d (Fin.rev j)
  unfold returnPastTargetAge
  omega

private theorem returnPastTargetAge_strictMono {p : ℕ}
    (d : ReturnGapTuple p) (a : ℕ) :
    StrictMono (returnPastTargetAge d a) := by
  intro i j hij
  have hrev : Fin.rev j < Fin.rev i := by
    change (Fin.rev j).val < (Fin.rev i).val
    simp only [Fin.val_rev]
    have hv : i.val < j.val := hij
    omega
  have hprefix :=
    returnPastPrefix_strictMono d hrev
  have hboundI := returnPastPrefix_le_last d (Fin.rev i)
  have hboundJ := returnPastPrefix_le_last d (Fin.rev j)
  unfold returnPastTargetAge
  omega

/-- The age difference between the i-th oldest gap endpoints is
exactly the positive length d_i+1. -/
private theorem returnPastTargetAge_gap {p : ℕ}
    (d : ReturnGapTuple p) (a : ℕ) (i : Fin p) :
    returnPastTargetAge d a ⟨p - i.val, by omega⟩ -
      returnPastTargetAge d a ⟨p - i.val - 1, by omega⟩ =
        d i + 1 := by
  have hrevOlder :
      Fin.rev (⟨p - i.val, by omega⟩ : Fin (p + 1)) =
        (⟨i.val, by omega⟩ : Fin (p + 1)) := by
    apply Fin.ext
    simp only [Fin.val_rev]
    omega
  have hrevNewer :
      Fin.rev (⟨p - i.val - 1, by omega⟩ : Fin (p + 1)) =
        (⟨i.val + 1, by omega⟩ : Fin (p + 1)) := by
    apply Fin.ext
    simp only [Fin.val_rev]
    omega
  let lo : Fin (p + 1) := ⟨i.val, by omega⟩
  let hi : Fin (p + 1) := ⟨i.val + 1, by omega⟩
  have hstep :
      returnGapPrefix d hi = returnGapPrefix d lo + d i + 1 := by
    simpa only [lo, hi] using returnPastPrefix_step d i.val i.isLt
  have hle : returnGapPrefix d hi ≤ returnGapPrefix d (Fin.last p) :=
    returnPastPrefix_le_last d hi
  have hle' : returnGapPrefix d lo ≤ returnGapPrefix d (Fin.last p) :=
    returnPastPrefix_le_last d lo
  have hdiff :
      returnGapPrefix d (Fin.last p) - returnGapPrefix d lo =
        returnGapPrefix d (Fin.last p) - returnGapPrefix d hi +
          (d i + 1) := by
    have hdecompLo := Nat.sub_add_cancel hle'
    have hdecompHi := Nat.sub_add_cancel hle
    omega
  unfold returnPastTargetAge
  rw [hrevOlder, hrevNewer]
  change
    (a + 1 + (returnGapPrefix d (Fin.last p) - returnGapPrefix d lo)) -
      (a + 1 + (returnGapPrefix d (Fin.last p) - returnGapPrefix d hi)) =
        d i + 1
  rw [hdiff]
  omega

/-- A finite suffix is an ofFn word with its indices translated by
the offset from the left edge of the window. -/
private theorem returnPastDrop_ofFn {T W : ℕ}
    (x : Fin T → Bool) (hW : W ≤ T) :
    (List.ofFn x).drop (T - W) =
      List.ofFn (fun i : Fin W => x ⟨T - W + i.val, by omega⟩) := by
  apply List.ext_getElem
  · simp only [List.length_drop, List.length_ofFn]
    omega
  · intro i _hi _hj
    simp only [List.getElem_drop, List.getElem_ofFn]

/-- At a positive age within the suffix, the age lookup is precisely
the corresponding ofFn array entry. -/
private theorem returnPastBit_suffix {T W : ℕ}
    (x : Fin T → Bool) (hW : W ≤ T)
    (b : ℕ) (hb : 0 < b) (hbW : b ≤ W) :
    returnPastBit x b =
      x ⟨T - W + (W - b), by omega⟩ := by
  have hbT : b ≤ T := hbW.trans hW
  unfold returnPastBit
  rw [dif_pos ⟨hb, hbT⟩]
  apply congrArg x
  apply Fin.ext
  dsimp
  omega

/-- A one in the right-tailed return word is exactly a marked
predecessor age in newest-first order. -/
private theorem returnPastRightTail_bit {p : ℕ}
    (d : ReturnGapTuple p) (a b : ℕ)
    (hb : 0 < b)
    (hbW : b ≤ returnGapWordLength d + a) :
    returnGapRightTailWord d a
      ⟨returnGapWordLength d + a - b, by omega⟩ =
      decide (∃ j : Fin (p + 1), b = returnPastTargetAge d a j) := by
  classical
  change
    decide (∃ t : Fin (p + 1),
      returnGapWordLength d + a - b = returnGapPrefix d t) =
    decide (∃ j : Fin (p + 1), b = returnPastTargetAge d a j)
  apply (decide_eq_decide).2
  constructor
  · rintro ⟨t, ht⟩
    refine ⟨Fin.rev t, ?_⟩
    have hle := returnPastPrefix_le_last d t
    have hlast := returnGapPrefix_last d
    change b = a + 1 +
      (returnGapPrefix d (Fin.last p) -
        returnGapPrefix d (Fin.rev (Fin.rev t)))
    rw [Fin.rev_rev]
    omega
  · rintro ⟨j, hj⟩
    refine ⟨Fin.rev j, ?_⟩
    have hle := returnPastPrefix_le_last d (Fin.rev j)
    have hlast := returnGapPrefix_last d
    change b = a + 1 +
      (returnGapPrefix d (Fin.last p) -
        returnGapPrefix d (Fin.rev j)) at hj
    omega

/-- Equality with the right-tailed return word is equivalent to
the pointwise Boolean table at all ages in its finite window. -/
private theorem returnPastWindow_bits_iff {T p : ℕ}
    (x : Fin T → Bool) (d : ReturnGapTuple p) (a : ℕ)
    (hW : returnGapWordLength d + a ≤ T) :
    (List.ofFn x).drop (T - (returnGapWordLength d + a)) =
        List.ofFn (returnGapRightTailWord d a) ↔
      ∀ b : ℕ, 0 < b → b ≤ returnGapWordLength d + a →
        returnPastBit x b =
          decide (∃ j : Fin (p + 1),
            b = returnPastTargetAge d a j) := by
  let W := returnGapWordLength d + a
  have hdrop := returnPastDrop_ofFn x hW
  rw [hdrop]
  constructor
  · intro h b hb hbW
    have hfun := List.ofFn_inj.mp h
    have heq := congrFun hfun (⟨W - b, by dsimp [W]; omega⟩ : Fin W)
    have hbit := returnPastBit_suffix x hW b hb hbW
    have hword := returnPastRightTail_bit d a b hb hbW
    calc
      returnPastBit x b =
          x ⟨T - W + (W - b), by omega⟩ := hbit
      _ = returnGapRightTailWord d a ⟨W - b, by omega⟩ := heq
      _ = decide (∃ j : Fin (p + 1),
          b = returnPastTargetAge d a j) := hword
  · intro h
    apply List.ofFn_inj.mpr
    funext i
    let b := W - i.val
    have hb : 0 < b := by
      dsimp [b]
      have hi := i.isLt
      omega
    have hbW : b ≤ W := by dsimp [b]; omega
    have hbidx : W - b = i.val := by
      dsimp [b]
      have hi := i.isLt
      omega
    have hbit := returnPastBit_suffix x hW b hb hbW
    have hword := returnPastRightTail_bit d a b hb hbW
    calc
      x ⟨T - W + i.val, by omega⟩ =
          returnPastBit x b := by
        rw [hbit]
        apply congrArg x
        apply Fin.ext
        dsimp
        omega
      _ = decide (∃ j : Fin (p + 1),
            b = returnPastTargetAge d a j) := h b hb hbW
      _ = returnGapRightTailWord d a i := by
        rw [← hword]
        apply congrArg (returnGapRightTailWord d a)
        apply Fin.ext
        exact hbidx

/-- If a finite increasing list of marked ages leaves an intermediate
age unmarked, that age lies strictly between adjacent marks. -/
private theorem returnPastTarget_between {p : ℕ}
    (d : ReturnGapTuple p) (a b : ℕ)
    (hfirst : returnPastTargetAge d a 0 ≤ b)
    (hlast : b < returnPastTargetAge d a (Fin.last p))
    (hmissing : ∀ j : Fin (p + 1), b ≠ returnPastTargetAge d a j) :
    ∃ j : Fin p,
      returnPastTargetAge d a j.castSucc < b ∧
        b < returnPastTargetAge d a j.succ := by
  classical
  let s : Finset (Fin (p + 1)) :=
    Finset.univ.filter (fun j => b < returnPastTargetAge d a j)
  have hs : s.Nonempty := by
    refine ⟨Fin.last p, ?_⟩
    simp [s, hlast]
  let k : Fin (p + 1) := s.min' hs
  have hkMem : k ∈ s := Finset.min'_mem s hs
  have hk : b < returnPastTargetAge d a k :=
    (Finset.mem_filter.mp hkMem).2
  have hkpos : 0 < k.val := by
    by_contra hh
    have hkzero : k = 0 := by
      apply Fin.ext
      change k.val = 0
      omega
    rw [hkzero] at hk
    omega
  let j : Fin p := ⟨k.val - 1, by have hkt := k.isLt; omega⟩
  have hjsucc : j.succ = k := by
    apply Fin.ext
    dsimp [j]
    omega
  have hjlt : j.castSucc < k := by
    change j.val < k.val
    dsimp [j]
    omega
  have hnot : ¬ b < returnPastTargetAge d a j.castSucc := by
    intro h
    have hjmem : j.castSucc ∈ s := by simp [s, h]
    have hmin : k ≤ j.castSucc := Finset.min'_le s j.castSucc hjmem
    exact (not_le_of_gt hjlt hmin).elim
  refine ⟨j, ?_, ?_⟩
  · have hne := hmissing j.castSucc
    omega
  · rw [hjsucc]
    exact hk

/-- The elementary Boolean normal form: only the prescribed return
ages are marked, and all intervals between consecutive marks are zero. -/
private def returnPastTargetPattern {T p : ℕ}
    (x : Fin T → Bool) (d : ReturnGapTuple p) (a : ℕ) : Prop :=
  (∀ b : ℕ, 0 < b → b < a + 1 → returnPastBit x b = false) ∧
  (∀ j : Fin (p + 1),
    returnPastBit x (returnPastTargetAge d a j) = true) ∧
  (∀ j : Fin p, ∀ b : ℕ,
    returnPastTargetAge d a j.castSucc < b →
      b < returnPastTargetAge d a j.succ →
        returnPastBit x b = false)

/-- The Boolean age pattern is equivalent to its complete
pointwise truth table on the finite suffix. -/
private theorem returnPastTargetPattern_iff_bits {T p : ℕ}
    (x : Fin T → Bool) (d : ReturnGapTuple p) (a : ℕ)
    (_hW : returnGapWordLength d + a ≤ T) :
    returnPastTargetPattern x d a ↔
      ∀ b : ℕ, 0 < b → b ≤ returnGapWordLength d + a →
        returnPastBit x b =
          decide (∃ j : Fin (p + 1),
            b = returnPastTargetAge d a j) := by
  classical
  have hstrict := returnPastTargetAge_strictMono d a
  constructor
  · rintro ⟨hYoung, hmark, hbetween⟩ b hb hbW
    by_cases hex : ∃ j : Fin (p + 1), b = returnPastTargetAge d a j
    · obtain ⟨j, rfl⟩ := hex
      rw [hmark j]
      simp
    · have hzero : returnPastBit x b = false := by
        by_cases hsmall : b < a + 1
        · exact hYoung b hb hsmall
        · have hfirst : returnPastTargetAge d a 0 ≤ b := by
            rw [returnPastTargetAge_zero]
            omega
          have hlast : b ≤ returnPastTargetAge d a (Fin.last p) := by
            rw [returnPastTargetAge_last]
            exact hbW
          have hlastLt : b < returnPastTargetAge d a (Fin.last p) := by
            rcases lt_or_eq_of_le hlast with hlt | heq
            · exact hlt
            · exact (hex ⟨Fin.last p, heq⟩).elim
          have hmissing : ∀ j : Fin (p + 1),
              b ≠ returnPastTargetAge d a j :=
            fun j h => hex ⟨j, h⟩
          obtain ⟨j, hjlo, hjhi⟩ :=
            returnPastTarget_between d a b hfirst hlastLt hmissing
          exact hbetween j b hjlo hjhi
      rw [hzero]
      simp [hex]
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · intro b hb hsmall
      have hbW : b ≤ returnGapWordLength d + a := by
        have hpos := returnGapWordLength_pos d
        omega
      have hex : ¬ ∃ j : Fin (p + 1),
          b = returnPastTargetAge d a j := by
        rintro ⟨j, hj⟩
        have hlow := returnPastTargetAge_lower d a j
        omega
      simpa [hex] using h b hb hbW
    · intro j
      have hlo := returnPastTargetAge_lower d a j
      have hhi := returnPastTargetAge_upper d a j
      have hmark : ∃ k : Fin (p + 1),
          returnPastTargetAge d a j = returnPastTargetAge d a k :=
        ⟨j, rfl⟩
      simpa [hmark] using
        h (returnPastTargetAge d a j) (by omega) hhi
    · intro j b hlo hhi
      have hlow := returnPastTargetAge_lower d a j.castSucc
      have hhigh := returnPastTargetAge_upper d a j.succ
      have hb : 0 < b := by omega
      have hbW : b ≤ returnGapWordLength d + a := by omega
      have hex : ¬ ∃ k : Fin (p + 1),
          b = returnPastTargetAge d a k := by
        rintro ⟨k, hk⟩
        by_cases hkj : k ≤ j.castSucc
        · have hle := hstrict.monotone hkj
          omega
        · have hjk : j.succ ≤ k := by
            have hval : j.castSucc < k := lt_of_not_ge hkj
            change j.val + 1 ≤ k.val
            have hval' : j.val < k.val := hval
            omega
          have hle := hstrict.monotone hjk
          omega
      simpa [hex] using h b hb hbW

/-- Following the chain once is the same as applying the previous-age
scanner to the just-discovered age. -/
private theorem returnPastChain_step_of_values {T A p : ℕ}
    (x : Fin T → Bool) (a : Fin A) (d : ReturnGapTuple p)
    (hchain : ∀ j : Fin (p + 1),
      returnPastAgeChain T x (a.val + 1) j.val =
        some (returnPastTargetAge d a.val j))
    (j : Fin p) :
    returnPastPreviousAge T x (returnPastTargetAge d a.val j.castSucc) =
      some (returnPastTargetAge d a.val j.succ) := by
  have hprev :
      returnPastAgeChain T x (a.val + 1) j.val =
        some (returnPastTargetAge d a.val j.castSucc) := by
    simpa only [Fin.val_castSucc] using hchain j.castSucc
  have hnext := hchain j.succ
  change
    (returnPastAgeChain T x (a.val + 1) j.val).bind
      (returnPastPreviousAge T x) =
        some (returnPastTargetAge d a.val j.succ) at hnext
  rw [hprev] at hnext
  simpa only [Option.bind_some] using hnext

/-- The finite scan with all p predecessors found is equivalent
to the ordered marked-age normal form. -/
private theorem returnPastChain_iff_pattern {T A p : ℕ}
    (x : Fin T → Bool) (a : Fin A) (d : ReturnGapTuple p)
    (hspan : returnGapWordLength d + a.val ≤ T) :
    (returnPastLatestAge T A x = some a ∧
      ∀ j : Fin (p + 1),
        returnPastAgeChain T x (a.val + 1) j.val =
          some (returnPastTargetAge d a.val j)) ↔
      returnPastTargetPattern x d a.val := by
  have hstrict := returnPastTargetAge_strictMono d a.val
  constructor
  · rintro ⟨hlatest, hchain⟩
    have hyoung :=
      (returnPastLatestAge_some_iff x a).mp hlatest
    have hstep (j : Fin p) :=
      returnPastChain_step_of_values x a d hchain j
    have hmarks : ∀ j : Fin (p + 1),
        returnPastBit x (returnPastTargetAge d a.val j) = true := by
      intro j
      by_cases hjzero : j.val = 0
      · have hzero : j = 0 := Fin.ext hjzero
        rw [hzero, returnPastTargetAge_zero]
        exact hyoung.1
      · let i : Fin p := ⟨j.val - 1, by omega⟩
        have hisucc : i.succ = j := by
          apply Fin.ext
          dsimp [i]
          omega
        rw [← hisucc]
        exact ((returnPastPreviousAge_some_iff
          x (returnPastTargetAge d a.val i.castSucc)
            (returnPastTargetAge d a.val i.succ)).mp (hstep i)).2.2.1
    refine ⟨hyoung.2, hmarks, ?_⟩
    intro j b hlo hhi
    exact ((returnPastPreviousAge_some_iff
      x (returnPastTargetAge d a.val j.castSucc)
        (returnPastTargetAge d a.val j.succ)).mp (hstep j)).2.2.2 b hlo hhi
  · rintro ⟨hYoung, hmarks, hbetween⟩
    have hlatest : returnPastLatestAge T A x = some a := by
      apply (returnPastLatestAge_some_iff x a).2
      refine ⟨?_, hYoung⟩
      rw [← returnPastTargetAge_zero d a.val]
      exact hmarks 0
    have hrec : ∀ (n : ℕ) (hn : n ≤ p),
        returnPastAgeChain T x (a.val + 1) n =
          some (returnPastTargetAge d a.val ⟨n, by omega⟩) := by
      intro n
      induction n with
      | zero =>
          intro _hn
          change some (a.val + 1) =
            some (returnPastTargetAge d a.val 0)
          rw [returnPastTargetAge_zero]
      | succ n ih =>
          intro hn
          have hnp : n < p := by omega
          let j : Fin p := ⟨n, hnp⟩
          have hstep :
              returnPastPreviousAge T x
                  (returnPastTargetAge d a.val j.castSucc) =
                some (returnPastTargetAge d a.val j.succ) := by
            apply (returnPastPreviousAge_some_iff x _ _).2
            refine ⟨?_, ?_, hmarks j.succ, hbetween j⟩
            · exact hstrict (by
                change j.val < j.val + 1
                omega)
            · exact (returnPastTargetAge_upper d a.val j.succ).trans hspan
          change
            (returnPastAgeChain T x (a.val + 1) n).bind
              (returnPastPreviousAge T x) =
                some (returnPastTargetAge d a.val ⟨n + 1, by omega⟩)
          rw [ih (by omega)]
          change
            returnPastPreviousAge T x
                (returnPastTargetAge d a.val
                  (⟨n, by omega⟩ : Fin (p + 1))) =
              some (returnPastTargetAge d a.val
                (⟨n + 1, by omega⟩ : Fin (p + 1))) at hstep
          simpa only [Option.bind_some] using hstep
    refine ⟨hlatest, ?_⟩
    intro j
    exact hrec j.val (by omega)

/-- Normal form of a scanned window, with the correct reverse ordering
of finite predecessor ages; Kamae (1973), (4.24). -/
theorem returnPastWindow_eq_tail_iff {T A p : ℕ}
    (x : Fin T → Bool) (a : Fin A) (hAT : A ≤ T)
    (d : ReturnGapTuple p)
    (hspan : returnGapWordLength d + a.val ≤ T) :
    (returnPastLatestAge T A x = some a ∧
      ∀ j : Fin (p + 1),
        returnPastAgeChain T x (a.val + 1) j.val =
          some (a.val + 1 +
            (returnGapPrefix d (Fin.last p) -
              returnGapPrefix d (Fin.rev j)))) ↔
      (List.ofFn x).drop (T - (returnGapWordLength d + a.val)) =
        List.ofFn (returnGapRightTailWord d a.val) := by
  have _hAge : a.val + 1 ≤ T := by
    have ha := a.isLt
    omega
  exact (returnPastChain_iff_pattern x a d hspan).trans
    ((returnPastTargetPattern_iff_bits x d a.val hspan).trans
      (returnPastWindow_bits_iff x d a.val hspan).symm)

/-- The physical gap between successive scanned returns is the
corresponding entry of the capped oldest-first history. -/
theorem returnPastHistoryTuple_of_tail {T A p : ℕ} (K : ℕ)
    (x : Fin T → Bool) (a : Fin A) (hAT : A ≤ T)
    (d : ReturnGapTuple p)
    (hspan : returnGapWordLength d + a.val ≤ T)
    (hx : (List.ofFn x).drop (T - (returnGapWordLength d + a.val)) =
        List.ofFn (returnGapRightTailWord d a.val)) :
    returnPastHistoryTuple T p K A x a = returnGapCapTuple K d := by
  have hchain :=
    (returnPastWindow_eq_tail_iff x a hAT d hspan).mpr hx
  funext i
  apply Fin.ext
  have hOlder := hchain.2
    (⟨p - i.val, by omega⟩ : Fin (p + 1))
  have hNewer := hchain.2
    (⟨p - i.val - 1, by omega⟩ : Fin (p + 1))
  have hgap := returnPastTargetAge_gap d a.val i
  change
    min
      ((returnPastAgeChain T x (a.val + 1) (p - i.val)).getD 0 -
        (returnPastAgeChain T x (a.val + 1) (p - i.val - 1)).getD 0)
      K = min (d i + 1) K
  rw [hOlder, hNewer]
  simp only [Option.getD_some]
  exact congrArg (fun n : ℕ => min n K) hgap

/-- If a scan discovers a predecessor at step j+1, then it also
discovered a predecessor at step j. -/
private theorem returnPastChain_isSome_prev
    (T : ℕ) (x : Fin T → Bool) (age j : ℕ)
    (h : (returnPastAgeChain T x age (j + 1)).isSome) :
    (returnPastAgeChain T x age j).isSome := by
  cases hc : returnPastAgeChain T x age j with
  | none =>
      change
        ((returnPastAgeChain T x age j).bind
          (returnPastPreviousAge T x)).isSome at h
      simp [hc] at h
  | some v =>
      simp

/-- Discovery at a later step implies discovery at every earlier
step, including the initial age. -/
private theorem returnPastChain_isSome_of_le
    (T : ℕ) (x : Fin T → Bool) (age : ℕ) :
    ∀ (k j : ℕ), j ≤ k →
      (returnPastAgeChain T x age k).isSome →
        (returnPastAgeChain T x age j).isSome := by
  intro k
  induction k with
  | zero =>
      intro j hj h
      have hzero : j = 0 := by omega
      subst j
      exact h
  | succ k ih =>
      intro j hj h
      by_cases heq : j = k + 1
      · subst j
        exact h
      · exact ih j (by omega)
          (returnPastChain_isSome_prev T x age k h)

/-- The predecessor chain is found exactly when some exact tuple of
physical span within the window fits the right-tail normal form;
Kamae (1973), (4.24). -/
theorem returnPastAgeChain_isSome_iff {T A p : ℕ}
    (x : Fin T → Bool) (a : Fin A) (hAT : A ≤ T)
    (hlatest : returnPastLatestAge T A x = some a) :
    (returnPastAgeChain T x (a.val + 1) p).isSome ↔
      ∃ d ∈ returnGapSpanSet p (T - (a.val + 1)),
        (List.ofFn x).drop (T - (returnGapWordLength d + a.val)) =
          List.ofFn (returnGapRightTailWord d a.val) := by
  classical
  constructor
  · intro hsome
    let g : Fin (p + 1) → ℕ := fun j =>
      (returnPastAgeChain T x (a.val + 1) j.val).getD 0
    have hgSome (j : Fin (p + 1)) :
        returnPastAgeChain T x (a.val + 1) j.val = some (g j) := by
      have hj : j.val ≤ p := by omega
      have hs := returnPastChain_isSome_of_le T x (a.val + 1)
        p j.val hj hsome
      cases hc : returnPastAgeChain T x (a.val + 1) j.val with
      | none =>
          simp [hc] at hs
      | some v =>
          simp [g, hc]
    have hgzero : g 0 = a.val + 1 := by
      simp [g, returnPastAgeChain]
    have hstep (j : Fin p) :
        returnPastPreviousAge T x (g j.castSucc) =
          some (g j.succ) := by
      have hprev :
          returnPastAgeChain T x (a.val + 1) j.val = some (g j.castSucc) := by
        simpa only [Fin.val_castSucc] using hgSome j.castSucc
      have hnext := hgSome j.succ
      change
        (returnPastAgeChain T x (a.val + 1) j.val).bind
          (returnPastPreviousAge T x) = some (g j.succ) at hnext
      rw [hprev] at hnext
      simpa only [Option.bind_some] using hnext
    have hdata (j : Fin p) :
        g j.castSucc < g j.succ ∧
          g j.succ ≤ T ∧
            returnPastBit x (g j.succ) = true ∧
              ∀ b : ℕ, g j.castSucc < b → b < g j.succ →
                returnPastBit x b = false :=
      (returnPastPreviousAge_some_iff x _ _).mp (hstep j)
    have hlatestData := (returnPastLatestAge_some_iff x a).mp hlatest
    have hmarks (j : Fin (p + 1)) :
        returnPastBit x (g j) = true := by
      by_cases hz : j.val = 0
      · have hzero : j = 0 := Fin.ext hz
        rw [hzero, hgzero]
        exact hlatestData.1
      · let i : Fin p := ⟨j.val - 1, by omega⟩
        have hisucc : i.succ = j := by
          apply Fin.ext
          dsimp [i]
          omega
        rw [← hisucc]
        exact (hdata i).2.2.1
    have hlastBound : g (Fin.last p) ≤ T :=
      (returnPastBit_true_bounds x _ (hmarks (Fin.last p))).2
    let d : ReturnGapTuple p := fun i =>
      g ⟨p - i.val, by omega⟩ -
        g ⟨p - i.val - 1, by omega⟩ - 1
    have hinc (i : Fin p) :
        g ⟨p - i.val - 1, by omega⟩ <
          g ⟨p - i.val, by omega⟩ := by
      let j : Fin p := ⟨p - i.val - 1, by omega⟩
      have hprev :
          j.castSucc = (⟨p - i.val - 1, by omega⟩ : Fin (p + 1)) := by
        apply Fin.ext
        rfl
      have hnext :
          j.succ = (⟨p - i.val, by omega⟩ : Fin (p + 1)) := by
        apply Fin.ext
        dsimp [j]
        omega
      have hlt := (hdata j).1
      rw [hprev, hnext] at hlt
      exact hlt
    have hgap (i : Fin p) :
        d i + 1 =
          g ⟨p - i.val, by omega⟩ -
            g ⟨p - i.val - 1, by omega⟩ := by
      have hlt := hinc i
      dsimp [d]
      omega
    have hprefix : ∀ (t : ℕ) (ht : t ≤ p),
        returnGapPrefix d ⟨t, by omega⟩ +
          g ⟨p - t, by omega⟩ = g (Fin.last p) := by
      intro t
      induction t with
      | zero =>
          intro _ht
          change returnGapPrefix d (0 : Fin (p + 1)) +
            g (Fin.last p) = g (Fin.last p)
          simp [returnGapPrefix]
      | succ t ih =>
          intro ht
          have ht' : t < p := by omega
          have hprev := ih (by omega)
          have hstepPrefix := returnPastPrefix_step d t ht'
          have hgapT :
              d ⟨t, ht'⟩ + 1 =
                g ⟨p - t, by omega⟩ -
                  g ⟨p - t - 1, by omega⟩ := by
            simpa only [Fin.val_mk] using hgap (⟨t, ht'⟩ : Fin p)
          have hincT :
              g ⟨p - t - 1, by omega⟩ <
                g ⟨p - t, by omega⟩ := by
            simpa only [Fin.val_mk] using hinc (⟨t, ht'⟩ : Fin p)
          have hindex :
              (⟨p - (t + 1), by omega⟩ : Fin (p + 1)) =
                (⟨p - t - 1, by omega⟩ : Fin (p + 1)) := by
            apply Fin.ext
            change p - (t + 1) = p - t - 1
            omega
          change
            returnGapPrefix d ⟨t + 1, by omega⟩ +
              g ⟨p - (t + 1), by omega⟩ =
                g (Fin.last p)
          rw [hindex, hstepPrefix]
          omega
    have hfirstIndex :
        (⟨p - p, by omega⟩ : Fin (p + 1)) = 0 := by
      apply Fin.ext
      simp
    have hprefixLast := hprefix p le_rfl
    rw [hfirstIndex, hgzero] at hprefixLast
    have hlastIndex :
        (⟨p, by omega⟩ : Fin (p + 1)) = Fin.last p := by
      apply Fin.ext
      simp
    rw [hlastIndex] at hprefixLast
    have htarget (j : Fin (p + 1)) :
        returnPastTargetAge d a.val j = g j := by
      have hrev :
          Fin.rev j = (⟨p - j.val, by omega⟩ : Fin (p + 1)) := by
        apply Fin.ext
        simp only [Fin.val_rev]
        omega
      have hindex :
          (⟨p - (p - j.val), by omega⟩ : Fin (p + 1)) = j := by
        apply Fin.ext
        change p - (p - j.val) = j.val
        have hjlt := j.isLt
        omega
      have hpart := hprefix (p - j.val) (by omega)
      rw [hindex] at hpart
      have hle := returnPastPrefix_le_last d (Fin.rev j)
      have hlast := returnGapPrefix_last d
      unfold returnPastTargetAge
      rw [hrev] at hle ⊢
      have hsub :
          (returnGapPrefix d (Fin.last p) -
              returnGapPrefix d
                (⟨p - j.val, by omega⟩ : Fin (p + 1))) +
            returnGapPrefix d
              (⟨p - j.val, by omega⟩ : Fin (p + 1)) =
                returnGapPrefix d (Fin.last p) :=
        Nat.sub_add_cancel hle
      omega
    have hspan : returnGapWordLength d + a.val ≤ T := by
      have hlast := returnGapPrefix_last d
      omega
    have hmember : d ∈ returnGapSpanSet p (T - (a.val + 1)) := by
      apply (mem_returnGapSpanSet p (T - (a.val + 1)) d).2
      have hlen :
          returnGapWordLength d =
            (∑ i : Fin p, (d i + 1)) + 1 := rfl
      omega
    have hpattern : returnPastTargetPattern x d a.val := by
      refine ⟨hlatestData.2, ?_, ?_⟩
      · intro j
        rw [htarget j]
        exact hmarks j
      · intro j b hlo hhi
        rw [htarget j.castSucc] at hlo
        rw [htarget j.succ] at hhi
        exact (hdata j).2.2.2 b hlo hhi
    have hchain :
        returnPastLatestAge T A x = some a ∧
          ∀ j : Fin (p + 1),
            returnPastAgeChain T x (a.val + 1) j.val =
              some (returnPastTargetAge d a.val j) :=
      (returnPastChain_iff_pattern x a d hspan).2 hpattern
    refine ⟨d, hmember, ?_⟩
    exact (returnPastWindow_eq_tail_iff x a hAT d hspan).1 hchain
  · rintro ⟨d, hd, htail⟩
    have hspanData :=
      (mem_returnGapSpanSet p (T - (a.val + 1)) d).mp hd
    have hlen :
        returnGapWordLength d =
          (∑ i : Fin p, (d i + 1)) + 1 := rfl
    have hspan : returnGapWordLength d + a.val ≤ T := by
      omega
    have hchain :=
      (returnPastWindow_eq_tail_iff x a hAT d hspan).2 htail
    have hlast := hchain.2 (Fin.last p)
    change returnPastAgeChain T x (a.val + 1) p =
      some (returnPastTargetAge d a.val (Fin.last p)) at hlast
    rw [hlast]
    simp

end Agafonov.Kamae1973

#print axioms Agafonov.Kamae1973.mem_returnGapSpanSet
#print axioms Agafonov.Kamae1973.returnPastWindow_eq_tail_iff
#print axioms Agafonov.Kamae1973.returnPastHistoryTuple_of_tail
#print axioms Agafonov.Kamae1973.returnPastAgeChain_isSome_iff
