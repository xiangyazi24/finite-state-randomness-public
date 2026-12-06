module
public import Agafonov.Kamae1973.AbramovAgeHistoryTable
public import Agafonov.Kamae1973.AbramovReturnShortage
@[expose] public section

/-!
# Backward return ages in finite binary words

Kamae (1973), equation (4.24).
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
theorem returnPastBit_true_bounds {T : ℕ}
    (x : Fin T → Bool) (b : ℕ)
    (hb : returnPastBit x b = true) : 0 < b ∧ b ≤ T := by
  unfold returnPastBit at hb
  split_ifs at hb with h
  · exact h

/-- The least recent marked age is characterized by the marked
location and the absence of younger marks. -/
theorem returnPastLatestAge_some_iff {T A : ℕ}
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
theorem returnPastPreviousAge_some_iff {T : ℕ}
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
theorem returnPastPrefix_le_last {p : ℕ}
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
theorem returnPastPrefix_step {p : ℕ}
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
theorem returnPastPrefix_strictMono {p : ℕ}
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

end Agafonov.Kamae1973
