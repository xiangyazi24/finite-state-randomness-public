import Agafonov.Kamae1973.ReturnPastScanner
import Agafonov.Kamae1973.ReturnGapHistorySums
import Agafonov.Kamae1973.BlockWindowMarginal

/-!
# Finite masses of past-return scanner events

This module identifies scanner histories with finite return-word
cylinders and bounds unresolved histories by a physical-span shortage.
The identities are the finite-cylinder form of Kamae (1973),
Lemma 4.2, equations (4.14) and (4.20)–(4.24).
-/

namespace Agafonov.Kamae1973

open scoped BigOperators

/-- Dropping a prefix of a finite tuple's list representation extracts
exactly the corresponding final indexed window. -/
private theorem returnOfFn_drop {T k : ℕ} (hk : k ≤ T)
    (x : Fin T → Bool) :
    (List.ofFn x).drop (T - k) =
      List.ofFn (fun i : Fin k => x ⟨T - k + i.val, by omega⟩) := by
  apply List.ext_getElem
  · simp only [List.length_drop, List.length_ofFn]
    omega
  · intro i _hi _hj
    simp only [List.getElem_drop, List.getElem_ofFn]

/-- Equality of a list suffix is equality of the corresponding
indexed suffix; this removes the representation boundary. -/
private theorem returnOfFn_drop_eq_iff {T k : ℕ} (hk : k ≤ T)
    (x : Fin T → Bool) (w : Fin k → Bool) :
    (List.ofFn x).drop (T - k) = List.ofFn w ↔
      (fun i : Fin k => x ⟨T - k + i.val, by omega⟩) = w := by
  rw [returnOfFn_drop hk x]
  exact List.ofFn_inj

/-- The last k+1 letters of a word extended by its present bit
are precisely the last k past letters followed by that bit. -/
private theorem returnSnoc_window {T k : ℕ} (hk : k ≤ T)
    (x : Fin T → Bool) (b : Bool) :
    (fun j : Fin (k + 1) =>
      (Fin.snoc (α := fun _ => Bool) x b)
        ⟨T - k + j.val, by have := j.isLt; omega⟩) =
    Fin.snoc (α := fun _ => Bool)
      (fun i : Fin k => x ⟨T - k + i.val, by omega⟩) b := by
  funext j
  refine Fin.lastCases ?_ (fun i => ?_) j
  · have hidx :
        (⟨T - k + (Fin.last k).val, by omega⟩ : Fin (T + 1)) =
          Fin.last T := by
      apply Fin.ext
      simp only [Fin.val_last]
      omega
    simp only [hidx, Fin.snoc_last]
  · have hidx :
        (⟨T - k + i.castSucc.val, by omega⟩ : Fin (T + 1)) =
          (⟨T - k + i.val, by omega⟩ : Fin T).castSucc := by
      apply Fin.ext
      rfl
    rw [hidx, Fin.snoc_castSucc, Fin.snoc_castSucc]

/-- An extended word is determined by its original coordinates
and its last letter. -/
private theorem returnSnoc_eq_iff {k : ℕ}
    (u w : Fin k → Bool) (b c : Bool) :
    Fin.snoc (α := fun _ => Bool) u b =
        Fin.snoc (α := fun _ => Bool) w c ↔ u = w ∧ b = c := by
  constructor
  · intro h
    constructor
    · funext i
      have hi := congrFun h i.castSucc
      simpa only [Fin.snoc_castSucc] using hi
    · have hi := congrFun h (Fin.last k)
      simpa only [Fin.snoc_last] using hi
  · rintro ⟨rfl, rfl⟩
    rfl

/-- Windows ending in a fixed word: summing the free prefix gives
the word's cylinder. This is the stationarity marginalization in
Kamae (1973), Lemma 4.2, equations (4.20)–(4.23). -/
theorem returnPastWindow_suffix_sum (μ : BlockFamily Bool) {T k : ℕ} (hk : k ≤ T)
    (w : Fin k → Bool) (b : Bool) :
    (∑ x : Fin T → Bool,
      if (List.ofFn x).drop (T - k) = List.ofFn w then
        μ.law (T + 1) (Fin.snoc x b) else 0) =
      μ.law (k + 1) (Fin.snoc w b) := by
  classical
  let f : (Fin (k + 1) → Bool) → ℝ :=
    fun q => if q = Fin.snoc w b then 1 else 0
  have hwindow :
      (∑ y : Fin (T + 1) → Bool,
        μ.law (T + 1) y *
          f (fun j : Fin (k + 1) =>
            y ⟨T - k + j.val, by omega⟩)) =
        μ.law (k + 1) (Fin.snoc w b) := by
    calc
      _ = ∑ q : Fin (k + 1) → Bool,
            μ.law (k + 1) q * f q := by
          have hbound : (T - k) + (k + 1) ≤ T + 1 := by omega
          exact BlockFamily.sum_law_mul_window μ
            (i := T - k) (M := k + 1) (L := T + 1) hbound f
      _ = μ.law (k + 1) (Fin.snoc w b) := by
        simp [f]
  have hchange :
      (∑ y : Fin (T + 1) → Bool,
        μ.law (T + 1) y *
          f (fun j : Fin (k + 1) =>
            y ⟨T - k + j.val, by omega⟩)) =
      (∑ x : Fin T → Bool,
        if (List.ofFn x).drop (T - k) = List.ofFn w then
          μ.law (T + 1) (Fin.snoc x b) else 0) := by
    let e : Bool × (Fin T → Bool) ≃ (Fin (T + 1) → Bool) :=
      Fin.snocEquiv (fun _ : Fin (T + 1) => Bool)
    have he (z : Bool × (Fin T → Bool)) :
        e z = Fin.snoc (α := fun _ => Bool) z.2 z.1 := by
      rcases z with ⟨c, x⟩
      change
        Fin.snocEquiv (fun _ : Fin (T + 1) => Bool) (c, x) =
          Fin.snoc (α := fun _ => Bool) x c
      funext j
      simp only [Fin.snocEquiv_apply]
    calc
      _ = ∑ z : Bool × (Fin T → Bool),
          μ.law (T + 1) (e z) *
            f (fun j : Fin (k + 1) =>
              (e z) ⟨T - k + j.val, by omega⟩) := by
        exact (e.sum_comp
          (fun y : Fin (T + 1) → Bool =>
            μ.law (T + 1) y *
              f (fun j : Fin (k + 1) =>
                y ⟨T - k + j.val, by omega⟩))).symm
      _ = ∑ z : Bool × (Fin T → Bool),
          μ.law (T + 1) (Fin.snoc (α := fun _ => Bool) z.2 z.1) *
            f (fun j : Fin (k + 1) =>
              (Fin.snoc (α := fun _ => Bool) z.2 z.1)
                ⟨T - k + j.val, by have := j.isLt; omega⟩) := by
        apply Finset.sum_congr rfl
        intro z _
        rw [he z]
      _ = ∑ x : Fin T → Bool, ∑ c : Bool,
            μ.law (T + 1) (Fin.snoc x c) *
              (if (fun i : Fin k =>
                    x ⟨T - k + i.val, by omega⟩) = w ∧ c = b
                then 1 else 0) := by
        rw [Fintype.sum_prod_type, Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro x _
        apply Finset.sum_congr rfl
        intro c _
        rw [returnSnoc_window hk x c]
        have hsnoc :
            (Fin.snoc (α := fun _ => Bool)
              (fun i : Fin k => x ⟨T - k + i.val, by omega⟩) c =
                Fin.snoc (α := fun _ => Bool) w b) ↔
              (fun i : Fin k =>
                x ⟨T - k + i.val, by omega⟩) = w ∧ c = b :=
          returnSnoc_eq_iff _ _ _ _
        by_cases htarget :
            (fun i : Fin k =>
              x ⟨T - k + i.val, by omega⟩) = w ∧ c = b
        · have heq := hsnoc.mpr htarget
          simp only [f, if_pos heq, if_pos htarget]
        · have hne :
              Fin.snoc (α := fun _ => Bool)
                (fun i : Fin k => x ⟨T - k + i.val, by omega⟩) c ≠
                  Fin.snoc (α := fun _ => Bool) w b :=
            fun h => htarget (hsnoc.mp h)
          simp only [f, if_neg hne, if_neg htarget]
      _ = ∑ x : Fin T → Bool,
            if (fun i : Fin k =>
                x ⟨T - k + i.val, by omega⟩) = w
            then μ.law (T + 1) (Fin.snoc x b) else 0 := by
        apply Finset.sum_congr rfl
        intro x _
        by_cases hx :
            (fun i : Fin k =>
              x ⟨T - k + i.val, by omega⟩) = w
        · cases b <;> simp [hx]
        · simp [hx]
      _ = ∑ x : Fin T → Bool,
            if (List.ofFn x).drop (T - k) = List.ofFn w then
              μ.law (T + 1) (Fin.snoc x b) else 0 := by
        apply Finset.sum_congr rfl
        intro x _
        have hiff := returnOfFn_drop_eq_iff hk x w
        by_cases hpast :
            (fun i : Fin k => x ⟨T - k + i.val, by omega⟩) = w
        · have hlist :
              (List.ofFn x).drop (T - k) = List.ofFn w :=
            hiff.mpr hpast
          simp only [if_pos hpast, if_pos hlist]
        · have hlist :
              (List.ofFn x).drop (T - k) ≠ List.ofFn w :=
            fun h => hpast (hiff.mp h)
          simp only [if_neg hpast, if_neg hlist]
  exact hchange.symm.trans hwindow

/-- All specified predecessor returns precede the selected age
whenever their total positive span fits the available past. -/
private theorem returnSpan_mem_length
    {T A p : ℕ} (a : Fin A) (hAT : A ≤ T)
    (d : ReturnGapTuple p)
    (hd : d ∈ returnGapSpanSet p (T - (a.val + 1))) :
    returnGapWordLength d + a.val ≤ T := by
  have hage : a.val + 1 ≤ T :=
    Nat.succ_le_of_lt (lt_of_lt_of_le a.isLt hAT)
  have hspan := (mem_returnGapSpanSet p (T - (a.val + 1)) d).mp hd
  unfold returnGapWordLength
  omega

/-- An exact tail is uniquely determined by the scanned bits and the
number of predecessor gaps: capping at the full observation length
does not truncate any gap that fits in the observed past. -/
private theorem returnPastTail_unique
    {T A p : ℕ} (hAT : A ≤ T) (x : Fin T → Bool)
    (a : Fin A) (d e : ReturnGapTuple p)
    (hd : d ∈ returnGapSpanSet p (T - (a.val + 1)))
    (he : e ∈ returnGapSpanSet p (T - (a.val + 1)))
    (hxd : (List.ofFn x).drop
        (T - (returnGapWordLength d + a.val)) =
      List.ofFn (returnGapRightTailWord d a.val))
    (hxe : (List.ofFn x).drop
        (T - (returnGapWordLength e + a.val)) =
      List.ofFn (returnGapRightTailWord e a.val)) :
    d = e := by
  have hsd := returnSpan_mem_length a hAT d hd
  have hse := returnSpan_mem_length a hAT e he
  have hdc := returnPastHistoryTuple_of_tail T x a hAT d hsd hxd
  have hec := returnPastHistoryTuple_of_tail T x a hAT e hse hxe
  have hcap : returnGapCapTuple T d = returnGapCapTuple T e :=
    hdc.symm.trans hec
  funext i
  have htotald :=
    (mem_returnGapSpanSet p (T - (a.val + 1)) d).mp hd
  have htotale :=
    (mem_returnGapSpanSet p (T - (a.val + 1)) e).mp he
  have htermD : d i + 1 ≤ ∑ j : Fin p, (d j + 1) :=
    Finset.single_le_sum (f := fun j : Fin p => d j + 1)
      (fun j _ => Nat.zero_le _) (Finset.mem_univ i)
  have htermE : e i + 1 ≤ ∑ j : Fin p, (e j + 1) :=
    Finset.single_le_sum (f := fun j : Fin p => e j + 1)
      (fun j _ => Nat.zero_le _) (Finset.mem_univ i)
  have hboundD : d i + 1 ≤ T := by omega
  have hboundE : e i + 1 ≤ T := by omega
  have hcoord := congrArg Fin.val (congrFun hcap i)
  change min (d i + 1) T = min (e i + 1) T at hcoord
  rw [min_eq_left hboundD, min_eq_left hboundE] at hcoord
  omega

/-- The scanner partition identifies the latest return and its
capped history independently of the implementation of the search. -/
private theorem returnFiniteHistory_eq_some_iff
    (T p K A : ℕ) (x : Fin T → Bool)
    (a : Fin A) (v : Fin p → Fin (K + 1)) :
    returnFiniteHistoryPartition T p K A x = some (a, v) ↔
      returnPastLatestAge T A x = some a ∧
        returnPastHistoryTuple T p K A x a = v := by
  constructor
  · intro hp
    cases hlast : returnPastLatestAge T A x with
    | none =>
        simp [returnFiniteHistoryPartition, hlast] at hp
    | some a' =>
        have heq :
            (a', returnPastHistoryTuple T p K A x a') = (a, v) :=
          Option.some.inj (by
            simpa only [returnFiniteHistoryPartition, hlast] using hp)
        have ha : a' = a := congrArg Prod.fst heq
        subst a'
        exact ⟨rfl, congrArg Prod.snd heq⟩
  · rintro ⟨hlast, hv⟩
    simp [returnFiniteHistoryPartition, hlast, hv]

/-- A found scanner history is exactly one of the admissible finite
return-tail suffixes, with the corresponding capped gap tuple. -/
private theorem returnFound_iff_fibers
    {T A p : ℕ} (hAT : A ≤ T) (K : ℕ)
    (x : Fin T → Bool) (a : Fin A)
    (v : Fin p → Fin (K + 1)) :
    (returnFiniteHistoryPartition T p K A x = some (a, v) ∧
      (returnPastAgeChain T x (a.val + 1) p).isSome) ↔
      ∃ d ∈ returnGapSpanSet p (T - (a.val + 1)),
        returnGapCapTuple K d = v ∧
          (List.ofFn x).drop (T - (returnGapWordLength d + a.val)) =
            List.ofFn (returnGapRightTailWord d a.val) := by
  constructor
  · rintro ⟨hpart, hchain⟩
    obtain ⟨hlatest, hv⟩ :=
      (returnFiniteHistory_eq_some_iff T p K A x a v).mp hpart
    obtain ⟨d, hd, hx⟩ :=
      (returnPastAgeChain_isSome_iff x a hAT hlatest).mp hchain
    have hspan := returnSpan_mem_length a hAT d hd
    have hcap :=
      returnPastHistoryTuple_of_tail K x a hAT d hspan hx
    exact ⟨d, hd, hcap.symm.trans hv, hx⟩
  · rintro ⟨d, hd, hcap, hx⟩
    have hspan := returnSpan_mem_length a hAT d hd
    have hlatest : returnPastLatestAge T A x = some a :=
      ((returnPastWindow_eq_tail_iff x a hAT d hspan).mpr hx).1
    have hv :=
      (returnPastHistoryTuple_of_tail K x a hAT d hspan hx).trans hcap
    refine ⟨(returnFiniteHistory_eq_some_iff T p K A x a v).mpr
      ⟨hlatest, hv⟩, ?_⟩
    exact (returnPastAgeChain_isSome_iff x a hAT hlatest).mpr
      ⟨d, hd, hx⟩


/-- Found scanner histories partition into disjoint return-tail cylinders.
The right-tail word determines its exact predecessor tuple, so no cylinder
is counted twice. This is Kamae (1973), Lemma 4.2, (4.20)–(4.23). -/
theorem returnFiniteHistory_found_mass (μ : BlockFamily Bool)
    (T p K A : ℕ) (hAT : A ≤ T) (a : Fin A)
    (v : Fin p → Fin (K + 1)) (b : Bool) :
    (∑ x : Fin T → Bool,
      if returnFiniteHistoryPartition T p K A x = some (a, v) ∧
          (returnPastAgeChain T x (a.val + 1) p).isSome then
        μ.law (T + 1) (Fin.snoc x b) else 0) =
      ∑ d ∈ returnGapSpanSet p (T - (a.val + 1)),
        if returnGapCapTuple K d = v then
          μ.law (returnGapWordLength d + a.val + 1)
            (Fin.snoc (returnGapRightTailWord d a.val) b)
        else 0 := by
  classical
  let S := returnGapSpanSet p (T - (a.val + 1))
  let hit (d : ReturnGapTuple p) (x : Fin T → Bool) : Prop :=
    (List.ofFn x).drop (T - (returnGapWordLength d + a.val)) =
      List.ofFn (returnGapRightTailWord d a.val)
  have huniq (x : Fin T → Bool) (d e : ReturnGapTuple p)
      (hd : d ∈ S) (he : e ∈ S)
      (hxd : hit d x) (hxe : hit e x) : d = e :=
    returnPastTail_unique hAT x a d e hd he hxd hxe
  have hevent (x : Fin T → Bool) :
      (returnFiniteHistoryPartition T p K A x = some (a, v) ∧
        (returnPastAgeChain T x (a.val + 1) p).isSome) ↔
      ∃ d ∈ S, returnGapCapTuple K d = v ∧ hit d x :=
    returnFound_iff_fibers hAT K x a v
  have hpoint (x : Fin T → Bool) :
      (if returnFiniteHistoryPartition T p K A x = some (a, v) ∧
          (returnPastAgeChain T x (a.val + 1) p).isSome then
        μ.law (T + 1) (Fin.snoc x b) else 0) =
        ∑ d ∈ S,
          if returnGapCapTuple K d = v ∧ hit d x then
            μ.law (T + 1) (Fin.snoc x b) else 0 := by
    by_cases hf :
        returnFiniteHistoryPartition T p K A x = some (a, v) ∧
        (returnPastAgeChain T x (a.val + 1) p).isSome
    · obtain ⟨d, hd, hcap, hhit⟩ := (hevent x).mp hf
      rw [if_pos hf]
      symm
      calc
        (∑ e ∈ S,
          if returnGapCapTuple K e = v ∧ hit e x then
            μ.law (T + 1) (Fin.snoc x b) else 0) =
          (if returnGapCapTuple K d = v ∧ hit d x then
            μ.law (T + 1) (Fin.snoc x b) else 0) := by
          apply Finset.sum_eq_single d
          · intro e he hed
            apply if_neg
            rintro ⟨_, hehit⟩
            exact hed (huniq x e d he hd hehit hhit)
          · intro hnot
            exact (hnot hd).elim
        _ = μ.law (T + 1) (Fin.snoc x b) := if_pos ⟨hcap, hhit⟩
    · rw [if_neg hf]
      symm
      apply Finset.sum_eq_zero
      intro d hd
      apply if_neg
      rintro ⟨hcap, hhit⟩
      exact hf ((hevent x).mpr ⟨d, hd, hcap, hhit⟩)
  calc
    (∑ x : Fin T → Bool,
      if returnFiniteHistoryPartition T p K A x = some (a, v) ∧
          (returnPastAgeChain T x (a.val + 1) p).isSome then
        μ.law (T + 1) (Fin.snoc x b) else 0) =
      ∑ x : Fin T → Bool, ∑ d ∈ S,
        if returnGapCapTuple K d = v ∧ hit d x then
          μ.law (T + 1) (Fin.snoc x b) else 0 := by
        apply Finset.sum_congr rfl
        intro x _
        exact hpoint x
    _ = ∑ d ∈ S, ∑ x : Fin T → Bool,
        if returnGapCapTuple K d = v ∧ hit d x then
          μ.law (T + 1) (Fin.snoc x b) else 0 := Finset.sum_comm
    _ = ∑ d ∈ S,
        if returnGapCapTuple K d = v then
          μ.law (returnGapWordLength d + a.val + 1)
            (Fin.snoc (returnGapRightTailWord d a.val) b)
        else 0 := by
        apply Finset.sum_congr rfl
        intro d hd
        by_cases hcap : returnGapCapTuple K d = v
        · have hspan := returnSpan_mem_length a hAT d hd
          calc
            (∑ x : Fin T → Bool,
              if returnGapCapTuple K d = v ∧ hit d x then
                μ.law (T + 1) (Fin.snoc x b) else 0) =
              (∑ x : Fin T → Bool,
                if hit d x then μ.law (T + 1) (Fin.snoc x b)
                else 0) := by
                apply Finset.sum_congr rfl
                intro x _
                simp [hcap]
            _ = μ.law (returnGapWordLength d + a.val + 1)
                (Fin.snoc (returnGapRightTailWord d a.val) b) :=
              returnPastWindow_suffix_sum μ hspan
                (returnGapRightTailWord d a.val) b
            _ = (if returnGapCapTuple K d = v then
                  μ.law (returnGapWordLength d + a.val + 1)
                    (Fin.snoc (returnGapRightTailWord d a.val) b)
                else 0) := (if_pos hcap).symm
        · simp [hcap]
    _ = ∑ d ∈ returnGapSpanSet p (T - (a.val + 1)),
        if returnGapCapTuple K d = v then
          μ.law (returnGapWordLength d + a.val + 1)
            (Fin.snoc (returnGapRightTailWord d a.val) b)
        else 0 := rfl


/-- A right-tail cylinder is bounded by its completed return-word
cylinder, by repeatedly removing terminal zeros using right
consistency. -/
private theorem returnRightTail_le_gapMass
    (μ : BlockFamily Bool) {p : ℕ}
    (d : ReturnGapTuple p) (R : ℕ) :
    returnGapRightTailMass μ d R ≤ returnGapMass μ d := by
  induction R with
  | zero =>
      have hword : returnGapRightTailWord d 0 = returnGapWord d := by
        apply List.ofFn_inj.mp
        simpa only [List.replicate_zero, List.append_nil] using
          (returnGapRightTailWord_list d 0)
      change μ.law (returnGapWordLength d)
        (returnGapRightTailWord d 0) ≤
          μ.law (returnGapWordLength d) (returnGapWord d)
      rw [hword]
  | succ R ih =>
      have hstep := returnGapRightTail_step μ d R
      have hnonneg := returnGapMass_nonneg μ (Fin.snoc d R)
      linarith

/-- The shortage is the difference between the full return mass and
the finite sum over exactly those return tuples whose positive gaps
fit in the available physical span. -/
private theorem returnShortageMass_eq_span_sum
    (μ : BlockFamily Bool) (p R : ℕ) :
    returnShortageMass μ p R =
      returnGapOneMass μ -
        ∑ d ∈ returnGapSpanSet p R, returnGapMass μ d := by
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
  have hset : returnGapSpanSet p R = s.image embed := rfl
  unfold returnShortageMass
  change returnGapOneMass μ -
      (∑ v : Fin p → Fin (R + 1),
        if (∑ i : Fin p, ((v i).val + 1)) ≤ R then
          returnGapMass μ (embed v) else 0) =
      returnGapOneMass μ -
        (∑ d ∈ returnGapSpanSet p R, returnGapMass μ d)
  rw [hfilter, hset, himage]

/-- At cap zero there is a unique history vector, so a scanner
partition atom is simply the choice of its most recent one. -/
private theorem returnFiniteHistory_zeroCap
    (T p A : ℕ) (a : Fin A) (x : Fin T → Bool) :
    returnFiniteHistoryPartition T p 0 A x =
        some (a, fun _ : Fin p => (0 : Fin 1)) ↔
      returnPastLatestAge T A x = some a := by
  let v : Fin p → Fin 1 := fun _ => 0
  have hunique : returnPastHistoryTuple T p 0 A x a = v := by
    funext i
    apply Fin.ext
    have h1 := (returnPastHistoryTuple T p 0 A x a i).isLt
    have h2 := (v i).isLt
    omega
  rw [returnFiniteHistory_eq_some_iff]
  constructor
  · exact And.left
  · intro h
    exact ⟨h, hunique⟩

/-- Summing over the present bit and specializing to the unique
zero-cap history removes both the cap condition and the present
coordinate. The result is the total mass of all found exact histories. -/
private theorem returnFoundMass_zeroCap
    (μ : BlockFamily Bool) (T p A : ℕ) (hAT : A ≤ T)
    (a : Fin A) :
    (∑ x : Fin T → Bool,
      if returnPastLatestAge T A x = some a ∧
          (returnPastAgeChain T x (a.val + 1) p).isSome then
        μ.law T x else 0) =
      ∑ d ∈ returnGapSpanSet p (T - (a.val + 1)),
        returnGapRightTailMass μ d a.val := by
  classical
  let v : Fin p → Fin 1 := fun _ => 0
  have hcap (d : ReturnGapTuple p) :
      returnGapCapTuple 0 d = v := by
    funext i
    apply Fin.ext
    have h1 := (returnGapCapTuple 0 d i).isLt
    have h2 := (v i).isLt
    omega
  have hpart (x : Fin T → Bool) :
      returnFiniteHistoryPartition T p 0 A x = some (a, v) ↔
        returnPastLatestAge T A x = some a :=
    returnFiniteHistory_zeroCap T p A a x
  calc
    (∑ x : Fin T → Bool,
      if returnPastLatestAge T A x = some a ∧
          (returnPastAgeChain T x (a.val + 1) p).isSome then
        μ.law T x else 0) =
      ∑ x : Fin T → Bool, ∑ b : Bool,
        if returnPastLatestAge T A x = some a ∧
            (returnPastAgeChain T x (a.val + 1) p).isSome then
          μ.law (T + 1) (Fin.snoc x b) else 0 := by
        apply Finset.sum_congr rfl
        intro x _
        by_cases h :
            returnPastLatestAge T A x = some a ∧
              (returnPastAgeChain T x (a.val + 1) p).isSome
        · simp only [if_pos h]
          exact (μ.prefix_consistent T x).symm
        · simp [h]
    _ = ∑ b : Bool, ∑ x : Fin T → Bool,
        if returnFiniteHistoryPartition T p 0 A x = some (a, v) ∧
            (returnPastAgeChain T x (a.val + 1) p).isSome then
          μ.law (T + 1) (Fin.snoc x b) else 0 := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro b _
        apply Finset.sum_congr rfl
        intro x _
        have hiff :
            (returnFiniteHistoryPartition T p 0 A x = some (a, v) ∧
              (returnPastAgeChain T x (a.val + 1) p).isSome) ↔
            (returnPastLatestAge T A x = some a ∧
              (returnPastAgeChain T x (a.val + 1) p).isSome) :=
          and_congr (hpart x) Iff.rfl
        by_cases h :
            returnPastLatestAge T A x = some a ∧
              (returnPastAgeChain T x (a.val + 1) p).isSome
        · have hp := hiff.mpr h
          simp only [if_pos h, if_pos hp]
        · have hp : ¬
            (returnFiniteHistoryPartition T p 0 A x = some (a, v) ∧
              (returnPastAgeChain T x (a.val + 1) p).isSome) :=
            fun hp => h (hiff.mp hp)
          simp only [if_neg h, if_neg hp]
    _ = ∑ b : Bool,
        ∑ d ∈ returnGapSpanSet p (T - (a.val + 1)),
          if returnGapCapTuple 0 d = v then
            μ.law (returnGapWordLength d + a.val + 1)
              (Fin.snoc (returnGapRightTailWord d a.val) b)
          else 0 := by
        apply Finset.sum_congr rfl
        intro b _
        exact returnFiniteHistory_found_mass μ T p 0 A hAT a v b
    _ = ∑ d ∈ returnGapSpanSet p (T - (a.val + 1)),
        ∑ b : Bool,
          μ.law (returnGapWordLength d + a.val + 1)
            (Fin.snoc (returnGapRightTailWord d a.val) b) := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro d _
        simp [hcap]
    _ = ∑ d ∈ returnGapSpanSet p (T - (a.val + 1)),
          returnGapRightTailMass μ d a.val := by
        apply Finset.sum_congr rfl
        intro d _
        exact μ.prefix_consistent
          (returnGapWordLength d + a.val)
          (returnGapRightTailWord d a.val)

/-- Every finite past with the prescribed most recent one contributes
to the one-then-zeros cylinder mass. The zero-predecessor case of
the exact found-history formula gives this identity. -/
private theorem returnLatestMass
    (μ : BlockFamily Bool) (T A : ℕ) (hAT : A ≤ T)
    (a : Fin A) :
    (∑ x : Fin T → Bool,
      if returnPastLatestAge T A x = some a then μ.law T x else 0) =
      returnOneThenZerosMass μ a.val := by
  classical
  have hfound := returnFoundMass_zeroCap μ T 0 A hAT a
  have hnone (x : Fin T → Bool) :
      (returnPastAgeChain T x (a.val + 1) 0).isSome = true := by
    rfl
  have hleft :
      (∑ x : Fin T → Bool,
        if returnPastLatestAge T A x = some a then μ.law T x else 0) =
      (∑ x : Fin T → Bool,
        if returnPastLatestAge T A x = some a ∧
            (returnPastAgeChain T x (a.val + 1) 0).isSome then
          μ.law T x else 0) := by
    apply Finset.sum_congr rfl
    intro x _
    simp [hnone x]
  have hall : returnGapSpanSet 0 (T - (a.val + 1)) = Finset.univ := by
    ext d
    simp only [mem_returnGapSpanSet, Finset.mem_univ, iff_true]
    simp
  letI : Fintype (ReturnGapTuple 0) :=
    Fintype.ofSubsingleton (fun i : Fin 0 => i.elim0)
  calc
    (∑ x : Fin T → Bool,
      if returnPastLatestAge T A x = some a then μ.law T x else 0) =
      ∑ d ∈ returnGapSpanSet 0 (T - (a.val + 1)),
        returnGapRightTailMass μ d a.val := hleft.trans hfound
    _ = ∑' d : ReturnGapTuple 0,
        returnGapRightTailMass μ d a.val := by
          rw [hall]
          exact (tsum_fintype _).symm
    _ = returnOneThenZerosMass μ a.val :=
      returnGapRightTail_history_tsum μ 0 a.val


/-- An unresolved predecessor scan has mass bounded by the physical
return shortage. Split the latest-one event into found and unfound
histories, then compare the nonnegative summable difference between
completed return cylinders and zero-tailed cylinders.
Kamae (1973), (4.14), Lemma 4.2. -/
theorem returnFiniteHistory_unfound_mass_le (μ : BlockFamily Bool)
    (T p A : ℕ) (hAT : A ≤ T) (a : Fin A) :
    (∑ x : Fin T → Bool,
      if returnPastLatestAge T A x = some a ∧
          (returnPastAgeChain T x (a.val + 1) p).isNone then
        μ.law T x else 0) ≤
      returnShortageMass μ p (T - (a.val + 1)) := by
  classical
  let S := returnGapSpanSet p (T - (a.val + 1))
  let tail : ReturnGapTuple p → ℝ :=
    fun d => returnGapRightTailMass μ d a.val
  let mass : ReturnGapTuple p → ℝ :=
    fun d => returnGapMass μ d
  have hsplit (x : Fin T → Bool) :
      (if returnPastLatestAge T A x = some a ∧
          (returnPastAgeChain T x (a.val + 1) p).isNone then
          μ.law T x else 0) +
        (if returnPastLatestAge T A x = some a ∧
          (returnPastAgeChain T x (a.val + 1) p).isSome then
          μ.law T x else 0) =
        (if returnPastLatestAge T A x = some a then
          μ.law T x else 0) := by
    by_cases ha : returnPastLatestAge T A x = some a
    · cases hc : returnPastAgeChain T x (a.val + 1) p with
      | none => simp [ha]
      | some j => simp [ha]
    · simp [ha]
  have hdecomp :
      (∑ x : Fin T → Bool,
        if returnPastLatestAge T A x = some a ∧
            (returnPastAgeChain T x (a.val + 1) p).isNone then
          μ.law T x else 0) +
      (∑ x : Fin T → Bool,
        if returnPastLatestAge T A x = some a ∧
            (returnPastAgeChain T x (a.val + 1) p).isSome then
          μ.law T x else 0) =
      (∑ x : Fin T → Bool,
        if returnPastLatestAge T A x = some a then
          μ.law T x else 0) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro x _
    exact hsplit x
  have hfound :
      (∑ x : Fin T → Bool,
        if returnPastLatestAge T A x = some a ∧
            (returnPastAgeChain T x (a.val + 1) p).isSome then
          μ.law T x else 0) =
      ∑ d ∈ S, tail d :=
    returnFoundMass_zeroCap μ T p A hAT a
  have hlatest :
      (∑ x : Fin T → Bool,
        if returnPastLatestAge T A x = some a then
          μ.law T x else 0) =
      returnOneThenZerosMass μ a.val :=
    returnLatestMass μ T A hAT a
  have hunfound :
      (∑ x : Fin T → Bool,
        if returnPastLatestAge T A x = some a ∧
            (returnPastAgeChain T x (a.val + 1) p).isNone then
          μ.law T x else 0) =
      returnOneThenZerosMass μ a.val - ∑ d ∈ S, tail d := by
    rw [hfound, hlatest] at hdecomp
    linarith
  have hdiffSummable :
      Summable (fun d : ReturnGapTuple p => mass d - tail d) :=
    (returnGapMass_summable μ p).sub
      (returnGapRightTail_history_summable μ p a.val)
  have hdiffNonneg (d : ReturnGapTuple p) :
      0 ≤ mass d - tail d :=
    sub_nonneg.mpr (returnRightTail_le_gapMass μ d a.val)
  have hpartial :
      (∑ d ∈ S, (mass d - tail d)) ≤
      ∑' d : ReturnGapTuple p, (mass d - tail d) :=
    hdiffSummable.sum_le_tsum S (fun d _ => hdiffNonneg d)
  have htsum :
      (∑' d : ReturnGapTuple p, (mass d - tail d)) =
      returnGapOneMass μ - returnOneThenZerosMass μ a.val := by
    calc
      _ = (∑' d : ReturnGapTuple p, mass d) -
          (∑' d : ReturnGapTuple p, tail d) :=
        (returnGapMass_summable μ p).tsum_sub
          (returnGapRightTail_history_summable μ p a.val)
      _ = returnGapOneMass μ - returnOneThenZerosMass μ a.val := by
        rw [returnGapMass_total μ p,
          returnGapRightTail_history_tsum μ p a.val]
  have hcomparison :
      (∑ d ∈ S, mass d) - (∑ d ∈ S, tail d) ≤
        returnGapOneMass μ - returnOneThenZerosMass μ a.val := by
    simpa only [Finset.sum_sub_distrib, htsum] using hpartial
  rw [hunfound, returnShortageMass_eq_span_sum μ p (T - (a.val + 1))]
  dsimp only [S, mass, tail] at hcomparison ⊢
  linarith

end Agafonov.Kamae1973

#print axioms Agafonov.Kamae1973.returnPastWindow_suffix_sum
#print axioms Agafonov.Kamae1973.returnFiniteHistory_found_mass
#print axioms Agafonov.Kamae1973.returnFiniteHistory_unfound_mass_le


