import Agafonov.MultiheadLanguage.Program

/-!
# Compilation of straight-line head programs

Yao and Rivest, *k+1 heads are better than k*, J. ACM 25 (1978),
Theorem 1, sufficiency (P9). The table reads the pre-move letters,
ignores coincidence sensing and never moves a head at the endmarker
(audit D1, D2, E13). A scan consists of zero or more bit steps and
one finishing step; two different kinds of field end may be compared.
-/

namespace Agafonov.MultiheadLanguage
private abbrev PMPos (k : ℕ) := Fin k → ℕ
private abbrev PMMask (k : ℕ) := Fin k → Bool
private abbrev PMLetters (k : ℕ) := Fin k → Option Sigma3
private def pmZero {k : ℕ} : PMMask k := fun _ => false
private def pmOne {k : ℕ} (i : Fin k) : PMMask k := fun j => decide (j = i)
private def pmTwo {k : ℕ} (i j : Fin k) : PMMask k := fun l => decide (l = i ∨ l = j)
private def pmBit (a : Option Sigma3) : Prop := a ≠ none ∧ a ≠ some sep
private def pmLoop {k : ℕ} (c : Instr k) (a : PMLetters k) : Prop :=
  match c with
  | .skipField i => pmBit (a i)
  | .compare i j => i ≠ j ∧ (pmBit (a i) ∧ a i = a j)
  | .atEnd _ => False
private def pmDone {k : ℕ} (c : Instr k) (a : PMLetters k) : Prop :=
  match c with
  | .skipField i => a i = some sep
  | .compare i j => i ≠ j ∧ IsFieldEnd (a i) ∧ IsFieldEnd (a j)
  | .atEnd i => a i = none
private instance pmLoopDec {k : ℕ} (c : Instr k) (a : PMLetters k) :
    Decidable (pmLoop c a) := by
  cases c with
  | skipField i =>
    change Decidable (a i ≠ none ∧ a i ≠ some sep)
    infer_instance
  | compare i j =>
    change Decidable (i ≠ j ∧ ((a i ≠ none ∧ a i ≠ some sep) ∧ a i = a j))
    infer_instance
  | atEnd _ =>
    change Decidable False
    infer_instance
private instance pmDoneDec {k : ℕ} (c : Instr k) (a : PMLetters k) :
    Decidable (pmDone c a) := by
  cases c with
  | skipField i =>
    change Decidable (a i = some sep)
    infer_instance
  | compare i j =>
    change Decidable (i ≠ j ∧ (a i = none ∨ a i = some sep) ∧
      (a j = none ∨ a j = some sep))
    infer_instance
  | atEnd i =>
    change Decidable (a i = none)
    infer_instance
private def pmLoopMask {k : ℕ} : Instr k → PMMask k
  | .skipField i => pmOne i
  | .compare i j => pmTwo i j
  | .atEnd _ => pmZero
private def pmDoneMask {k : ℕ} : Instr k → PMMask k
  | .skipField i => pmOne i
  | .compare _ _ => pmZero
  | .atEnd _ => pmZero
private def pmStart (n : ℕ) : Fin (n + 2) := ⟨0, by omega⟩
private def pmAccept (n : ℕ) : Fin (n + 2) := ⟨n, by omega⟩
private def pmReject (n : ℕ) : Fin (n + 2) := ⟨n + 1, by omega⟩
private def pmNext {n : ℕ} (pc : Fin (n + 2)) (h : pc.val < n) : Fin (n + 2) :=
  ⟨pc.val + 1, by omega⟩
private def pmHalt (n : ℕ) (pc : Fin (n + 2)) : Option Bool :=
  if pc.val < n then none else some (decide (pc.val = n))
private def pmAction {k n : ℕ} (pc : Fin (n + 2)) (h : pc.val < n)
    (c : Instr k) (a : PMLetters k) : Action (n + 2) k :=
  if pmLoop c a then (pc, pmLoopMask c)
  else if pmDone c a then (pmNext pc h, pmDoneMask c)
  else (pmReject n, pmZero)

/-- The compiled machine of a program. -/
def progMachine {k : ℕ} (P : List (Instr k)) : Machine Sigma3 k (P.length + 2) where
  start := pmStart P.length
  halt := pmHalt P.length
  delta := fun pc v =>
    if h : pc.val < P.length then {pmAction pc h (P[pc.val]'h) v.letters}
    else ∅

/-- Every raw transition table entry is unique, including at unrealizable views. -/
theorem progMachine_deterministic {k : ℕ} (P : List (Instr k)) :
    Deterministic (progMachine P) := by
  intro pc v a b ha hb
  by_cases h : pc.val < P.length
  · change a ∈ (if h' : pc.val < P.length then
        {pmAction pc h' (P[pc.val]'h') v.letters} else ∅) at ha
    change b ∈ (if h' : pc.val < P.length then
        {pmAction pc h' (P[pc.val]'h') v.letters} else ∅) at hb
    rw [dif_pos h] at ha hb
    exact (Finset.mem_singleton.mp ha).trans (Finset.mem_singleton.mp hb).symm
  · change a ∈ (if h' : pc.val < P.length then
        {pmAction pc h' (P[pc.val]'h') v.letters} else ∅) at ha
    rw [dif_neg h] at ha
    simp at ha
private theorem pm_halt_none {n : ℕ} (pc : Fin (n + 2)) :
    pmHalt n pc = none ↔ pc.val < n := by
  by_cases h : pc.val < n <;> simp [pmHalt, h]
private theorem pm_halt_true {n : ℕ} (pc : Fin (n + 2)) :
    pmHalt n pc = some true ↔ pc.val = n := by
  by_cases h : pc.val < n
  · simp [pmHalt, h, show pc.val ≠ n by omega]
  · simp [pmHalt, h]
private theorem pm_bit_iff (a : Option Sigma3) :
    pmBit a ↔ ∃ x, a = some x ∧ IsBit x := by
  cases a with
  | none => simp [pmBit]
  | some x => simp [pmBit, IsBit]
private theorem pm_pair_iff (a b : Option Sigma3) :
    (pmBit a ∧ a = b) ↔ ∃ x, a = some x ∧ IsBit x ∧ b = some x := by
  constructor
  · rintro ⟨ha, rfl⟩
    obtain ⟨x, hx, hbit⟩ := (pm_bit_iff a).mp ha
    exact ⟨x, hx, hbit, hx⟩
  · rintro ⟨x, hx, hbit, hy⟩
    exact ⟨(pm_bit_iff a).mpr ⟨x, hx, hbit⟩, hx.trans hy.symm⟩
private theorem pm_done_not_loop {k : ℕ} (c : Instr k) (a : PMLetters k)
    (hd : pmDone c a) : ¬ pmLoop c a := by
  cases c with
  | skipField i =>
    intro hl
    exact hl.2 hd
  | compare i j =>
    intro hl
    rcases hd.2.1 with he | he
    · exact hl.2.1.1 he
    · exact hl.2.1.2 he
  | atEnd _ =>
    exact fun h => h
private def pmLetters {k : ℕ} (w : List Sigma3) (s : PMPos k) : PMLetters k :=
  fun i => w[s i]?
private def pmOffset {k : ℕ} (s : PMPos k) (m : PMMask k) (n : ℕ) : PMPos k :=
  fun i => s i + if m i then n else 0
private def pmAdvance {k : ℕ} (s : PMPos k) (m : PMMask k) : PMPos k :=
  pmOffset s m 1
private theorem pm_offset_zero {k : ℕ} (s : PMPos k) (m : PMMask k) :
    pmOffset s m 0 = s := by
  funext i
  simp [pmOffset]
private theorem pm_offset_succ {k : ℕ} (s : PMPos k) (m : PMMask k) (n : ℕ) :
    pmOffset (pmAdvance s m) m n = pmOffset s m (n + 1) := by
  funext i
  cases h : m i
  · simp [pmOffset, pmAdvance, h]
  · simp [pmOffset, pmAdvance, h]
    omega
private theorem pm_advance_nat {k : ℕ} (s : PMPos k) (m : PMMask k) (i : Fin k) :
    pmAdvance s m i = s i + (m i).toNat := by
  cases h : m i <;> simp [pmAdvance, pmOffset, h]
private theorem pm_advance_zero {k : ℕ} (s : PMPos k) : pmAdvance s pmZero = s := by
  funext i
  simp [pmAdvance, pmOffset, pmZero]
private theorem pm_one_at {k : ℕ} (s : PMPos k) (i : Fin k) (n : ℕ) :
    pmOffset s (pmOne i) n i = s i + n := by simp [pmOffset, pmOne]
private theorem pm_one_other {k : ℕ} (s : PMPos k) (i j : Fin k) (n : ℕ) (h : j ≠ i) :
    pmOffset s (pmOne i) n j = s j := by simp [pmOffset, pmOne, h]
private theorem pm_two_left {k : ℕ} (s : PMPos k) (i j : Fin k) (n : ℕ) :
    pmOffset s (pmTwo i j) n i = s i + n := by simp [pmOffset, pmTwo]
private theorem pm_two_right {k : ℕ} (s : PMPos k) (i j : Fin k) (n : ℕ) :
    pmOffset s (pmTwo i j) n j = s j + n := by simp [pmOffset, pmTwo]
private theorem pm_two_other {k : ℕ} (s : PMPos k) (i j l : Fin k) (n : ℕ)
    (hi : l ≠ i) (hj : l ≠ j) :
    pmOffset s (pmTwo i j) n l = s l := by simp [pmOffset, pmTwo, hi, hj]
private theorem pm_skip_loop {k : ℕ} (w : List Sigma3) (s : PMPos k) (i : Fin k) (n : ℕ) :
    pmLoop (.skipField i) (pmLetters w (pmOffset s (pmOne i) n)) ↔
      ∃ x, w[s i + n]? = some x ∧ IsBit x := by
  change pmBit w[pmOffset s (pmOne i) n i]? ↔ _
  rw [pm_one_at]
  exact pm_bit_iff _
private theorem pm_skip_done {k : ℕ} (w : List Sigma3) (s : PMPos k) (i : Fin k) (n : ℕ) :
    pmDone (.skipField i) (pmLetters w (pmOffset s (pmOne i) n)) ↔
      w[s i + n]? = some sep := by
  change (w[pmOffset s (pmOne i) n i]? = some sep) ↔ _
  rw [pm_one_at]
private theorem pm_compare_loop {k : ℕ} (w : List Sigma3) (s : PMPos k)
    (i j : Fin k) (n : ℕ) :
    pmLoop (.compare i j) (pmLetters w (pmOffset s (pmTwo i j) n)) ↔
      i ≠ j ∧ ∃ x, w[s i + n]? = some x ∧ IsBit x ∧ w[s j + n]? = some x := by
  change (i ≠ j ∧ (pmBit w[pmOffset s (pmTwo i j) n i]? ∧
    w[pmOffset s (pmTwo i j) n i]? = w[pmOffset s (pmTwo i j) n j]?)) ↔ _
  rw [pm_two_left, pm_two_right, pm_pair_iff]
private theorem pm_compare_done {k : ℕ} (w : List Sigma3) (s : PMPos k)
    (i j : Fin k) (n : ℕ) :
    pmDone (.compare i j) (pmLetters w (pmOffset s (pmTwo i j) n)) ↔
      i ≠ j ∧ IsFieldEnd w[s i + n]? ∧ IsFieldEnd w[s j + n]? := by
  change (i ≠ j ∧ IsFieldEnd w[pmOffset s (pmTwo i j) n i]? ∧
    IsFieldEnd w[pmOffset s (pmTwo i j) n j]?) ↔ _
  rw [pm_two_left, pm_two_right]
private theorem pm_skip_target {k : ℕ} (s t : PMPos k) (i : Fin k) (n : ℕ) :
    t = pmAdvance (pmOffset s (pmOne i) n) (pmOne i) ↔
      t i = s i + n + 1 ∧ ∀ j, j ≠ i → t j = s j := by
  constructor
  · rintro rfl
    constructor
    · unfold pmAdvance
      rw [pm_one_at, pm_one_at]
    · intro j h
      unfold pmAdvance
      rw [pm_one_other _ _ _ _ h, pm_one_other _ _ _ _ h]
  · rintro ⟨hi, hr⟩
    funext j
    by_cases h : j = i
    · subst j
      unfold pmAdvance
      rw [pm_one_at, pm_one_at]
      exact hi
    · unfold pmAdvance
      rw [pm_one_other _ _ _ _ h, pm_one_other _ _ _ _ h]
      exact hr j h
private theorem pm_compare_target {k : ℕ} (s t : PMPos k) (i j : Fin k) (n : ℕ) :
    t = pmAdvance (pmOffset s (pmTwo i j) n) pmZero ↔
      t i = s i + n ∧ t j = s j + n ∧ ∀ l, l ≠ i → l ≠ j → t l = s l := by
  rw [pm_advance_zero]
  constructor
  · rintro rfl
    exact ⟨pm_two_left s i j n, pm_two_right s i j n,
      fun l hi hj => pm_two_other s i j l n hi hj⟩
  · rintro ⟨hi, hj, hr⟩
    funext l
    by_cases hli : l = i
    · subst l
      rw [pm_two_left]
      exact hi
    · by_cases hlj : l = j
      · subst l
        rw [pm_two_right]
        exact hj
      · rw [pm_two_other _ _ _ _ _ hli hlj]
        exact hr l hli hlj

/-- A successful instruction is a finite bit scan followed by one
successful finishing action. The offset counts loop steps only. -/
private def pmScanSpec {k : ℕ} (w : List Sigma3) (c : Instr k) (s t : PMPos k) : Prop :=
  ∃ n : ℕ, (∀ j < n, pmLoop c (pmLetters w (pmOffset s (pmLoopMask c) j))) ∧
    pmDone c (pmLetters w (pmOffset s (pmLoopMask c) n)) ∧
    t = pmAdvance (pmOffset s (pmLoopMask c) n) (pmDoneMask c)
private theorem pm_exec_skip {k : ℕ} (w : List Sigma3) (s t : PMPos k) (i : Fin k) :
    ExecInstr w (.skipField i) s t ↔ pmScanSpec w (.skipField i) s t := by
  constructor
  · rintro ⟨⟨n, hb, he, ht⟩, hr⟩
    exact ⟨n, fun j hj => (pm_skip_loop w s i j).mpr (hb j hj),
      (pm_skip_done w s i n).mpr he, (pm_skip_target s t i n).mpr ⟨ht, hr⟩⟩
  · rintro ⟨n, hb, he, ht⟩
    obtain ⟨hi, hr⟩ := (pm_skip_target s t i n).mp ht
    exact ⟨⟨n, fun j hj => (pm_skip_loop w s i j).mp (hb j hj),
      (pm_skip_done w s i n).mp he, hi⟩, hr⟩
private theorem pm_exec_compare {k : ℕ} (w : List Sigma3) (s t : PMPos k) (i j : Fin k) :
    ExecInstr w (.compare i j) s t ↔ pmScanSpec w (.compare i j) s t := by
  constructor
  · rintro ⟨hne, ⟨n, hb, hei, hej, hi, hj⟩, hr⟩
    exact ⟨n, fun l hl => (pm_compare_loop w s i j l).mpr ⟨hne, hb l hl⟩,
      (pm_compare_done w s i j n).mpr ⟨hne, hei, hej⟩,
      (pm_compare_target s t i j n).mpr ⟨hi, hj, hr⟩⟩
  · rintro ⟨n, hb, he, ht⟩
    obtain ⟨hne, hei, hej⟩ := (pm_compare_done w s i j n).mp he
    obtain ⟨hi, hj, hr⟩ := (pm_compare_target s t i j n).mp ht
    exact ⟨hne, ⟨n, fun l hl => ((pm_compare_loop w s i j l).mp (hb l hl)).2,
      hei, hej, hi, hj⟩, hr⟩
private theorem pm_exec_end {k : ℕ} (w : List Sigma3) (s t : PMPos k) (i : Fin k) :
    ExecInstr w (.atEnd i) s t ↔ pmScanSpec w (.atEnd i) s t := by
  constructor
  · rintro ⟨he, rfl⟩
    refine ⟨0, ?_, ?_, ?_⟩
    · intro j hj; omega
    · rw [pm_offset_zero]
      exact he
    · rw [pm_offset_zero]
      exact (pm_advance_zero _).symm
  · rintro ⟨n, hb, he, ht⟩
    have hn : n = 0 := by
      by_contra h
      exact hb 0 (by omega)
    subst n
    rw [pm_offset_zero] at he ht
    exact ⟨he, ht.trans (pm_advance_zero s)⟩
private theorem pm_exec_spec {k : ℕ} (w : List Sigma3) (c : Instr k) (s t : PMPos k) :
    ExecInstr w c s t ↔ pmScanSpec w c s t := by
  cases c with
  | skipField i => exact pm_exec_skip w s t i
  | compare i j => exact pm_exec_compare w s t i j
  | atEnd i => exact pm_exec_end w s t i
private theorem pm_spec_finish {k : ℕ} (w : List Sigma3) (c : Instr k) (s : PMPos k)
    (hd : pmDone c (pmLetters w s)) :
    pmScanSpec w c s (pmAdvance s (pmDoneMask c)) := by
  refine ⟨0, ?_, ?_, ?_⟩
  · intro j hj; omega
  · rw [pm_offset_zero]
    exact hd
  · rw [pm_offset_zero]
private theorem pm_spec_prepend {k : ℕ} (w : List Sigma3) (c : Instr k) (s t : PMPos k)
    (hl : pmLoop c (pmLetters w s))
    (hs : pmScanSpec w c (pmAdvance s (pmLoopMask c)) t) : pmScanSpec w c s t := by
  obtain ⟨n, hb, hd, ht⟩ := hs
  refine ⟨n + 1, ?_, ?_, ?_⟩
  · intro j hj
    cases j with
    | zero =>
      rw [pm_offset_zero]
      exact hl
    | succ j =>
      rw [← pm_offset_succ s (pmLoopMask c) j]
      exact hb j (by omega)
  · rw [← pm_offset_succ s (pmLoopMask c) n]
    exact hd
  · rw [← pm_offset_succ s (pmLoopMask c) n]
    exact ht
private def pmBound {k : ℕ} (w : List Sigma3) (s : PMPos k) : Prop := ∀ i, s i ≤ w.length
private theorem pm_some_lt {w : List Sigma3} {p : ℕ} {x : Sigma3}
    (h : w[p]? = some x) : p < w.length :=
  (List.getElem?_eq_some_iff.mp h).choose
private theorem pm_advance_bound {k : ℕ} (w : List Sigma3) (s : PMPos k) (m : PMMask k)
    (hb : pmBound w s) (hm : ∀ i, m i = true → w[s i]? ≠ none) :
    pmBound w (pmAdvance s m) := by
  intro i
  rw [pm_advance_nat]
  cases hmi : m i with
  | false =>
    change s i + 0 ≤ w.length
    simpa only [Nat.add_zero] using hb i
  | true =>
    change s i + 1 ≤ w.length
    have hi : s i < w.length := by
      cases he : w[s i]? with
      | none => exact (hm i hmi he).elim
      | some x => exact pm_some_lt he
    omega
private theorem pm_loop_legal {k : ℕ} (c : Instr k) (a : PMLetters k)
    (hl : pmLoop c a) (l : Fin k) (hm : pmLoopMask c l = true) : a l ≠ none := by
  cases c with
  | skipField i =>
    change decide (l = i) = true at hm
    have e : l = i := of_decide_eq_true hm
    subst l
    exact hl.1
  | compare i j =>
    change decide (l = i ∨ l = j) = true at hm
    rcases of_decide_eq_true hm with rfl | rfl
    · exact hl.2.1.1
    · intro he
      exact hl.2.1.1 (hl.2.2.trans he)
  | atEnd _ => exact hl.elim
private theorem pm_done_legal {k : ℕ} (c : Instr k) (a : PMLetters k)
    (hd : pmDone c a) (l : Fin k) (hm : pmDoneMask c l = true) : a l ≠ none := by
  cases c with
  | skipField i =>
    change decide (l = i) = true at hm
    have e : l = i := of_decide_eq_true hm
    subst l
    intro he
    have hf : some sep = (none : Option Sigma3) := hd.symm.trans he
    cases hf
  | compare _ _ =>
    change false = true at hm
    cases hm
  | atEnd _ =>
    change false = true at hm
    cases hm
private theorem pm_loop_bound {k : ℕ} (w : List Sigma3) (c : Instr k) (s : PMPos k)
    (hb : pmBound w s) (hl : pmLoop c (pmLetters w s)) :
    pmBound w (pmAdvance s (pmLoopMask c)) :=
  pm_advance_bound w s _ hb (pm_loop_legal c (pmLetters w s) hl)
private theorem pm_done_bound {k : ℕ} (w : List Sigma3) (c : Instr k) (s : PMPos k)
    (hb : pmBound w s) (hd : pmDone c (pmLetters w s)) :
    pmBound w (pmAdvance s (pmDoneMask c)) :=
  pm_advance_bound w s _ hb (pm_done_legal c (pmLetters w s) hd)

/-- The unique table action at a running counter describes precisely
the successor state and position vector; legality is the destination bound. -/
private theorem pm_step_running {k : ℕ} (P : List (Instr k)) (w : List Sigma3)
    (pc : Fin (P.length + 2)) (h : pc.val < P.length) (s : PMPos k)
    (d : Config k (P.length + 2)) :
    Step false (progMachine P) w ⟨pc, s⟩ d ↔
      d.state = (pmAction pc h (P[pc.val]'h) (pmLetters w s)).1 ∧
      d.pos = pmAdvance s (pmAction pc h (P[pc.val]'h) (pmLetters w s)).2 ∧
      pmBound w d.pos := by
  have hh : (progMachine P).halt pc = none := (pm_halt_none pc).mpr h
  have ht : (progMachine P).delta pc (observe false w ⟨pc, s⟩) =
      {pmAction pc h (P[pc.val]'h) (pmLetters w s)} := by
    change (if h' : pc.val < P.length then
      {pmAction pc h' (P[pc.val]'h') (pmLetters w s)} else ∅) = _
    rw [dif_pos h]
  change ((progMachine P).halt pc = none ∧
    ∃ a ∈ (progMachine P).delta pc (observe false w ⟨pc, s⟩),
      d.state = a.1 ∧ (∀ i, d.pos i = s i + (a.2 i).toNat) ∧ pmBound w d.pos) ↔ _
  rw [hh, ht]
  constructor
  · rintro ⟨_, a, ha, he, hp, hb⟩
    have ea := Finset.mem_singleton.mp ha
    subst a
    refine ⟨he, funext ?_, hb⟩
    intro i
    rw [pm_advance_nat]
    exact hp i
  · rintro ⟨he, hp, hb⟩
    refine ⟨rfl, _, Finset.mem_singleton_self _, he, ?_, hb⟩
    intro i
    rw [hp, pm_advance_nat]
private theorem pm_emit {k : ℕ} (P : List (Instr k)) (w : List Sigma3)
    (pc : Fin (P.length + 2)) (h : pc.val < P.length) (c : Instr k)
    (hc : (P[pc.val]'h) = c) (s : PMPos k) (a : Action (P.length + 2) k)
    (ha : pmAction pc h c (pmLetters w s) = a)
    (hb : pmBound w (pmAdvance s a.2)) :
    Step false (progMachine P) w ⟨pc, s⟩ ⟨a.1, pmAdvance s a.2⟩ := by
  apply (pm_step_running P w pc h s _).mpr
  rw [hc, ha]
  exact ⟨rfl, rfl, hb⟩
private theorem pm_emit_loop {k : ℕ} (P : List (Instr k)) (w : List Sigma3)
    (pc : Fin (P.length + 2)) (h : pc.val < P.length) (c : Instr k)
    (hc : (P[pc.val]'h) = c) (s : PMPos k) (hb : pmBound w s)
    (hl : pmLoop c (pmLetters w s)) :
    Step false (progMachine P) w ⟨pc, s⟩ ⟨pc, pmAdvance s (pmLoopMask c)⟩ := by
  exact pm_emit P w pc h c hc s (pc, pmLoopMask c)
    (by unfold pmAction; rw [if_pos hl]) (pm_loop_bound w c s hb hl)
private theorem pm_emit_done {k : ℕ} (P : List (Instr k)) (w : List Sigma3)
    (pc : Fin (P.length + 2)) (h : pc.val < P.length) (c : Instr k)
    (hc : (P[pc.val]'h) = c) (s : PMPos k) (hb : pmBound w s)
    (hd : pmDone c (pmLetters w s)) :
    Step false (progMachine P) w ⟨pc, s⟩ ⟨pmNext pc h, pmAdvance s (pmDoneMask c)⟩ := by
  exact pm_emit P w pc h c hc s (pmNext pc h, pmDoneMask c)
    (by unfold pmAction; rw [if_neg (pm_done_not_loop c _ hd), if_pos hd])
    (pm_done_bound w c s hb hd)
private abbrev PMReach {k : ℕ} (P : List (Instr k)) (w : List Sigma3) :=
  Relation.ReflTransGen (Step false (progMachine P) w)

/-- Execute the n bit steps and the finishing step of a successful scan. -/
private theorem pm_scan_reaches_aux {k : ℕ} (P : List (Instr k)) (w : List Sigma3)
    (pc : Fin (P.length + 2)) (h : pc.val < P.length) (c : Instr k)
    (hc : (P[pc.val]'h) = c) (n : ℕ) (s t : PMPos k) (hb : pmBound w s)
    (hl : ∀ j < n, pmLoop c (pmLetters w (pmOffset s (pmLoopMask c) j)))
    (hd : pmDone c (pmLetters w (pmOffset s (pmLoopMask c) n)))
    (ht : t = pmAdvance (pmOffset s (pmLoopMask c) n) (pmDoneMask c)) :
    PMReach P w ⟨pc, s⟩ ⟨pmNext pc h, t⟩ := by
  induction n generalizing s with
  | zero =>
    rw [pm_offset_zero] at hd ht
    subst t
    exact Relation.ReflTransGen.single (pm_emit_done P w pc h c hc s hb hd)
  | succ n ih =>
    have hlz := hl 0 (by omega)
    rw [pm_offset_zero] at hlz
    apply Relation.ReflTransGen.head (pm_emit_loop P w pc h c hc s hb hlz)
    apply ih (pmAdvance s (pmLoopMask c)) (pm_loop_bound w c s hb hlz)
    · intro j hj
      rw [pm_offset_succ]
      exact hl (j + 1) (by omega)
    · rw [pm_offset_succ]
      exact hd
    · rw [pm_offset_succ]
      exact ht
private theorem pm_scan_reaches {k : ℕ} (P : List (Instr k)) (w : List Sigma3)
    (pc : Fin (P.length + 2)) (h : pc.val < P.length) (c : Instr k)
    (hc : (P[pc.val]'h) = c) (s t : PMPos k) (hb : pmBound w s)
    (hs : pmScanSpec w c s t) : PMReach P w ⟨pc, s⟩ ⟨pmNext pc h, t⟩ := by
  obtain ⟨n, hl, hd, ht⟩ := hs
  exact pm_scan_reaches_aux P w pc h c hc n s t hb hl hd ht
private theorem pm_reach_bound {k : ℕ} (P : List (Instr k)) (w : List Sigma3)
    (c d : Config k (P.length + 2)) (hb : pmBound w c.pos) (hr : PMReach P w c d) :
    pmBound w d.pos := by
  induction hr with
  | refl => exact hb
  | tail _ hs _ =>
    obtain ⟨_, _, _, _, _, hbound⟩ := hs
    exact hbound

/-- Compile the residual program beginning at an arbitrary legal counter. -/
private theorem pm_exec_reaches {k : ℕ} (P : List (Instr k)) (w : List Sigma3)
    (pc : Fin (P.length + 2)) (Q : List (Instr k)) (hQ : P.drop pc.val = Q)
    (hp : pc.val ≤ P.length) (s t : PMPos k) (hb : pmBound w s)
    (he : ExecProg w Q s t) : PMReach P w ⟨pc, s⟩ ⟨pmAccept P.length, t⟩ := by
  induction Q generalizing pc s with
  | nil =>
    change t = s at he
    subst t
    have hn := List.drop_eq_nil_iff.mp hQ
    have hc : pc = pmAccept P.length := Fin.ext (by change pc.val = P.length; omega)
    rw [hc]
  | cons c Q ih =>
    have hrun : pc.val < P.length := by
      by_contra hn
      have hnil : P.drop pc.val = [] := List.drop_eq_nil_of_le (by omega)
      rw [hnil] at hQ
      cases hQ
    have hcons : (P[pc.val]'hrun) :: P.drop (pc.val + 1) = c :: Q :=
      (List.drop_eq_getElem_cons hrun).symm.trans hQ
    obtain ⟨hc, htail⟩ := List.cons.inj hcons
    obtain ⟨u, hu, hrest⟩ := he
    have hscan := pm_scan_reaches P w pc hrun c hc s u hb ((pm_exec_spec w c s u).mp hu)
    have hbu : pmBound w u := pm_reach_bound P w _ _ hb hscan
    have hpc : (pmNext pc hrun).val ≤ P.length := by change pc.val + 1 ≤ P.length; omega
    exact hscan.trans (ih (pmNext pc hrun) htail hpc u hbu hrest)

/-- A configuration is good if its counter is not the rejecting counter
and its residual program admits a successful execution. -/
private def pmGood {k : ℕ} (P : List (Instr k)) (w : List Sigma3)
    (c : Config k (P.length + 2)) : Prop :=
  c.state.val ≤ P.length ∧ ∃ t, ExecProg w (P.drop c.state.val) c.pos t
private theorem pm_good_at_accept {k : ℕ} (P : List (Instr k)) (w : List Sigma3)
    (c : Config k (P.length + 2)) (ha : (progMachine P).halt c.state = some true) :
    pmGood P w c := by
  have hn : c.state.val = P.length := (pm_halt_true c.state).mp ha
  refine ⟨by omega, c.pos, ?_⟩
  rw [List.drop_eq_nil_of_le (by omega : P.length ≤ c.state.val)]
  rfl

/-- Backward simulation of one machine step. A loop step prepends a
bit to the current scan; a finishing step prepends one instruction
to the residual program; a rejecting step cannot lead to goodness. -/
private theorem pm_good_step {k : ℕ} (P : List (Instr k)) (w : List Sigma3)
    (c d : Config k (P.length + 2)) (hs : Step false (progMachine P) w c d)
    (hg : pmGood P w d) : pmGood P w c := by
  rcases c with ⟨pc, s⟩
  rcases d with ⟨pc', s'⟩
  have h : pc.val < P.length := (pm_halt_none pc).mp hs.1
  let instr := P[pc.val]'h
  have hc : (P[pc.val]'h) = instr := rfl
  have hdrop : P.drop pc.val = instr :: P.drop (pc.val + 1) :=
    (List.drop_eq_getElem_cons h).trans (congrArg (fun x => x :: P.drop (pc.val + 1)) hc)
  have hdata := (pm_step_running P w pc h s ⟨pc', s'⟩).mp hs
  rw [hc] at hdata
  change pc'.val ≤ P.length ∧ ∃ t, ExecProg w (P.drop pc'.val) s' t at hg
  change pc.val ≤ P.length ∧ ∃ t, ExecProg w (P.drop pc.val) s t
  refine ⟨by omega, ?_⟩
  by_cases hl : pmLoop instr (pmLetters w s)
  · rw [pmAction, if_pos hl] at hdata
    change pc' = pc ∧ s' = pmAdvance s (pmLoopMask instr) ∧ pmBound w s' at hdata
    obtain ⟨hpc, hpos, _⟩ := hdata
    subst pc'
    subst s'
    obtain ⟨t, ht⟩ := hg.2
    rw [hdrop] at ht
    obtain ⟨u, hu, hrest⟩ := ht
    have hscan := (pm_exec_spec w instr _ u).mp hu
    have he := (pm_exec_spec w instr s u).mpr (pm_spec_prepend w instr s u hl hscan)
    refine ⟨t, ?_⟩
    rw [hdrop]
    exact ⟨u, he, hrest⟩
  · by_cases hd : pmDone instr (pmLetters w s)
    · rw [pmAction, if_neg hl, if_pos hd] at hdata
      change pc' = pmNext pc h ∧ s' = pmAdvance s (pmDoneMask instr) ∧ pmBound w s' at hdata
      obtain ⟨hpc, hpos, _⟩ := hdata
      subst pc'
      subst s'
      obtain ⟨t, ht⟩ := hg.2
      change ExecProg w (P.drop (pc.val + 1)) (pmAdvance s (pmDoneMask instr)) t at ht
      have he := (pm_exec_spec w instr s _).mpr (pm_spec_finish w instr s hd)
      refine ⟨t, ?_⟩
      rw [hdrop]
      exact ⟨pmAdvance s (pmDoneMask instr), he, ht⟩
    · rw [pmAction, if_neg hl, if_neg hd] at hdata
      have hn : pc'.val = P.length + 1 := congrArg Fin.val hdata.1
      have hle := hg.1
      omega
private theorem pm_good_of_reach {k : ℕ} (P : List (Instr k)) (w : List Sigma3)
    (c d : Config k (P.length + 2)) (hr : PMReach P w c d)
    (ha : (progMachine P).halt d.state = some true) : pmGood P w c := by
  induction hr using Relation.ReflTransGen.head_induction_on with
  | refl => exact pm_good_at_accept P w d ha
  | head hs _ ih => exact pm_good_step P w _ _ hs ih

/-- The compiled deterministic machine accepts precisely the words
admitting an execution of the entire straight-line program. -/
theorem mem_language_progMachine_iff {k : ℕ} (P : List (Instr k)) (w : List Sigma3) :
    w ∈ language false (progMachine P) ↔ ProgAccepts P w := by
  change Accepts false (progMachine P) w ↔ ProgAccepts P w
  constructor
  · rintro ⟨d, hr, ha⟩
    have hg := pm_good_of_reach P w (initial (progMachine P)) d hr ha
    exact hg.2
  · rintro ⟨t, ht⟩
    have hr := pm_exec_reaches P w (pmStart P.length) P rfl (Nat.zero_le _)
      (fun _ => 0) t (fun _ => Nat.zero_le _) ht
    exact ⟨⟨pmAccept P.length, t⟩, hr, (pm_halt_true (pmAccept P.length)).mpr rfl⟩

/-- The compiled language belongs to the nonsensing deterministic class. -/
theorem progMachine_mem_RD {k : ℕ} (P : List (Instr k)) :
    language false (progMachine P) ∈ RD Sigma3 k false :=
  ⟨P.length + 2, progMachine P, progMachine_deterministic P, rfl⟩

end Agafonov.MultiheadLanguage

#print axioms Agafonov.MultiheadLanguage.progMachine_deterministic
#print axioms Agafonov.MultiheadLanguage.mem_language_progMachine_iff
#print axioms Agafonov.MultiheadLanguage.progMachine_mem_RD
