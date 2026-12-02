import Agafonov.MultiheadLanguage.DefinitionFive
import Mathlib.Data.Fintype.Option
import Mathlib.Tactic.FinCases

/-!
# The deterministic two-head separator recognizer

Ďuriš, Královič and Pardubská, *Tight hierarchy of data-independent
multi-head automata*, J. Comput. System Sci. 114 (2020), Theorem 17,
upper bound. Both heads skip the leading padding, the right head
locates the second run, both compare, and the right head checks the
trailing padding.
-/

namespace Agafonov.MultiheadLanguage

private abbrev SepLetter := Fin 3
private abbrev SepWord := List SepLetter

private def sepMoves (m n : Bool) : Fin 2 → Bool :=
  fun i => if i = 0 then m else n

private def sepAction (s : Fin 7) (m n : Bool) : Action 7 2 :=
  (s, sepMoves m n)

private def sepReject : Action 7 2 := sepAction 6 false false

/-- The first five states scan leading blanks, the first run, the
separator, the matched runs and the trailing blanks, respectively.
States 5 and 6 accept and reject. -/
private def sepNext (s : ℕ) (a b : Option SepLetter) : Action 7 2 :=
  match s with
  | 0 =>
    match a with
    | none => sepReject
    | some x =>
      if x = 2 then
        if b = some 2 then sepAction 0 true true else sepReject
      else sepAction 1 false false
  | 1 =>
    match b with
    | none => sepReject
    | some x =>
      if x = 2 then sepAction 2 false true
      else sepAction 1 false true
  | 2 =>
    match b with
    | none => sepReject
    | some x =>
      if x = 2 then sepAction 2 false true
      else sepAction 3 false false
  | 3 =>
    match a with
    | none => sepReject
    | some x =>
      if x = 2 then sepAction 4 false false
      else if b = some x then sepAction 3 true true else sepReject
  | 4 =>
    match b with
    | none => sepAction 5 false false
    | some x =>
      if x = 2 then sepAction 4 false true else sepReject
  | _ => sepReject

private def sepHalt (s : Fin 7) : Option Bool :=
  if s.val < 5 then none else some (decide (s.val = 5))

/-- The seven-state two-head recognizer of the witness of Theorem 17.
The coincidence component of a view is never inspected. -/
def sepMachine : Machine (Fin 3) 2 7 where
  start := 0
  halt := sepHalt
  delta := fun s v => {sepNext s.val (v.letters 0) (v.letters 1)}

/-- Every transition table entry is a singleton. -/
theorem sepMachine_deterministic : Deterministic sepMachine := by
  intro s v a b ha hb
  change a ∈ ({sepNext s.val (v.letters 0) (v.letters 1)} :
    Finset (Action 7 2)) at ha
  change b ∈ ({sepNext s.val (v.letters 0) (v.letters 1)} :
    Finset (Action 7 2)) at hb
  exact (Finset.mem_singleton.mp ha).trans (Finset.mem_singleton.mp hb).symm

private theorem sep_halt_running (s : Fin 7) :
    sepMachine.halt s = none ↔ s.val < 5 := by
  change sepHalt s = none ↔ _
  by_cases h : s.val < 5 <;> simp [sepHalt, h]

private theorem sep_halt_accept (s : Fin 7) :
    sepMachine.halt s = some true ↔ s.val = 5 := by
  change sepHalt s = some true ↔ _
  by_cases h : s.val < 5
  · simp [sepHalt, h, show s.val ≠ 5 by omega]
  · simp [sepHalt, h]

/-! ### Suffix semantics of the five running phases -/

private def sepTail : SepWord → Prop
  | [] => True
  | a :: y => if a = 2 then sepTail y else False

private def sepCompare : SepWord → SepWord → Prop
  | [], _ => False
  | a :: x, y =>
    if a = 2 then sepTail y
    else match y with
      | [] => False
      | b :: z => if b = a then sepCompare x z else False

private def sepGap (x : SepWord) : SepWord → Prop
  | [] => False
  | b :: y => if b = 2 then sepGap x y else sepCompare x (b :: y)

private def sepFirst (x : SepWord) : SepWord → Prop
  | [] => False
  | b :: y => if b = 2 then sepGap x y else sepFirst x y

private def sepLead : SepWord → SepWord → Prop
  | [], _ => False
  | a :: x, y =>
    if a = 2 then
      match y with
      | [] => False
      | b :: z => if b = 2 then sepLead x z else False
    else sepFirst (a :: x) y

private def sepGood (s : ℕ) (x y : SepWord) : Prop :=
  match s with
  | 0 => sepLead x y
  | 1 => sepFirst x y
  | 2 => sepGap x y
  | 3 => sepCompare x y
  | 4 => sepTail y
  | 5 => True
  | _ => False

private def sepShift (m : Bool) (x : SepWord) : SepWord :=
  if m then x.tail else x

/-- A running action preserves the suffix specification. The
finite case analysis only inspects the first letter of each suffix. -/
private theorem sep_good_next (s : Fin 7) (hs : s.val < 5)
    (x y : SepWord) :
    sepGood s.val x y ↔
      sepGood (sepNext s.val x.head? y.head?).1.val
        (sepShift ((sepNext s.val x.head? y.head?).2 0) x)
        (sepShift ((sepNext s.val x.head? y.head?).2 1) y) := by
  have h : s.val = 0 ∨ s.val = 1 ∨ s.val = 2 ∨
      s.val = 3 ∨ s.val = 4 := by omega
  rcases h with h | h | h | h | h
  · rw [h]
    cases x with
    | nil => exact Iff.rfl
    | cons a x =>
      fin_cases a <;> first
      | exact Iff.rfl
      | cases y with
        | nil => exact Iff.rfl
        | cons b y => fin_cases b <;> exact Iff.rfl
  · rw [h]
    cases y with
    | nil => exact Iff.rfl
    | cons b y => fin_cases b <;> exact Iff.rfl
  · rw [h]
    cases y with
    | nil => exact Iff.rfl
    | cons b y => fin_cases b <;> exact Iff.rfl
  · rw [h]
    cases x with
    | nil => exact Iff.rfl
    | cons a x =>
      fin_cases a <;> first
      | exact Iff.rfl
      | cases y with
        | nil => exact Iff.rfl
        | cons b y => fin_cases b <;> exact Iff.rfl
  · rw [h]
    cases y with
    | nil => exact Iff.rfl
    | cons b y => fin_cases b <;> exact Iff.rfl

/-- Every action of a running state advances only on ordinary cells,
and either moves a head or strictly increases the state number. -/
private theorem sep_table_check :
    ∀ (s : Fin 7) (a b : Option SepLetter), s.val < 5 →
      let e := sepNext s.val a b
      (e.2 0 = true → a ≠ none) ∧
      (e.2 1 = true → b ≠ none) ∧
      (s.val < e.1.val ∨ e.2 0 = true ∨ e.2 1 = true) := by
  decide

/-! ### Refinement of suffix semantics to configurations and Step -/

private def sepActionAt (w : SepWord) (c : Config 2 7) : Action 7 2 :=
  sepNext c.state.val w[c.pos 0]? w[c.pos 1]?

private def sepSucc (w : SepWord) (c : Config 2 7) : Config 2 7 :=
  ⟨(sepActionAt w c).1, fun i => c.pos i + ((sepActionAt w c).2 i).toNat⟩

private def sepGoodAt (w : SepWord) (c : Config 2 7) : Prop :=
  sepGood c.state.val (w.drop (c.pos 0)) (w.drop (c.pos 1))

private def sepBound (w : SepWord) (c : Config 2 7) : Prop :=
  ∀ i, c.pos i ≤ w.length

private theorem sep_read (w : SepWord) (p : ℕ) :
    w[p]? = (w.drop p).head? := by
  induction w generalizing p with
  | nil => cases p <;> rfl
  | cons a w ih =>
    cases p with
    | zero => rfl
    | succ p => exact ih p

private theorem sep_drop_succ (w : SepWord) (p : ℕ) :
    w.drop (p + 1) = (w.drop p).tail := by
  induction w generalizing p with
  | nil => cases p <;> rfl
  | cons a w ih =>
    cases p with
    | zero => rfl
    | succ p => exact ih p

private theorem sep_drop_move (w : SepWord) (p : ℕ) (m : Bool) :
    w.drop (p + m.toNat) = sepShift m (w.drop p) := by
  cases m with
  | false => rfl
  | true => exact sep_drop_succ w p

private theorem sep_action_suffix (w : SepWord) (c : Config 2 7) :
    sepActionAt w c =
      sepNext c.state.val (w.drop (c.pos 0)).head? (w.drop (c.pos 1)).head? := by
  simp only [sepActionAt, sep_read]

private theorem sep_good_succ (w : SepWord) (c : Config 2 7)
    (hs : c.state.val < 5) : sepGoodAt w c ↔ sepGoodAt w (sepSucc w c) := by
  change sepGood c.state.val (w.drop (c.pos 0)) (w.drop (c.pos 1)) ↔
    sepGood (sepActionAt w c).1.val
      (w.drop (c.pos 0 + ((sepActionAt w c).2 0).toNat))
      (w.drop (c.pos 1 + ((sepActionAt w c).2 1).toNat))
  rw [sep_drop_move, sep_drop_move, sep_action_suffix]
  exact sep_good_next c.state hs _ _

private theorem sep_step_eq {w : SepWord} {c d : Config 2 7}
    (h : Step false sepMachine w c d) : d = sepSucc w c := by
  obtain ⟨_, a, ha, hs, hp, _⟩ := h
  have he : a = sepActionAt w c := Finset.mem_singleton.mp ha
  subst a
  cases d with
  | mk ds dp =>
    change ds = (sepActionAt w c).1 at hs
    subst ds
    have hp' : dp = fun i => c.pos i + ((sepActionAt w c).2 i).toNat :=
      funext hp
    subst dp
    rfl

private theorem sep_succ_bound (w : SepWord) (c : Config 2 7)
    (hs : c.state.val < 5) (hb : sepBound w c) :
    sepBound w (sepSucc w c) := by
  have ht := sep_table_check c.state w[c.pos 0]? w[c.pos 1]? hs
  have hsafe : ∀ i : Fin 2, (sepActionAt w c).2 i = true →
      w[c.pos i]? ≠ none := by
    intro i
    fin_cases i
    · exact ht.1
    · exact ht.2.1
  intro i
  change c.pos i + ((sepActionAt w c).2 i).toNat ≤ w.length
  cases hm : (sepActionAt w c).2 i with
  | false =>
    exact hb i
  | true =>
    have hne := hsafe i hm
    have hlt : c.pos i < w.length := by
      cases he : w[c.pos i]? with
      | none => exact (hne he).elim
      | some a => exact (List.getElem?_eq_some_iff.mp he).choose
    change c.pos i + 1 ≤ w.length
    omega

private theorem sep_emit (w : SepWord) (c : Config 2 7)
    (hs : c.state.val < 5) (hb : sepBound w c) :
    Step false sepMachine w c (sepSucc w c) := by
  refine ⟨(sep_halt_running c.state).mpr hs, sepActionAt w c, ?_,
    rfl, fun _ => rfl, sep_succ_bound w c hs hb⟩
  exact Finset.mem_singleton_self _

private theorem sep_good_of_step {w : SepWord} {c d : Config 2 7}
    (h : Step false sepMachine w c d) (hg : sepGoodAt w d) :
    sepGoodAt w c := by
  have hs := (sep_halt_running c.state).mp h.1
  rw [sep_step_eq h] at hg
  exact (sep_good_succ w c hs).mpr hg

private abbrev SepReach (w : SepWord) :=
  Relation.ReflTransGen (Step false sepMachine w)

private theorem sep_good_of_reach {w : SepWord} {c d : Config 2 7}
    (h : SepReach w c d) (hg : sepGoodAt w d) : sepGoodAt w c := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact hg
  | head hstep _ ih => exact sep_good_of_step hstep ih

/-- A rank for the running phases: a head move decreases the first
term enough to pay for any change of state; a stationary action
strictly decreases the second term. -/
private def sepMeasure (w : SepWord) (c : Config 2 7) : ℕ :=
  8 * (w.length - c.pos 0 + (w.length - c.pos 1)) + (7 - c.state.val)

private theorem sep_measure_decreases (w : SepWord) (c : Config 2 7)
    (hs : c.state.val < 5) (hb : sepBound w c) :
    sepMeasure w (sepSucc w c) < sepMeasure w c := by
  have ht := sep_table_check c.state w[c.pos 0]? w[c.pos 1]? hs
  have hp : c.state.val < (sepActionAt w c).1.val ∨
      (sepActionAt w c).2 0 = true ∨ (sepActionAt w c).2 1 = true := ht.2.2
  have hnext := sep_succ_bound w c hs hb
  have hq : c.pos 0 + ((sepActionAt w c).2 0).toNat ≤ w.length := hnext 0
  have hr : c.pos 1 + ((sepActionAt w c).2 1).toNat ≤ w.length := hnext 1
  have hc := c.state.isLt
  have hd := (sepActionAt w c).1.isLt
  change 8 * (w.length - (c.pos 0 + ((sepActionAt w c).2 0).toNat) +
    (w.length - (c.pos 1 + ((sepActionAt w c).2 1).toNat))) +
    (7 - (sepActionAt w c).1.val) <
      8 * (w.length - c.pos 0 + (w.length - c.pos 1)) + (7 - c.state.val)
  generalize (sepActionAt w c).2 0 = m at hp hq ⊢
  generalize (sepActionAt w c).2 1 = n at hp hr ⊢
  cases m <;> cases n <;> simp at hp hq hr ⊢ <;> omega

private theorem sep_good_halt (w : SepWord) (c : Config 2 7)
    (hs : ¬ c.state.val < 5) (hg : sepGoodAt w c) :
    sepMachine.halt c.state = some true := by
  have hc := c.state.isLt
  have he : c.state.val = 5 ∨ c.state.val = 6 := by omega
  rcases he with he | he
  · exact (sep_halt_accept c.state).mpr he
  · change sepGood c.state.val (w.drop (c.pos 0)) (w.drop (c.pos 1)) at hg
    rw [he] at hg
    exact False.elim hg

private theorem sep_good_run (w : SepWord) (fuel : ℕ) (c : Config 2 7)
    (hb : sepBound w c) (hg : sepGoodAt w c)
    (hf : sepMeasure w c ≤ fuel) :
    ∃ d, SepReach w c d ∧ sepMachine.halt d.state = some true := by
  induction fuel generalizing c with
  | zero =>
    by_cases hs : c.state.val < 5
    · have hsmall := sep_measure_decreases w c hs hb
      omega
    · exact ⟨c, Relation.ReflTransGen.refl, sep_good_halt w c hs hg⟩
  | succ fuel ih =>
    by_cases hs : c.state.val < 5
    · have hsmall := sep_measure_decreases w c hs hb
      have hf' : sepMeasure w (sepSucc w c) ≤ fuel := by omega
      obtain ⟨d, hd, ha⟩ := ih (sepSucc w c) (sep_succ_bound w c hs hb)
        ((sep_good_succ w c hs).mp hg) hf'
      exact ⟨d, Relation.ReflTransGen.head (sep_emit w c hs hb) hd, ha⟩
    · exact ⟨c, Relation.ReflTransGen.refl, sep_good_halt w c hs hg⟩

private theorem sep_accept_iff (w : SepWord) :
    Accepts false sepMachine w ↔ sepLead w w := by
  constructor
  · rintro ⟨c, hr, ha⟩
    have he := (sep_halt_accept c.state).mp ha
    have hg : sepGoodAt w c := by
      change sepGood c.state.val (w.drop (c.pos 0)) (w.drop (c.pos 1))
      rw [he]
      trivial
    exact sep_good_of_reach hr hg
  · intro h
    have hb : sepBound w (initial sepMachine) := by
      intro i
      exact Nat.zero_le _
    exact sep_good_run w (sepMeasure w (initial sepMachine))
      (initial sepMachine) hb h le_rfl

/-! ### The list semantics describes exactly the witness language -/

private def sepBinary (u : SepWord) : Prop := ∀ a ∈ u, a ≠ 2

private theorem sep_binary_nil : sepBinary [] := by
  intro a ha
  cases ha

private theorem sep_binary_cons {a : SepLetter} {u : SepWord} :
    sepBinary (a :: u) ↔ a ≠ 2 ∧ sepBinary u := by
  constructor
  · intro h
    exact ⟨h a (List.mem_cons_self), fun b hb => h b (List.mem_cons_of_mem _ hb)⟩
  · rintro ⟨ha, hu⟩ b hb
    rcases List.mem_cons.mp hb with h | h
    · subst b
      exact ha
    · exact hu b h

private theorem sep_tail_sound (y : SepWord) (h : sepTail y) :
    ∃ l : ℕ, y = List.replicate l 2 := by
  induction y with
  | nil => exact ⟨0, rfl⟩
  | cons a y ih =>
    by_cases ha : a = 2
    · subst a
      change sepTail y at h
      obtain ⟨l, hl⟩ := ih h
      exact ⟨l + 1, congrArg (List.cons 2) hl⟩
    · simp [sepTail, ha] at h

private theorem sep_tail_complete (l : ℕ) : sepTail (List.replicate l 2) := by
  induction l with
  | zero => trivial
  | succ l ih => exact ih

private theorem sep_compare_sound (x y : SepWord) (h : sepCompare x y) :
    ∃ (u t : SepWord) (l : ℕ), sepBinary u ∧
      x = u ++ (2 :: t) ∧ y = u ++ List.replicate l 2 := by
  induction x generalizing y with
  | nil => exact False.elim h
  | cons a x ih =>
    by_cases ha : a = 2
    · subst a
      change sepTail y at h
      obtain ⟨l, hl⟩ := sep_tail_sound y h
      exact ⟨[], x, l, sep_binary_nil, rfl, hl⟩
    · cases y with
      | nil => simp [sepCompare, ha] at h
      | cons b y =>
        by_cases hab : b = a
        · subst b
          have h' : sepCompare x y := by
            simpa [sepCompare, ha] using h
          obtain ⟨u, t, l, hu, hx, hy⟩ := ih y h'
          exact ⟨a :: u, t, l, sep_binary_cons.mpr ⟨ha, hu⟩,
            congrArg (List.cons a) hx, congrArg (List.cons a) hy⟩
        · simp [sepCompare, ha, hab] at h

private theorem sep_compare_complete (u t : SepWord) (l : ℕ)
    (hu : sepBinary u) :
    sepCompare (u ++ (2 :: t)) (u ++ List.replicate l 2) := by
  induction u with
  | nil => exact sep_tail_complete l
  | cons a u ih =>
    obtain ⟨ha, hu'⟩ := sep_binary_cons.mp hu
    change sepCompare (a :: (u ++ (2 :: t))) (a :: (u ++ List.replicate l 2))
    simpa [sepCompare, ha] using ih hu'

private theorem sep_gap_sound (x y : SepWord) (h : sepGap x y) :
    ∃ (j : ℕ) (b : SepLetter) (z : SepWord), b ≠ 2 ∧
      y = List.replicate j 2 ++ (b :: z) ∧ sepCompare x (b :: z) := by
  induction y with
  | nil => exact False.elim h
  | cons b y ih =>
    by_cases hb : b = 2
    · subst b
      change sepGap x y at h
      obtain ⟨j, a, z, ha, hz, hc⟩ := ih h
      exact ⟨j + 1, a, z, ha, congrArg (List.cons 2) hz, hc⟩
    · have hc : sepCompare x (b :: y) := by
        simpa [sepGap, hb] using h
      exact ⟨0, b, y, hb, rfl, hc⟩

private theorem sep_gap_complete (x : SepWord) (j : ℕ) (b : SepLetter)
    (z : SepWord) (hb : b ≠ 2) (hc : sepCompare x (b :: z)) :
    sepGap x (List.replicate j 2 ++ (b :: z)) := by
  induction j with
  | zero =>
    change sepGap x (b :: z)
    simpa [sepGap, hb] using hc
  | succ j ih => exact ih

private theorem sep_first_sound (x y : SepWord) (h : sepFirst x y) :
    ∃ v z : SepWord, sepBinary v ∧ y = v ++ (2 :: z) ∧ sepGap x z := by
  induction y with
  | nil => exact False.elim h
  | cons b y ih =>
    by_cases hb : b = 2
    · subst b
      exact ⟨[], y, sep_binary_nil, rfl, h⟩
    · have h' : sepFirst x y := by
        simpa [sepFirst, hb] using h
      obtain ⟨v, z, hv, hz, hg⟩ := ih h'
      exact ⟨b :: v, z, sep_binary_cons.mpr ⟨hb, hv⟩,
        congrArg (List.cons b) hz, hg⟩

private theorem sep_first_complete (x v z : SepWord)
    (hv : sepBinary v) (hg : sepGap x z) :
    sepFirst x (v ++ (2 :: z)) := by
  induction v with
  | nil => exact hg
  | cons a v ih =>
    obtain ⟨ha, hv'⟩ := sep_binary_cons.mp hv
    change sepFirst x (a :: (v ++ (2 :: z)))
    simpa [sepFirst, ha] using ih hv'

private theorem sep_lead_sound (w : SepWord) (h : sepLead w w) :
    ∃ (i : ℕ) (a : SepLetter) (x : SepWord), a ≠ 2 ∧
      w = List.replicate i 2 ++ (a :: x) ∧ sepFirst (a :: x) (a :: x) := by
  induction w with
  | nil => exact False.elim h
  | cons a w ih =>
    by_cases ha : a = 2
    · subst a
      change sepLead w w at h
      obtain ⟨i, b, x, hb, hx, hf⟩ := ih h
      exact ⟨i + 1, b, x, hb, congrArg (List.cons 2) hx, hf⟩
    · have hf : sepFirst (a :: w) (a :: w) := by
        simpa [sepLead, ha] using h
      exact ⟨0, a, w, ha, rfl, hf⟩

private theorem sep_lead_complete (i : ℕ) (a : SepLetter) (x : SepWord)
    (ha : a ≠ 2) (hf : sepFirst (a :: x) (a :: x)) :
    sepLead (List.replicate i 2 ++ (a :: x))
      (List.replicate i 2 ++ (a :: x)) := by
  induction i with
  | zero =>
    change sepLead (a :: x) (a :: x)
    simpa [sepLead, ha] using hf
  | succ i ih => exact ih

/-- Two binary prefixes terminated by a blank in the same word
are identical. -/
private theorem sep_binary_prefix_unique (u v t z : SepWord)
    (hu : sepBinary u) (hv : sepBinary v)
    (h : u ++ (2 :: t) = v ++ (2 :: z)) : u = v := by
  induction u generalizing v with
  | nil =>
    cases v with
    | nil => rfl
    | cons b v =>
      change (2 : SepLetter) :: t = b :: (v ++ (2 :: z)) at h
      exact ((sep_binary_cons.mp hv).1 (List.cons.inj h).1.symm).elim
  | cons a u ih =>
    cases v with
    | nil =>
      change a :: (u ++ (2 :: t)) = (2 : SepLetter) :: z at h
      exact ((sep_binary_cons.mp hu).1 (List.cons.inj h).1).elim
    | cons b v =>
      change a :: (u ++ (2 :: t)) = b :: (v ++ (2 :: z)) at h
      have hab := (List.cons.inj h).1
      subst b
      exact congrArg (List.cons a)
        (ih v (sep_binary_cons.mp hu).2 (sep_binary_cons.mp hv).2 (List.cons.inj h).2)

private theorem sep_spec_sound (w : SepWord) (h : sepLead w w) :
    w ∈ langSep := by
  obtain ⟨i, a, x, ha, hw, hf⟩ := sep_lead_sound w h
  obtain ⟨v, z, hv, hy, hg⟩ := sep_first_sound (a :: x) (a :: x) hf
  obtain ⟨j, b, t, _, hz, hc⟩ := sep_gap_sound (a :: x) z hg
  obtain ⟨u, r, l, hu, hx, ht⟩ := sep_compare_sound (a :: x) (b :: t) hc
  have huv : u = v := sep_binary_prefix_unique u v r z hu hv (hx.symm.trans hy)
  have hne : u ≠ [] := by
    intro he
    subst he
    change a :: x = (2 : SepLetter) :: r at hx
    exact ha (List.cons.inj hx).1
  refine ⟨i, j + 1, l, u, hne, hu, by omega, ?_⟩
  rw [hw, hy, hz, ht, ← huv]
  simp only [List.replicate_succ, List.cons_append, List.append_assoc]

private theorem sep_spec_complete (w : SepWord) (h : w ∈ langSep) :
    sepLead w w := by
  obtain ⟨i, j, l, u, hne, hu, hj, rfl⟩ := h
  cases j with
  | zero => omega
  | succ j =>
    cases u with
    | nil => exact (hne rfl).elim
    | cons a us =>
      let u : SepWord := a :: us
      let z : SepWord := List.replicate j 2 ++ (u ++ List.replicate l 2)
      let x : SepWord := u ++ (2 :: z)
      have ha : a ≠ 2 := (sep_binary_cons.mp hu).1
      have hc : sepCompare x (a :: (us ++ List.replicate l 2)) :=
        sep_compare_complete u z l hu
      have hg : sepGap x z :=
        sep_gap_complete x j a (us ++ List.replicate l 2) ha hc
      have hf : sepFirst x x := sep_first_complete x u z hu hg
      have hl : sepLead (List.replicate i 2 ++ x) (List.replicate i 2 ++ x) :=
        sep_lead_complete i a (us ++ (2 :: z)) ha hf
      simpa only [x, z, u, List.replicate_succ, List.cons_append, List.append_assoc] using hl

/-- Acceptance implies the exact decomposition of the witness in
Theorem 17, including nonemptiness of the repeated binary word. -/
theorem sepMachine_language_subset : language false sepMachine ⊆ langSep := by
  intro w hw
  exact sep_spec_sound w ((sep_accept_iff w).mp hw)

/-- Every word of the witness language has a legal accepting run. -/
theorem langSep_subset_sepMachine_language : langSep ⊆ language false sepMachine := by
  intro w hw
  exact (sep_accept_iff w).mpr (sep_spec_complete w hw)

/-- Theorem 17 (upper bound): langSep is recognized by a deterministic
two-head machine without coincidence sensing. -/
theorem langSep_mem_RD : langSep ∈ RD (Fin 3) 2 false := by
  exact ⟨7, sepMachine, sepMachine_deterministic,
    Set.Subset.antisymm sepMachine_language_subset langSep_subset_sepMachine_language⟩

#print axioms sepMachine_deterministic
#print axioms sepMachine_language_subset
#print axioms langSep_subset_sepMachine_language
#print axioms langSep_mem_RD

end Agafonov.MultiheadLanguage
