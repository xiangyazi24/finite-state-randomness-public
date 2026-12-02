import Agafonov.YaoRivest.Consequences
import Agafonov.YaoRivest.Theorem1Program
import Agafonov.MultiheadLanguage.ProgramMachine
import Mathlib.Tactic.FinCases

/-!
# The two-head full complement in Yao and Rivest

Yao and Rivest, *k+1 heads are better than k*, J. ACM 25 (1978),
Theorem 2, upper direction. A fixed mirror test uses two heads.
A separate two-head program checks the exact field count, including
the empty-field convention. Every straight-line program terminates:
a step advances a head or increases its finite program counter.
Consequently exchanging its two halting outcomes complements its
language. A finite nondeterministic union of failed tests recognizes
the full complement, including all malformed inputs.
-/

namespace Agafonov.MultiheadLanguage

/-! The relevant private transition equations of ProgramMachine are
reproduced here to expose its termination argument. The table is
definitionally equal to the imported compiler; its language theorem
is reused without repeating the compiler correctness proof. -/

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
private def yrProgramTable {k : ℕ} (P : List (Instr k)) : Machine Sigma3 k (P.length + 2) where
  start := pmStart P.length
  halt := pmHalt P.length
  delta := fun pc v =>
    if h : pc.val < P.length then {pmAction pc h (P[pc.val]'h) v.letters}
    else ∅


private theorem pm_halt_none {n : ℕ} (pc : Fin (n + 2)) :
    pmHalt n pc = none ↔ pc.val < n := by
  by_cases h : pc.val < n <;> simp [pmHalt, h]

private def pmLetters {k : ℕ} (w : List Sigma3) (s : PMPos k) : PMLetters k :=
  fun i => w[s i]?
private def pmOffset {k : ℕ} (s : PMPos k) (m : PMMask k) (n : ℕ) : PMPos k :=
  fun i => s i + if m i then n else 0
private def pmAdvance {k : ℕ} (s : PMPos k) (m : PMMask k) : PMPos k :=
  pmOffset s m 1

private theorem pm_advance_nat {k : ℕ} (s : PMPos k) (m : PMMask k) (i : Fin k) :
    pmAdvance s m i = s i + (m i).toNat := by
  cases h : m i <;> simp [pmAdvance, pmOffset, h]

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
    Step false (yrProgramTable P) w ⟨pc, s⟩ d ↔
      d.state = (pmAction pc h (P[pc.val]'h) (pmLetters w s)).1 ∧
      d.pos = pmAdvance s (pmAction pc h (P[pc.val]'h) (pmLetters w s)).2 ∧
      pmBound w d.pos := by
  have hh : (yrProgramTable P).halt pc = none := (pm_halt_none pc).mpr h
  have ht : (yrProgramTable P).delta pc (observe false w ⟨pc, s⟩) =
      {pmAction pc h (P[pc.val]'h) (pmLetters w s)} := by
    change (if h' : pc.val < P.length then
      {pmAction pc h' (P[pc.val]'h') (pmLetters w s)} else ∅) = _
    rw [dif_pos h]
  change ((yrProgramTable P).halt pc = none ∧
    ∃ a ∈ (yrProgramTable P).delta pc (observe false w ⟨pc, s⟩),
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
    Step false (yrProgramTable P) w ⟨pc, s⟩ ⟨a.1, pmAdvance s a.2⟩ := by
  apply (pm_step_running P w pc h s _).mpr
  rw [hc, ha]
  exact ⟨rfl, rfl, hb⟩

/-- The transition equations used for the termination argument are
those of the imported straight-line compiler. -/
private theorem yr_program_table_eq {k : ℕ} (P : List (Instr k)) :
    yrProgramTable P = progMachine P := by
  rfl

private theorem yr_advance_mono {k : ℕ} (s : PMPos k) (m : PMMask k)
    (i : Fin k) : s i ≤ pmAdvance s m i := by
  rw [pm_advance_nat]
  exact Nat.le_add_right _ _

private theorem yr_loop_moves {k : ℕ} (c : Instr k) (v : PMLetters k)
    (hv : pmLoop c v) : ∃ i, pmLoopMask c i = true := by
  cases c with
  | skipField i => exact ⟨i, by simp [pmLoopMask, pmOne]⟩
  | compare i j => exact ⟨i, by simp [pmLoopMask, pmTwo]⟩
  | atEnd i => exact hv.elim

private def yrProgramRank (P : List (Instr 2)) (w : List Sigma3)
    (c : Config 2 (P.length + 2)) : ℕ :=
  P.length + 1 - c.state.val + (w.length - c.pos 0) + (w.length - c.pos 1)

private theorem yr_rank_drop (P : List (Instr 2)) (w : List Sigma3)
    (c d : Config 2 (P.length + 2))
    (hs : c.state.val ≤ d.state.val)
    (hp : ∀ i, c.pos i ≤ d.pos i)
    (hb : pmBound w d.pos)
    (hstrict : c.state.val < d.state.val ∨ ∃ i, c.pos i < d.pos i) :
    yrProgramRank P w d < yrProgramRank P w c := by
  have h0 := hp 0
  have h1 := hp 1
  have hb0 := hb 0
  have hb1 := hb 1
  have hc := c.state.isLt
  have hd := d.state.isLt
  unfold yrProgramRank
  rcases hstrict with hh | ⟨i, hi⟩
  · omega
  · fin_cases i
    · change c.pos 0 < d.pos 0 at hi
      omega
    · change c.pos 1 < d.pos 1 at hi
      omega

private theorem yr_program_progress (P : List (Instr 2)) (w : List Sigma3)
    (pc : Fin (P.length + 2)) (s : PMPos 2)
    (hb : pmBound w s) (hr : (yrProgramTable P).halt pc = none) :
    ∃ d, Step false (yrProgramTable P) w ⟨pc,s⟩ d ∧
      pmBound w d.pos ∧ yrProgramRank P w d < yrProgramRank P w ⟨pc,s⟩ := by
  have hp : pc.val < P.length := (pm_halt_none pc).mp hr
  let c := P[pc.val]'hp
  by_cases hl : pmLoop c (pmLetters w s)
  · let m := pmLoopMask c
    let d : Config 2 (P.length + 2) := ⟨pc,pmAdvance s m⟩
    have hd : pmBound w d.pos := pm_loop_bound w c s hb hl
    have ha : pmAction pc hp c (pmLetters w s) = (pc,m) := by
      unfold pmAction
      rw [if_pos hl]
    refine ⟨d, pm_emit P w pc hp c rfl s (pc,m) ha hd, hd, ?_⟩
    apply yr_rank_drop P w ⟨pc,s⟩ d le_rfl (yr_advance_mono s m) hd
    obtain ⟨i, hi⟩ := yr_loop_moves c (pmLetters w s) hl
    right
    refine ⟨i, ?_⟩
    change s i < pmAdvance s m i
    rw [pm_advance_nat, show m i = true from hi]
    exact Nat.lt_succ_self _
  · by_cases hd : pmDone c (pmLetters w s)
    · let m := pmDoneMask c
      let d : Config 2 (P.length + 2) := ⟨pmNext pc hp,pmAdvance s m⟩
      have hbound : pmBound w d.pos := pm_done_bound w c s hb hd
      have ha : pmAction pc hp c (pmLetters w s) = (pmNext pc hp,m) := by
        unfold pmAction
        rw [if_neg hl, if_pos hd]
      refine ⟨d, pm_emit P w pc hp c rfl s (pmNext pc hp,m) ha hbound, hbound, ?_⟩
      apply yr_rank_drop P w ⟨pc,s⟩ d
        (show pc.val ≤ pc.val + 1 from Nat.le_succ _) (yr_advance_mono s m) hbound
      exact Or.inl (Nat.lt_succ_self _)
    · let m : PMMask 2 := pmZero
      let d : Config 2 (P.length + 2) := ⟨pmReject P.length,pmAdvance s m⟩
      have hbound : pmBound w d.pos := by
        intro i
        change pmAdvance s m i ≤ w.length
        rw [pm_advance_nat]
        simpa only [m, pmZero, Bool.toNat_false, Nat.add_zero] using hb i
      have ha : pmAction pc hp c (pmLetters w s) = (pmReject P.length,m) := by
        unfold pmAction
        rw [if_neg hl, if_neg hd]
      refine ⟨d, pm_emit P w pc hp c rfl s (pmReject P.length,m) ha hbound, hbound, ?_⟩
      have hlt : pc.val < d.state.val := by
        change pc.val < P.length + 1
        omega
      exact yr_rank_drop P w ⟨pc,s⟩ d hlt.le (yr_advance_mono s m) hbound (Or.inl hlt)

/-- Theorem 2: every compiled two-head straight-line program reaches a genuine
halting configuration on every finite input, even when a command fails. -/
theorem yr_program_halts (P : List (Instr 2)) (w : List Sigma3) :
    ∃ d, Relation.ReflTransGen (Step false (progMachine P) w)
        (initial (progMachine P)) d ∧
      ∃ b : Bool, (progMachine P).halt d.state = some b := by
  rw [← yr_program_table_eq P]
  have aux (N : ℕ) : ∀ c : Config 2 (P.length + 2),
      pmBound w c.pos → yrProgramRank P w c = N →
        ∃ d, Relation.ReflTransGen (Step false (yrProgramTable P) w) c d ∧
          ∃ b : Bool, (yrProgramTable P).halt d.state = some b := by
    refine Nat.strongRecOn (motive := fun N => ∀ c : Config 2 (P.length + 2),
      pmBound w c.pos → yrProgramRank P w c = N →
        ∃ d, Relation.ReflTransGen (Step false (yrProgramTable P) w) c d ∧
          ∃ b : Bool, (yrProgramTable P).halt d.state = some b) N ?_
    intro n ih c hb he
    cases hh : (yrProgramTable P).halt c.state with
    | some b => exact ⟨c, Relation.ReflTransGen.refl, b, hh⟩
    | none =>
        obtain ⟨d, hs, hd, hlt⟩ := yr_program_progress P w c.state c.pos hb hh
        have hlt' : yrProgramRank P w d < n := by
          rw [← he]
          exact hlt
        obtain ⟨e, hreach, b, hhalt⟩ := ih _ hlt' d hd rfl
        exact ⟨e, hreach.head hs, b, hhalt⟩
  exact aux _ (initial (yrProgramTable P)) (fun _ => Nat.zero_le _) rfl

/-! A halt exchange is sound for these terminating deterministic programs.
No complementation closure for general multi-head automata is assumed. -/

private def yrFlip {α : Type} {k q : ℕ} (A : Machine α k q) : Machine α k q where
  start := A.start
  halt s := (A.halt s).map (fun b => !b)
  delta := A.delta

private theorem yr_flip_step {α : Type} {k q : ℕ} (A : Machine α k q)
    (w : List α) (c d : Config k q) :
    Step false (yrFlip A) w c d ↔ Step false A w c d := by
  have hh : (yrFlip A).halt c.state = none ↔ A.halt c.state = none := by
    cases he : A.halt c.state <;> simp [yrFlip, he]
  have hdelta : (yrFlip A).delta c.state (observe false w c) =
      A.delta c.state (observe false w c) := rfl
  unfold Step
  rw [hh, hdelta]

private theorem yr_flip_reach {α : Type} {k q : ℕ} (A : Machine α k q)
    (w : List α) (c d : Config k q) :
    Relation.ReflTransGen (Step false (yrFlip A) w) c d ↔
      Relation.ReflTransGen (Step false A w) c d := by
  constructor
  · intro hr
    induction hr with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hs ih => exact ih.tail ((yr_flip_step A w _ _).mp hs)
  · intro hr
    induction hr with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hs ih => exact ih.tail ((yr_flip_step A w _ _).mpr hs)

private theorem yr_step_unique {α : Type} {k q : ℕ} (A : Machine α k q)
    (hA : Deterministic A) (w : List α) :
    Relator.RightUnique (Step false A w) := by
  intro c d e hd he
  obtain ⟨_, a, ha, hds, hdp, _⟩ := hd
  obtain ⟨_, b, hb, hes, hep, _⟩ := he
  have hab := hA c.state (observe false w c) a b ha hb
  subst b
  have hs : d.state = e.state := hds.trans hes.symm
  have hp : d.pos = e.pos := funext (fun i => (hdp i).trans (hep i).symm)
  cases d
  cases e
  cases hs
  cases hp
  rfl

private theorem yr_terminal_same {α : Type} {k q : ℕ} (A : Machine α k q)
    (hA : Deterministic A) (w : List α) {c d : Config k q} {u v : Bool}
    (hc : Relation.ReflTransGen (Step false A w) (initial A) c)
    (hd : Relation.ReflTransGen (Step false A w) (initial A) d)
    (hu : A.halt c.state = some u) (hv : A.halt d.state = some v) : c = d := by
  rcases Relation.ReflTransGen.total_of_right_unique (yr_step_unique A hA w) hc hd with h | h
  · rcases h.cases_head with he | ⟨e, hs, _⟩
    · exact he
    · have hn := hs.1
      rw [hu] at hn
      cases hn
  · rcases h.cases_head with he | ⟨e, hs, _⟩
    · exact he.symm
    · have hn := hs.1
      rw [hv] at hn
      cases hn

private theorem yr_flip_true {α : Type} {k q : ℕ} (A : Machine α k q) (s : Fin q) :
    (yrFlip A).halt s = some true ↔ A.halt s = some false := by
  cases h : A.halt s with
  | none => simp [yrFlip, h]
  | some b => cases b <;> simp [yrFlip, h]

/-- Theorem 2: the complement of the successful executions of a straight-line
two-head program has a two-head recognizer. -/
theorem yr_program_complement_mem (P : List (Instr 2)) :
    {w : List Sigma3 | ¬ ProgAccepts P w} ∈ R Sigma3 2 false := by
  let A := progMachine P
  let B := yrFlip A
  refine ⟨P.length + 2, B, ?_⟩
  ext w
  change Accepts false B w ↔ ¬ ProgAccepts P w
  have he : Accepts false A w ↔ ProgAccepts P w := mem_language_progMachine_iff P w
  constructor
  · rintro ⟨c, hc, hca⟩ hp
    obtain ⟨d, hd, hda⟩ := he.mpr hp
    have hc' : Relation.ReflTransGen (Step false A w) (initial A) c :=
      (yr_flip_reach A w _ _).mp hc
    have hcf := (yr_flip_true A c.state).mp hca
    have hcd := yr_terminal_same A (progMachine_deterministic P) w hc' hd hcf hda
    rw [hcd, hda] at hcf
    cases hcf
  · intro hp
    obtain ⟨d, hd, b, hb⟩ := yr_program_halts P w
    cases b with
    | false =>
        exact ⟨d, (yr_flip_reach A w _ _).mpr hd, (yr_flip_true A d.state).mpr hb⟩
    | true => exact (hp (he.mp ⟨d,hd,hb⟩)).elim

/-! The field-reading facts of Theorem1Program apply to variable
length fields and to empty fields. The next lemmas use only its
public skip and compare specifications. -/

private theorem yr_field_eq (fs : List (List Sigma3)) (i : ℕ)
    (hi : i < fs.length) : yrField fs i = fs[i] := by simp [yrField, hi]

private theorem yr_field_opt (fs : List (List Sigma3)) (i : ℕ)
    (hi : i < fs.length) : fs[i]? = some (yrField fs i) := by
  rw [yr_field_eq fs i hi, getElem?_pos fs i hi]

private theorem yr_exec_single {k : ℕ} (w : List Sigma3) (c : Instr k)
    (s t : Fin k → ℕ) : ExecProg w [c] s t ↔ ExecInstr w c s t := by
  change (∃ u, ExecInstr w c s u ∧ t = u) ↔ _
  constructor
  · rintro ⟨u, hu, rfl⟩; exact hu
  · intro h; exact ⟨t, h, rfl⟩

private theorem yr_exec_append {k : ℕ} (w : List Sigma3) (P Q : List (Instr k))
    (s t : Fin k → ℕ) :
    ExecProg w (P ++ Q) s t ↔ ∃ u, ExecProg w P s u ∧ ExecProg w Q u t := by
  induction P generalizing s with
  | nil => simp [ExecProg]
  | cons c P ih =>
    change (∃ u, ExecInstr w c s u ∧ ExecProg w (P ++ Q) u t) ↔
      ∃ v, (∃ u, ExecInstr w c s u ∧ ExecProg w P u v) ∧ ExecProg w Q v t
    constructor
    · rintro ⟨u, hu, hp⟩
      obtain ⟨v, hv, hq⟩ := (ih u).mp hp
      exact ⟨v, ⟨u, hu, hv⟩, hq⟩
    · rintro ⟨v, ⟨u, hu, hp⟩, hq⟩
      exact ⟨u, hu, (ih u).mpr ⟨v, hp, hq⟩⟩

private def yrMatches (fs : List (List Sigma3)) (a R m : ℕ) : Prop :=
  ∀ j < m, yrField fs (a + j) = yrField fs (R - j)

private theorem yr_pal_iff (fs : List (List Sigma3)) (b : ℕ) (hn : fs.length = 2 * b) :
    fs.reverse = fs ↔ yrMatches fs 0 (2 * b - 1) b := by
  constructor
  · intro H j hj
    have e := List.getElem?_reverse (l := fs) (i := j) (by omega)
    rw [H, hn] at e
    change yrField fs (0 + j) = yrField fs (2 * b - 1 - j)
    unfold yrField
    rw [Nat.zero_add, e]
  · intro H
    apply List.ext_getElem?
    intro j
    by_cases hj : j < fs.length
    · rw [List.getElem?_reverse hj, hn]
      have hj' : 2 * b - 1 - j < fs.length := by omega
      have he : yrField fs (2 * b - 1 - j) = yrField fs j := by
        by_cases h : j < b
        · have e := (H j h).symm
          simpa only [Nat.zero_add] using e
        · have e := H (2 * b - 1 - j) (by omega)
          change yrField fs (0 + (2 * b - 1 - j)) =
            yrField fs (2 * b - 1 - (2 * b - 1 - j)) at e
          rw [Nat.zero_add, show 2 * b - 1 - (2 * b - 1 - j) = j by omega] at e
          exact e
      rw [yr_field_opt fs _ hj', yr_field_opt fs _ hj, he]
    · exact (getElem?_neg fs.reverse j (by simpa using hj)).trans (getElem?_neg fs j hj).symm

/-- Repeated skips count fields, not cells, and preserve the
position of the unused head. -/
private theorem yr_skip_many (fs : List (List Sigma3)) (hc : yrClean fs)
    (i : Fin 2) (a d : ℕ) (s t : Fin 2 → ℕ)
    (ha : a < fs.length) (hs : s i = yrFieldStart fs a) :
    ExecProg (yrTape fs) (List.replicate d (.skipField i)) s t ↔
      a + d < fs.length ∧ t i = yrFieldStart fs (a + d) ∧
        ∀ j, j ≠ i → t j = s j := by
  induction d generalizing a s t with
  | zero =>
      change t = s ↔ _
      rw [Nat.add_zero]
      constructor
      · rintro rfl
        exact ⟨ha, hs, fun _ _ => rfl⟩
      · rintro ⟨_, ht, hr⟩
        funext j
        by_cases he : j = i
        · subst j
          exact ht.trans hs.symm
        · exact hr j he
  | succ d ih =>
      change (∃ u, ExecInstr (yrTape fs) (.skipField i) s u ∧
        ExecProg (yrTape fs) (List.replicate d (.skipField i)) u t) ↔ _
      have he : a + 1 + d = a + (d + 1) := by omega
      constructor
      · rintro ⟨u, ⟨hu, hstay⟩, hr⟩
        rw [hs] at hu
        obtain ⟨hn, hup⟩ := (yr_skip_start_iff fs hc a ha (u i)).mp hu
        obtain ⟨hn', ht, hrest⟩ := (ih (a + 1) u t hn hup).mp hr
        rw [he] at hn' ht
        exact ⟨hn', ht, fun j hj => (hrest j hj).trans (hstay j hj)⟩
      · rintro ⟨hn, ht, hrest⟩
        let u : Fin 2 → ℕ := fun j => if j = i then yrFieldStart fs (a + 1) else s j
        have hn' : a + 1 < fs.length := by omega
        have hui : u i = yrFieldStart fs (a + 1) := by simp [u]
        have huj (j : Fin 2) (hj : j ≠ i) : u j = s j := by simp [u, hj]
        refine ⟨u, ⟨?_, huj⟩, (ih (a + 1) u t hn' hui).mpr ?_⟩
        · rw [hs]
          exact (yr_skip_start_iff fs hc a ha (u i)).mpr ⟨hn',hui⟩
        · rw [he]
          exact ⟨hn, ht, fun j hj => (hrest j hj).trans (huj j hj).symm⟩

private def yrPairPrefix (i j : ℕ) : List (Instr 2) :=
  List.replicate i (.skipField 0) ++ List.replicate j (.skipField 1)

private def yrPairProgram (i j : ℕ) : List (Instr 2) :=
  yrPairPrefix i j ++ [.compare 0 1]

private theorem yr_two_indices (i : Fin 2) : i = 0 ∨ i = 1 := by
  fin_cases i
  · exact Or.inl rfl
  · exact Or.inr rfl

private theorem yr_pair_prefix (fs : List (List Sigma3)) (hc : yrClean fs)
    (hf : 0 < fs.length) (i j : ℕ) (t : Fin 2 → ℕ) :
    ExecProg (yrTape fs) (yrPairPrefix i j) (fun _ => 0) t ↔
      i < fs.length ∧ j < fs.length ∧
        t 0 = yrFieldStart fs i ∧ t 1 = yrFieldStart fs j := by
  have hzero : 0 = yrFieldStart fs 0 := by simp [yrFieldStart]
  unfold yrPairPrefix
  rw [yr_exec_append]
  constructor
  · rintro ⟨u, hu, ht⟩
    have hu' := (yr_skip_many fs hc 0 0 i (fun _ => 0) u hf hzero).mp hu
    have huone : u 1 = yrFieldStart fs 0 :=
      (hu'.2.2 1 (by decide)).trans hzero
    have ht' := (yr_skip_many fs hc 1 0 j u t hf huone).mp ht
    exact ⟨by simpa only [Nat.zero_add] using hu'.1,
      by simpa only [Nat.zero_add] using ht'.1,
      (ht'.2.2 0 (by decide)).trans (by simpa only [Nat.zero_add] using hu'.2.1),
      by simpa only [Nat.zero_add] using ht'.2.1⟩
  · rintro ⟨hi,hj,htzero,htone⟩
    let u : Fin 2 → ℕ := fun l => if l = 0 then yrFieldStart fs i else 0
    have huone : u 1 = yrFieldStart fs 0 := by simp [u, yrFieldStart]
    refine ⟨u, (yr_skip_many fs hc 0 0 i (fun _ => 0) u hf hzero).mpr ?_,
      (yr_skip_many fs hc 1 0 j u t hf huone).mpr ?_⟩
    · simp only [Nat.zero_add]
      exact ⟨hi, by simp [u], fun l hl => by simp [u, hl]⟩
    · simp only [Nat.zero_add]
      refine ⟨hj, htone, ?_⟩
      intro l hl
      rcases yr_two_indices l with rfl | rfl
      · simpa [u] using htzero
      · exact (hl rfl).elim

private theorem yr_pair_exec (fs : List (List Sigma3)) (hc : yrClean fs)
    (hf : 0 < fs.length) (i j : ℕ) (t : Fin 2 → ℕ) :
    ExecProg (yrTape fs) (yrPairProgram i j) (fun _ => 0) t ↔
      i < fs.length ∧ j < fs.length ∧ yrField fs i = yrField fs j ∧
        t 0 = yrFieldEnd fs i ∧ t 1 = yrFieldEnd fs j := by
  unfold yrPairProgram
  rw [yr_exec_append]
  constructor
  · rintro ⟨u, hu, ht⟩
    obtain ⟨hi,hj,hu0,hu1⟩ := (yr_pair_prefix fs hc hf i j u).mp hu
    have hcmp := (yr_exec_single _ _ _ _).mp ht
    change (0 : Fin 2) ≠ 1 ∧ CompareRel (yrTape fs) (u 0) (u 1) (t 0) (t 1) ∧ _ at hcmp
    have hrel := hcmp.2.1
    rw [hu0, hu1] at hrel
    exact ⟨hi,hj,(yr_compare_start_iff fs hc i j hi hj (t 0) (t 1)).mp hrel⟩
  · rintro ⟨hi,hj,he,ht0,ht1⟩
    let u : Fin 2 → ℕ := fun l => if l = 0 then yrFieldStart fs i else yrFieldStart fs j
    have hu0 : u 0 = yrFieldStart fs i := by simp [u]
    have hu1 : u 1 = yrFieldStart fs j := by simp [u]
    refine ⟨u, (yr_pair_prefix fs hc hf i j u).mpr ⟨hi,hj,hu0,hu1⟩,
      (yr_exec_single _ _ _ _).mpr ?_⟩
    refine ⟨by decide, ?_, ?_⟩
    · rw [hu0, hu1]
      exact (yr_compare_start_iff fs hc i j hi hj (t 0) (t 1)).mpr ⟨he,ht0,ht1⟩
    · intro l hzero hone
      exact ((yr_two_indices l).elim hzero hone).elim

/-- Theorem 2: the two-head mirror test accepts exactly when the two indicated
fields exist and have equal contents. -/
theorem yr_pair_program_spec (w : List Sigma3) (i j : ℕ) :
    ProgAccepts (yrPairProgram i j) w ↔
      i < (w.splitOn sep).length ∧ j < (w.splitOn sep).length ∧
        yrField (w.splitOn sep) i = yrField (w.splitOn sep) j := by
  let fs := w.splitOn sep
  have hclean : yrClean fs := yr_split_clean w
  have hf : 0 < fs.length := List.length_pos_iff.mpr (List.splitOn_ne_nil sep w)
  have hw : yrTape fs = w := List.intercalate_splitOn sep
  change (∃ t, ExecProg w (yrPairProgram i j) (fun _ => 0) t) ↔ _
  constructor
  · rintro ⟨t, ht⟩
    rw [← hw] at ht
    obtain ⟨hi,hj,he,_,_⟩ := (yr_pair_exec fs hclean hf i j t).mp ht
    exact ⟨hi,hj,he⟩
  · rintro ⟨hi,hj,he⟩
    let t : Fin 2 → ℕ := fun l => if l = 0 then yrFieldEnd fs i else yrFieldEnd fs j
    refine ⟨t, ?_⟩
    rw [← hw]
    exact (yr_pair_exec fs hclean hf i j t).mpr
      ⟨hi,hj,he,by simp [t],by simp [t]⟩

private def yrCountProgram (m : ℕ) : List (Instr 2) :=
  yrPairProgram m m ++ [.atEnd 0]

/-- Theorem 2: two distinct physical heads may compare the same field without
sensing. The last-field test thus checks exactly m+1 fields. -/
theorem yr_count_program_spec (w : List Sigma3) (m : ℕ) :
    ProgAccepts (yrCountProgram m) w ↔ (w.splitOn sep).length = m + 1 := by
  let fs := w.splitOn sep
  have hclean : yrClean fs := yr_split_clean w
  have hf : 0 < fs.length := List.length_pos_iff.mpr (List.splitOn_ne_nil sep w)
  have hw : yrTape fs = w := List.intercalate_splitOn sep
  change (∃ t, ExecProg w (yrCountProgram m) (fun _ => 0) t) ↔ fs.length = m + 1
  constructor
  · rintro ⟨t, ht⟩
    rw [← hw, yrCountProgram, yr_exec_append] at ht
    obtain ⟨u,hu,hend⟩ := ht
    obtain ⟨hm,_,_,hu0,_⟩ := (yr_pair_exec fs hclean hf m m u).mp hu
    have hend' := (yr_exec_single _ _ _ _).mp hend
    have hnone : (yrTape fs)[u 0]? = none := hend'.1
    rw [hu0, (yr_field_cells fs m hm).2] at hnone
    by_cases hh : m + 1 < fs.length
    · rw [if_pos hh] at hnone
      cases hnone
    · omega
  · intro hn
    have hm : m < fs.length := by omega
    let t : Fin 2 → ℕ := fun _ => yrFieldEnd fs m
    refine ⟨t, ?_⟩
    rw [← hw, yrCountProgram, yr_exec_append]
    refine ⟨t, (yr_pair_exec fs hclean hf m m t).mpr ⟨hm,hm,rfl,rfl,rfl⟩,
      (yr_exec_single _ _ _ _).mpr ?_⟩
    refine ⟨?_, rfl⟩
    change (yrTape fs)[yrFieldEnd fs m]? = none
    rw [(yr_field_cells fs m hm).2, if_neg (show ¬ m + 1 < fs.length by omega)]

/-! Finite union of failed tests. The grammar failure branch is
outside the field comparisons, so it includes every malformed word. -/

private def yrTestProgram (b : ℕ) (r : Fin (b + 1)) : List (Instr 2) :=
  if r.val = 0 then yrCountProgram (2 * b - 1)
  else yrPairProgram (r.val - 1) (2 * b - 1 - (r.val - 1))

private def yrFailureLanguage (b : ℕ) (r : Fin (b + 1)) : Set (List Sigma3) :=
  {w | ¬ ProgAccepts (yrTestProgram b r) w}

/-- Theorem 2: a fixed positive palindrome grammar is the conjunction of the
exact-count test and its finitely many mirror tests. -/
theorem yr_test_programs_iff (b : ℕ) (hb : 1 ≤ b) (w : List Sigma3) :
    (∀ r : Fin (b + 1), ProgAccepts (yrTestProgram b r) w) ↔ w ∈ langPal b := by
  let fs := w.splitOn sep
  constructor
  · intro h
    have hz := h (0 : Fin (b + 1))
    have hcount : ProgAccepts (yrCountProgram (2 * b - 1)) w := by
      have hzero : (0 : Fin (b + 1)).val = 0 := by simp
      unfold yrTestProgram at hz
      rw [if_pos hzero] at hz
      exact hz
    have hlen := (yr_count_program_spec w (2 * b - 1)).mp hcount
    change fs.length = 2 * b - 1 + 1 at hlen
    have hn : fs.length = 2 * b := by omega
    have hm : yrMatches fs 0 (2 * b - 1) b := by
      intro i hi
      let r : Fin (b + 1) := ⟨i+1, by omega⟩
      have ht := h r
      have he : yrTestProgram b r = yrPairProgram i (2 * b - 1 - i) := by
        change (if i + 1 = 0 then yrCountProgram (2 * b - 1)
          else yrPairProgram (i + 1 - 1) (2 * b - 1 - (i + 1 - 1))) = _
        rw [if_neg (by omega : i + 1 ≠ 0), Nat.add_sub_cancel]
      rw [he] at ht
      simpa only [Nat.zero_add] using ((yr_pair_program_spec w i (2 * b - 1 - i)).mp ht).2.2
    exact ⟨hn,(yr_pal_iff fs b hn).mpr hm⟩
  · intro hw r
    have hn : fs.length = 2 * b := hw.1
    have hm := (yr_pal_iff fs b hn).mp hw.2
    by_cases hr : r.val = 0
    · rw [yrTestProgram, if_pos hr]
      apply (yr_count_program_spec w _).mpr
      change fs.length = 2 * b - 1 + 1
      omega
    · rw [yrTestProgram, if_neg hr]
      apply (yr_pair_program_spec w _ _).mpr
      have hlt := r.isLt
      refine ⟨by change r.val - 1 < fs.length; omega,
        by change 2 * b - 1 - (r.val - 1) < fs.length; omega, ?_⟩
      have h := hm (r.val - 1) (by omega)
      simpa only [Nat.zero_add] using h

/-- Theorem 2, upper direction. The grammar and pair tests are
complemented only after proving actual termination. This needs
finite union, but not intersection or general complement closure. -/
theorem yr_lang_complement_upper_holds (_hI : c1IntersectionRegularStatement)
    (hU : c1UnionStatement) (k : ℕ) (_hk : 1 ≤ k) :
    yrLangComplement k ∈ R Sigma3 2 false := by
  classical
  let b := yrThreshold k
  have hb : 1 ≤ b := yr_threshold_pos k
  have hbranch (r : Fin (b + 1)) : yrFailureLanguage b r ∈ R Sigma3 2 false :=
    yr_program_complement_mem (yrTestProgram b r)
  have hmem := hU Sigma3 (inferInstance : Fintype Sigma3) 2 (by decide)
    false (b + 1) (yrFailureLanguage b) hbranch
  have he : {w | ∃ r : Fin (b + 1), w ∈ yrFailureLanguage b r} =
      yrLangComplement k := by
    ext w
    change (∃ r : Fin (b + 1), ¬ ProgAccepts (yrTestProgram b r) w) ↔
      w ∉ langPal b
    rw [← yr_test_programs_iff b hb w]
    exact not_forall.symm
  rw [← he]
  exact hmem

end Agafonov.MultiheadLanguage

#print axioms Agafonov.MultiheadLanguage.yr_program_halts
#print axioms Agafonov.MultiheadLanguage.yr_program_complement_mem
#print axioms Agafonov.MultiheadLanguage.yr_pair_program_spec
#print axioms Agafonov.MultiheadLanguage.yr_count_program_spec
#print axioms Agafonov.MultiheadLanguage.yr_test_programs_iff
#print axioms Agafonov.MultiheadLanguage.yr_lang_complement_upper_holds
