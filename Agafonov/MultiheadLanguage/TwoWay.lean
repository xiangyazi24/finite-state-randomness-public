import Agafonov.MultiheadLanguage.DataIndependent
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Filter
import Mathlib.Tactic.DeriveFintype

/-!
# Two-way finite automata with several heads

Ďuriš, Královič and Pardubská, *Tight hierarchy of data-independent
multi-head automata*, JCSS 114 (2020), Definitions 1–2 and Theorem 12.

Positions are 0 through n+1: left marker, n data cells, right marker.
Every head starts at the left marker. Moves are simultaneous, and may
stay. Acceptance is finite reachability of a final configuration with
no legal successor. An infinite computation is not accepting.

The data-independence convention is full padding (F in the cold audit):
after a maximal finite run stops, repeat its last configuration
semantically at every later time. These repetitions are not steps.
The common-defined-time predicate P is separate; it is not identified
with F. Theorem 12 uses nonsensing machines. An optional coincidence
component permits the embedding of the existing sensing machines too.
-/

namespace Agafonov.MultiheadLanguage

/-- The two distinct markers are outside the input alphabet. -/
inductive TwoWaySymbol (α : Type)
  | left
  | data (a : α)
  | right
  deriving DecidableEq

/-- A physical movement of one cell, or a stationary head. -/
inductive TwoWayDir
  | left
  | stay
  | right
  deriving DecidableEq, Fintype

/-- Finite observations; no time, absolute position or length oracle. -/
structure TwoWayView (α : Type) (k : ℕ) where
  letters : Fin k → TwoWaySymbol α
  coincident : Fin k → Fin k → Bool

abbrev TwoWayAction (q k : ℕ) := Fin q × (Fin k → TwoWayDir)

/-- A finite transition table and a set of final states represented
by its Boolean characteristic function. Illegal marker moves in the
candidate table are discarded; they are never clamped or executed.
The legal table is defined below. -/
structure TwoWayMachine (α : Type) (k q : ℕ) where
  start : Fin q
  final : Fin q → Bool
  table : Fin q → TwoWayView α k → Finset (TwoWayAction q k)

/-- The left marker is a real cell; on a legal positive position the
ordinary lookup is shifted by one. Values outside the tape are not
reachable by legal steps. -/
def twoWayLetter {α : Type} (w : List α) : ℕ → TwoWaySymbol α
  | 0 => .left
  | p + 1 =>
      match w[p]? with
      | none => .right
      | some a => .data a

/-- Both markers remain distinct even on the empty word. -/
theorem twoWayLetter_left {α : Type} (w : List α) :
    twoWayLetter w 0 = .left := rfl

theorem twoWayLetter_right {α : Type} (w : List α) :
    twoWayLetter w (w.length + 1) = .right := by
  change (match w[w.length]? with
    | none => TwoWaySymbol.right
    | some a => TwoWaySymbol.data a) = TwoWaySymbol.right
  have h : w[w.length]? = none := List.getElem?_eq_none_iff.mpr le_rfl
  rw [h]

private theorem tw_left_pos {α : Type} (w : List α) (p : ℕ)
    (h : twoWayLetter w p = .left) : p = 0 := by
  cases p with
  | zero => rfl
  | succ p =>
      cases he : w[p]? <;> simp [twoWayLetter, he] at h

private theorem tw_right_pos {α : Type} (w : List α) (p : ℕ)
    (hp : p ≤ w.length + 1) (h : twoWayLetter w p = .right) :
    p = w.length + 1 := by
  cases p with
  | zero => cases h
  | succ p =>
      cases he : w[p]? with
      | none =>
          have hlo : w.length ≤ p := List.getElem?_eq_none_iff.mp he
          omega
      | some a =>
          simp [twoWayLetter, he] at h

def twoWayInitial {α : Type} {k q : ℕ} (A : TwoWayMachine α k q) :
    Config k q :=
  ⟨A.start, fun _ => 0⟩

def twoWayObserve {α : Type} {k q : ℕ} (sense : Bool)
    (w : List α) (c : Config k q) : TwoWayView α k :=
  ⟨fun i => twoWayLetter w (c.pos i),
    fun i j => if sense then decide (c.pos i = c.pos j) else false⟩

/-- The admissible table entries never direct a head out of a marker. -/
def TwoWayActionLegal {α : Type} {k q : ℕ} (v : TwoWayView α k)
    (a : TwoWayAction q k) : Prop :=
  ∀ i, (v.letters i = .left → a.2 i ≠ .left) ∧
    (v.letters i = .right → a.2 i ≠ .right)

/-- The actual transition table, filtered by marker legality. -/
noncomputable def TwoWayMachine.legalActions {α : Type} {k q : ℕ}
    (A : TwoWayMachine α k q) (s : Fin q) (v : TwoWayView α k) :
    Finset (TwoWayAction q k) := by
  classical
  exact (A.table s v).filter (TwoWayActionLegal v)

theorem twoWay_mem_legalActions {α : Type} {k q : ℕ}
    (A : TwoWayMachine α k q) (s : Fin q) (v : TwoWayView α k)
    (a : TwoWayAction q k) :
    a ∈ A.legalActions s v ↔ a ∈ A.table s v ∧ TwoWayActionLegal v a := by
  classical
  unfold TwoWayMachine.legalActions
  exact Finset.mem_filter

/-- Exact natural-number equations for a unit move. In particular
left is a predecessor equation, not saturating subtraction. -/
def TwoWayMoveAt : TwoWayDir → ℕ → ℕ → Prop
  | .left, p, r => p = r + 1
  | .stay, p, r => r = p
  | .right, p, r => r = p + 1

/-- A left move cannot be executed at coordinate zero. -/
theorem twoWay_no_left_at_zero (r : ℕ) : ¬ TwoWayMoveAt .left 0 r := by
  change ¬ 0 = r + 1
  omega

/-- Exact step relation. The source and target positions are legal.
The bounds and movement equations already enforce marker legality,
so the equivalent legal-table formulation is proved below. -/
def TwoWayStep {α : Type} {k q : ℕ} (sense : Bool)
    (A : TwoWayMachine α k q) (w : List α) (c d : Config k q) : Prop :=
  (∀ i, c.pos i ≤ w.length + 1) ∧
    ∃ a ∈ A.table c.state (twoWayObserve sense w c),
      d.state = a.1 ∧ (∀ i, TwoWayMoveAt (a.2 i) (c.pos i) (d.pos i)) ∧
      ∀ i, d.pos i ≤ w.length + 1

private theorem tw_move_legal {α : Type} {k q : ℕ}
    (sense : Bool) (w : List α) (c d : Config k q) (a : TwoWayAction q k)
    (hc : ∀ i, c.pos i ≤ w.length + 1)
    (hm : ∀ i, TwoWayMoveAt (a.2 i) (c.pos i) (d.pos i))
    (hd : ∀ i, d.pos i ≤ w.length + 1) :
    TwoWayActionLegal (twoWayObserve sense w c) a := by
  intro i
  constructor
  · intro hs hdir
    have hzero := tw_left_pos w (c.pos i) hs
    have hmove := hm i
    rw [hdir] at hmove
    change c.pos i = d.pos i + 1 at hmove
    omega
  · intro hs hdir
    have hright := tw_right_pos w (c.pos i) (hc i) hs
    have hmove := hm i
    rw [hdir] at hmove
    change d.pos i = c.pos i + 1 at hmove
    have hb := hd i
    omega

/-- The step relation is exactly the transition relation of the
filtered legal finite table, with no extra out-of-tape steps. -/
theorem twoWayStep_iff_legal {α : Type} {k q : ℕ} (sense : Bool)
    (A : TwoWayMachine α k q) (w : List α) (c d : Config k q) :
    TwoWayStep sense A w c d ↔
      (∀ i, c.pos i ≤ w.length + 1) ∧
        ∃ a ∈ A.legalActions c.state (twoWayObserve sense w c),
          d.state = a.1 ∧ (∀ i, TwoWayMoveAt (a.2 i) (c.pos i) (d.pos i)) ∧
          ∀ i, d.pos i ≤ w.length + 1 := by
  constructor
  · rintro ⟨hc, a, ha, hs, hm, hd⟩
    exact ⟨hc, a, (twoWay_mem_legalActions A _ _ _).2
      ⟨ha, tw_move_legal sense w c d a hc hm hd⟩, hs, hm, hd⟩
  · rintro ⟨hc, a, ha, hs, hm, hd⟩
    exact ⟨hc, a, ((twoWay_mem_legalActions A _ _ _).1 ha).1, hs, hm, hd⟩

/-- Determinism is uniqueness of legal actions in every finite view. -/
def TwoWayDeterministic {α : Type} {k q : ℕ} (A : TwoWayMachine α k q) : Prop :=
  ∀ s v a b, a ∈ A.legalActions s v → b ∈ A.legalActions s v → a = b

private theorem tw_config_eq {k q : ℕ} {c d : Config k q}
    (hs : c.state = d.state) (hp : c.pos = d.pos) : c = d := by
  cases c
  cases d
  cases hs
  cases hp
  rfl

/-- A deterministic table has at most one legal next configuration. -/
theorem twoWayStep_deterministic {α : Type} {k q : ℕ}
    (sense : Bool) (A : TwoWayMachine α k q) (hA : TwoWayDeterministic A)
    (w : List α) {c d e : Config k q}
    (hd : TwoWayStep sense A w c d) (he : TwoWayStep sense A w c e) :
    d = e := by
  obtain ⟨_, a, ha, hds, hdm, _⟩ := (twoWayStep_iff_legal sense A w c d).1 hd
  obtain ⟨_, b, hb, hes, hem, _⟩ := (twoWayStep_iff_legal sense A w c e).1 he
  have hab := hA c.state (twoWayObserve sense w c) a b ha hb
  subst b
  apply tw_config_eq (hds.trans hes.symm)
  funext i
  have hmove := hdm i
  have hmove' := hem i
  cases hdir : a.2 i <;> simp only [hdir, TwoWayMoveAt] at hmove hmove' <;> omega

/-- Local deadlock, regardless of the final-state bit. -/
def TwoWayTerminal {α : Type} {k q : ℕ} (sense : Bool)
    (A : TwoWayMachine α k q) (w : List α) (c : Config k q) : Prop :=
  ∀ d, ¬ TwoWayStep sense A w c d

/-- Acceptance is a finite maximal computation ending in a final state.
Neither a visit to a nonterminal final state nor padded stuttering accepts. -/
def TwoWayAccepts {α : Type} {k q : ℕ} (sense : Bool)
    (A : TwoWayMachine α k q) (w : List α) : Prop :=
  ∃ c, Relation.ReflTransGen (TwoWayStep sense A w) (twoWayInitial A) c ∧
    A.final c.state = true ∧ TwoWayTerminal sense A w c

def twoWayLanguage {α : Type} {k q : ℕ} (sense : Bool)
    (A : TwoWayMachine α k q) : Set (List α) :=
  {w | TwoWayAccepts sense A w}

/-- Real (unpadded) reachability at a specified time. -/
def TwoWayReachAt {α : Type} {k q : ℕ} (sense : Bool)
    (A : TwoWayMachine α k q) (w : List α) : ℕ → Config k q → Prop
  | 0, c => c = twoWayInitial A
  | t + 1, c => ∃ d, TwoWayReachAt sense A w t d ∧ TwoWayStep sense A w d c

/-- Full padded reachability: the only padding is at local deadlock. -/
def TwoWayPaddedReach {α : Type} {k q : ℕ} (sense : Bool)
    (A : TwoWayMachine α k q) (w : List α) : ℕ → Config k q → Prop
  | 0, c => c = twoWayInitial A
  | t + 1, c => ∃ d, TwoWayPaddedReach sense A w t d ∧
      (TwoWayStep sense A w d c ∨ (c = d ∧ TwoWayTerminal sense A w d))

/-- Every time has at least one padded configuration, including on
deadlocked and nonhalting inputs. Thus the schedule condition is not vacuous. -/
theorem twoWayPaddedReach_exists {α : Type} {k q : ℕ}
    (sense : Bool) (A : TwoWayMachine α k q) (w : List α) (t : ℕ) :
    ∃ c, TwoWayPaddedReach sense A w t c := by
  classical
  induction t with
  | zero => exact ⟨twoWayInitial A, rfl⟩
  | succ t ih =>
      obtain ⟨d, hd⟩ := ih
      by_cases h : ∃ c, TwoWayStep sense A w d c
      · obtain ⟨c, hc⟩ := h
        exact ⟨c, d, hd, Or.inl hc⟩
      · exact ⟨d, d, hd, Or.inr ⟨rfl, fun c hc => h ⟨c,hc⟩⟩⟩

/-- Definition 2, weak common-defined-time version (P). This is not
the convention used by the Theorem 12 contract. -/
def TwoWayPrefixIndependent {α : Type} {k q : ℕ} (sense : Bool)
    (A : TwoWayMachine α k q) : Prop :=
  ∃ f : ℕ → ℕ → Fin k → ℕ, ∀ (w : List α) (t : ℕ) (c : Config k q),
    TwoWayReachAt sense A w t c → ∀ i, c.pos i = f w.length t i

/-- Definition 2, full-trajectory version (F): the schedule is semantic,
and quantifies over every word and all branches, including after halt. -/
def TwoWayDataIndependent {α : Type} {k q : ℕ} (sense : Bool)
    (A : TwoWayMachine α k q) : Prop :=
  ∃ f : ℕ → ℕ → Fin k → ℕ, ∀ (w : List α) (t : ℕ) (c : Config k q),
    TwoWayPaddedReach sense A w t c → ∀ i, c.pos i = f w.length t i

/-- The stronger convention U also synchronizes the first terminal time.
For an infinite computation the terminal predicate never becomes true. -/
def TwoWayUniformDuration {α : Type} {k q : ℕ} (sense : Bool)
    (A : TwoWayMachine α k q) : Prop :=
  TwoWayDataIndependent sense A ∧
    ∀ (w v : List α), w.length = v.length → ∀ t c d,
      TwoWayPaddedReach sense A w t c → TwoWayPaddedReach sense A v t d →
        (TwoWayTerminal sense A w c ↔ TwoWayTerminal sense A v d)

/-- Real reachability is included in padded reachability. -/
theorem twoWayReachAt_padded {α : Type} {k q : ℕ} (sense : Bool)
    (A : TwoWayMachine α k q) (w : List α) (t : ℕ) (c : Config k q)
    (hc : TwoWayReachAt sense A w t c) : TwoWayPaddedReach sense A w t c := by
  induction t generalizing c with
  | zero => exact hc
  | succ t ih =>
      obtain ⟨d, hd, hs⟩ := hc
      exact ⟨d, ih d hd, Or.inl hs⟩

/-- Full padded independence implies common-defined-time independence;
the reverse implication is not asserted. -/
theorem twoWayDataIndependent_prefix {α : Type} {k q : ℕ} (sense : Bool)
    (A : TwoWayMachine α k q) (hA : TwoWayDataIndependent sense A) :
    TwoWayPrefixIndependent sense A := by
  obtain ⟨f, hf⟩ := hA
  exact ⟨f, fun w t c hc i => hf w t c (twoWayReachAt_padded sense A w t c hc) i⟩

/-- Two-way nondeterministic, deterministic and deterministic
data-independent language classes, with the same sensing flag as R. -/
def RTwoWay (α : Type) (k : ℕ) (sense : Bool) : Set (Set (List α)) :=
  {L | ∃ (q : ℕ) (A : TwoWayMachine α k q), twoWayLanguage sense A = L}

def RDTwoWay (α : Type) (k : ℕ) (sense : Bool) : Set (Set (List α)) :=
  {L | ∃ (q : ℕ) (A : TwoWayMachine α k q),
    TwoWayDeterministic A ∧ twoWayLanguage sense A = L}

def RDiTwoWay (α : Type) (k : ℕ) (sense : Bool) : Set (Set (List α)) :=
  {L | ∃ (q : ℕ) (A : TwoWayMachine α k q),
    TwoWayDeterministic A ∧ TwoWayDataIndependent sense A ∧ twoWayLanguage sense A = L}

private def tw_eraseMarker {α : Type} : TwoWaySymbol α → Option α
  | .left => none
  | .data a => some a
  | .right => none

private def tw_eraseView {α : Type} {k : ℕ} (v : TwoWayView α k) : View α k :=
  ⟨fun i => tw_eraseMarker (v.letters i), v.coincident⟩

private def tw_liftDir : Bool → TwoWayDir
  | false => .stay
  | true => .right

private def tw_liftAction {q k : ℕ} (a : Action q k) :
    TwoWayAction (q + 1) k :=
  ⟨a.1.succ, fun i => tw_liftDir (a.2 i)⟩

/-- Shift positions by one and encode old states by successors.
State zero is reserved for the common initial advance. -/
def oneWayLiftConfig {k q : ℕ} (c : Config k q) : Config k (q + 1) :=
  ⟨c.state.succ, fun i => c.pos i + 1⟩

/-- Exact embedding of the existing first-data-start one-way machine.
A single common initial step moves all heads off the left marker.
Thereafter old halt outcomes become terminal final/nonfinal states;
an undefined old action or an action beyond the right marker does
not create an accepting step. No head moves left in the embedding. -/
noncomputable def oneWayToTwoWay {α : Type} {k q : ℕ} (A : Machine α k q) :
    TwoWayMachine α k (q + 1) := by
  classical
  exact {
    start := 0
    final := Fin.cases false (fun s => decide (A.halt s = some true))
    table := Fin.cases
      (fun _ : TwoWayView α k =>
        {(A.start.succ, fun _ : Fin k => TwoWayDir.right)})
      (fun s v => if A.halt s = none then
        (A.delta s (tw_eraseView v)).image tw_liftAction else ∅) }

private theorem tw_erase_lift {α : Type} {k q : ℕ} (sense : Bool)
    (w : List α) (c : Config k q) :
    tw_eraseView (twoWayObserve sense w (oneWayLiftConfig c)) = observe sense w c := by
  have hl : (fun i => tw_eraseMarker (twoWayLetter w (c.pos i + 1))) =
      (fun i => w[c.pos i]?) := by
    funext i
    change tw_eraseMarker (match w[c.pos i]? with
      | none => TwoWaySymbol.right
      | some a => TwoWaySymbol.data a) = w[c.pos i]?
    cases w[c.pos i]? <;> rfl
  have hc : (fun i j : Fin k => if sense then
      decide (c.pos i + 1 = c.pos j + 1) else false) =
      (fun i j : Fin k => if sense then decide (c.pos i = c.pos j) else false) := by
    funext i j
    cases sense with
    | false => rfl
    | true =>
        change decide (Nat.succ (c.pos i) = Nat.succ (c.pos j)) =
          decide (c.pos i = c.pos j)
        simp only [Nat.succ.injEq]
  change View.mk (fun i => tw_eraseMarker (twoWayLetter w (c.pos i + 1)))
      (fun i j => if sense then decide (c.pos i + 1 = c.pos j + 1) else false) =
    View.mk (fun i => w[c.pos i]?)
      (fun i j => if sense then decide (c.pos i = c.pos j) else false)
  rw [hl, hc]

private theorem tw_lift_move (b : Bool) (p r : ℕ) :
    TwoWayMoveAt (tw_liftDir b) (p + 1) r ↔ r = (p + b.toNat) + 1 := by
  cases b <;> rfl

private theorem tw_liftTable_mem {α : Type} {k q : ℕ} (A : Machine α k q)
    (s : Fin q) (v : TwoWayView α k) (a : TwoWayAction (q + 1) k) :
    a ∈ (oneWayToTwoWay A).table s.succ v ↔
      A.halt s = none ∧ ∃ b ∈ A.delta s (tw_eraseView v), tw_liftAction b = a := by
  classical
  change a ∈ (if A.halt s = none then
    (A.delta s (tw_eraseView v)).image tw_liftAction else ∅) ↔ _
  by_cases h : A.halt s = none
  · rw [if_pos h]
    exact ⟨fun ha => ⟨h, Finset.mem_image.mp ha⟩,
      fun ha => Finset.mem_image.mpr ha.2⟩
  · simp [h]

/-- The added initial advance is legal even on the empty input. -/
theorem oneWayToTwoWay_initial_step {α : Type} {k q : ℕ}
    (sense : Bool) (A : Machine α k q) (w : List α) :
    TwoWayStep sense (oneWayToTwoWay A) w (twoWayInitial (oneWayToTwoWay A))
      (oneWayLiftConfig (initial A)) := by
  classical
  refine ⟨fun _ => Nat.zero_le _, (A.start.succ, fun _ => TwoWayDir.right),
    ?_, rfl, fun _ => rfl, ?_⟩
  · change (A.start.succ, fun _ : Fin k => TwoWayDir.right) ∈
      ({(A.start.succ, fun _ : Fin k => TwoWayDir.right)} :
        Finset (TwoWayAction (q + 1) k))
    exact Finset.mem_singleton_self _
  · intro i
    change 0 + 1 ≤ w.length + 1
    exact Nat.succ_le_succ (Nat.zero_le _)

private theorem tw_initial_successor {α : Type} {k q : ℕ}
    {sense : Bool} (A : Machine α k q) {w : List α} {d : Config k (q + 1)}
    (hs : TwoWayStep sense (oneWayToTwoWay A) w
      (twoWayInitial (oneWayToTwoWay A)) d) :
    d = oneWayLiftConfig (initial A) := by
  classical
  obtain ⟨_, a, ha, hstate, hm, _⟩ := hs
  change a ∈ ({(A.start.succ, fun _ : Fin k => TwoWayDir.right)} :
    Finset (TwoWayAction (q + 1) k)) at ha
  have hae := Finset.mem_singleton.mp ha
  subst a
  apply tw_config_eq hstate
  funext i
  exact hm i

private theorem tw_lift_step {α : Type} {k q : ℕ} {sense : Bool}
    (A : Machine α k q) {w : List α} {c d : Config k q}
    (hc : ∀ i, c.pos i ≤ w.length) (hs : Step sense A w c d) :
    TwoWayStep sense (oneWayToTwoWay A) w (oneWayLiftConfig c) (oneWayLiftConfig d) := by
  obtain ⟨hh, a, ha, hstate, hm, hd⟩ := hs
  refine ⟨fun i => Nat.succ_le_succ (hc i), tw_liftAction a, ?_, ?_, ?_,
    fun i => Nat.succ_le_succ (hd i)⟩
  · apply (tw_liftTable_mem A c.state _ _).2
    refine ⟨hh, a, ?_, rfl⟩
    rw [tw_erase_lift]
    exact ha
  · exact congrArg Fin.succ hstate
  · intro i
    exact (tw_lift_move (a.2 i) (c.pos i) (d.pos i + 1)).2
      (congrArg (fun p : ℕ => p + 1) (hm i))

private theorem tw_lift_successor {α : Type} {k q : ℕ} {sense : Bool}
    (A : Machine α k q) {w : List α} {c : Config k q} {e : Config k (q + 1)}
    (hs : TwoWayStep sense (oneWayToTwoWay A) w (oneWayLiftConfig c) e) :
    ∃ d, Step sense A w c d ∧ e = oneWayLiftConfig d := by
  obtain ⟨_, a, ha, hstate, hm, he⟩ := hs
  obtain ⟨hh, b, hb, hba⟩ := (tw_liftTable_mem A c.state _ a).1 ha
  rw [tw_erase_lift] at hb
  subst a
  let d : Config k q := ⟨b.1, fun i => c.pos i + (b.2 i).toNat⟩
  have hp (i : Fin k) : e.pos i = d.pos i + 1 :=
    (tw_lift_move (b.2 i) (c.pos i) (e.pos i)).1 (hm i)
  refine ⟨d, ⟨hh, b, hb, rfl, fun _ => rfl, ?_⟩, ?_⟩
  · intro i
    have hi := he i
    rw [hp i] at hi
    exact Nat.le_of_succ_le_succ hi
  · exact tw_config_eq hstate (funext hp)

private theorem tw_oneWay_reach_bound {α : Type} {k q : ℕ} {sense : Bool}
    (A : Machine α k q) {w : List α} {c : Config k q}
    (h : Relation.ReflTransGen (Step sense A w) (initial A) c) :
    ∀ i, c.pos i ≤ w.length := by
  cases h with
  | refl => exact fun _ => Nat.zero_le _
  | tail _ hs =>
      obtain ⟨_, _, _, _, _, hb⟩ := hs
      exact hb

private theorem tw_lift_reach {α : Type} {k q : ℕ} {sense : Bool}
    (A : Machine α k q) {w : List α} {c : Config k q}
    (h : Relation.ReflTransGen (Step sense A w) (initial A) c) :
    Relation.ReflTransGen (TwoWayStep sense (oneWayToTwoWay A) w)
      (twoWayInitial (oneWayToTwoWay A)) (oneWayLiftConfig c) := by
  induction h with
  | refl => exact Relation.ReflTransGen.single (oneWayToTwoWay_initial_step sense A w)
  | tail hrest hs ih =>
      exact ih.tail (tw_lift_step A (tw_oneWay_reach_bound A hrest) hs)

private theorem tw_reach_cases {α : Type} {k q : ℕ} {sense : Bool}
    (A : Machine α k q) {w : List α} {e : Config k (q + 1)}
    (h : Relation.ReflTransGen (TwoWayStep sense (oneWayToTwoWay A) w)
      (twoWayInitial (oneWayToTwoWay A)) e) :
    e = twoWayInitial (oneWayToTwoWay A) ∨
      ∃ c, Relation.ReflTransGen (Step sense A w) (initial A) c ∧
        e = oneWayLiftConfig c := by
  induction h with
  | refl => exact Or.inl rfl
  | tail _ hs ih =>
      rcases ih with he | ⟨c, hc, he⟩
      · rw [he] at hs
        exact Or.inr ⟨initial A, Relation.ReflTransGen.refl, tw_initial_successor A hs⟩
      · rw [he] at hs
        obtain ⟨d, hd, hde⟩ := tw_lift_successor A hs
        exact Or.inr ⟨d, hc.tail hd, hde⟩

/-- The embedding preserves the accepted language, without any
determinism, halting, data-independence or sensing hypothesis. -/
theorem oneWayToTwoWay_language {α : Type} {k q : ℕ}
    (sense : Bool) (A : Machine α k q) :
    twoWayLanguage sense (oneWayToTwoWay A) = language sense A := by
  classical
  ext w
  change TwoWayAccepts sense (oneWayToTwoWay A) w ↔ Accepts sense A w
  constructor
  · rintro ⟨e, he, hfinal, _⟩
    rcases tw_reach_cases A he with hei | ⟨c, hc, hec⟩
    · rw [hei] at hfinal
      change false = true at hfinal
      cases hfinal
    · rw [hec] at hfinal
      change decide (A.halt c.state = some true) = true at hfinal
      exact ⟨c, hc, of_decide_eq_true hfinal⟩
  · rintro ⟨c, hc, hhalt⟩
    refine ⟨oneWayLiftConfig c, tw_lift_reach A hc, ?_, ?_⟩
    · change decide (A.halt c.state = some true) = true
      exact decide_eq_true hhalt
    · intro e hs
      obtain ⟨d, hd, _⟩ := tw_lift_successor A hs
      have hn := hd.1
      rw [hhalt] at hn
      cases hn

/-- The embedded table remains deterministic. -/
theorem oneWayToTwoWay_deterministic {α : Type} {k q : ℕ}
    (A : Machine α k q) (hA : Deterministic A) :
    TwoWayDeterministic (oneWayToTwoWay A) := by
  classical
  intro s v a b ha hb
  have ha' := ((twoWay_mem_legalActions (oneWayToTwoWay A) s v a).1 ha).1
  have hb' := ((twoWay_mem_legalActions (oneWayToTwoWay A) s v b).1 hb).1
  rcases Fin.eq_zero_or_eq_succ s with rfl | ⟨p, rfl⟩
  · change a ∈ ({(A.start.succ, fun _ : Fin k => TwoWayDir.right)} :
      Finset (TwoWayAction (q + 1) k)) at ha'
    change b ∈ ({(A.start.succ, fun _ : Fin k => TwoWayDir.right)} :
      Finset (TwoWayAction (q + 1) k)) at hb'
    exact (Finset.mem_singleton.mp ha').trans (Finset.mem_singleton.mp hb').symm
  · obtain ⟨_, u, hu, hua⟩ := (tw_liftTable_mem A p v a).1 ha'
    obtain ⟨_, z, hz, hzb⟩ := (tw_liftTable_mem A p v b).1 hb'
    exact hua.symm.trans ((congrArg tw_liftAction (hA p (tw_eraseView v) u z hu hz)).trans hzb)

private theorem tw_oneWay_padded_bound {α : Type} {k q : ℕ}
    {sense : Bool} (A : Machine α k q) (w : List α) (t : ℕ) (c : Config k q)
    (hc : PaddedReach sense A w t c) : ∀ i, c.pos i ≤ w.length := by
  induction t generalizing c with
  | zero =>
      change c = initial A at hc
      subst c
      exact fun _ => Nat.zero_le _
  | succ t ih =>
      obtain ⟨d, hd, hs⟩ := hc
      rcases hs with hs | ⟨he, _⟩
      · obtain ⟨_, _, _, _, _, hb⟩ := hs
        exact hb
      · subst c
        exact ih d hd

/-- After the common extra step, every padded embedded configuration
is the shifted configuration of an old padded run at the preceding
time. The deadlock case uses the one-step simulation. -/
theorem oneWayToTwoWay_padded_succ {α : Type} {k q : ℕ}
    (sense : Bool) (A : Machine α k q) (w : List α) (t : ℕ)
    (e : Config k (q + 1))
    (he : TwoWayPaddedReach sense (oneWayToTwoWay A) w (t + 1) e) :
    ∃ c, PaddedReach sense A w t c ∧ e = oneWayLiftConfig c := by
  induction t generalizing e with
  | zero =>
      obtain ⟨d, hd, hs⟩ := he
      change d = twoWayInitial (oneWayToTwoWay A) at hd
      subst d
      rcases hs with hs | ⟨_, hdead⟩
      · exact ⟨initial A, rfl, tw_initial_successor A hs⟩
      · exact (hdead _ (oneWayToTwoWay_initial_step sense A w)).elim
  | succ t ih =>
      obtain ⟨d, hd, hs⟩ := he
      obtain ⟨c, hc, hdc⟩ := ih d hd
      subst d
      rcases hs with hs | ⟨hee, hdead⟩
      · obtain ⟨c', hc', he'⟩ := tw_lift_successor A hs
        exact ⟨c', ⟨c, hc, Or.inl hc'⟩, he'⟩
      · have hdold : ∀ d, ¬ Step sense A w c d := by
          intro d hd
          exact hdead _ (tw_lift_step A (tw_oneWay_padded_bound A w t c hc) hd)
        exact ⟨c, ⟨c, hc, Or.inr ⟨rfl, hdold⟩⟩, hee⟩

/-- Full positional independence is preserved by the embedding:
the common time-zero vector is zero, then the old schedule shifted
by one in space and one in time applies forever. -/
theorem oneWayToTwoWay_dataIndependent {α : Type} {k q : ℕ}
    (sense : Bool) (A : Machine α k q) (hA : DataIndependent sense A) :
    TwoWayDataIndependent sense (oneWayToTwoWay A) := by
  obtain ⟨f, hf⟩ := hA
  refine ⟨fun n t i => match t with
    | 0 => 0
    | t + 1 => f n t i + 1, ?_⟩
  intro w t e he i
  cases t with
  | zero =>
      change e = twoWayInitial (oneWayToTwoWay A) at he
      subst e
      rfl
  | succ t =>
      obtain ⟨c, hc, hce⟩ := oneWayToTwoWay_padded_succ sense A w t e he
      subst e
      exact congrArg (fun p : ℕ => p + 1) (hf w t c hc i)

/-- Embedding at the same head count in the full-trajectory classes. -/
theorem oneWay_rdi_subset_twoWay (α : Type) (k : ℕ) (sense : Bool) :
    RDi α k sense ⊆ RDiTwoWay α k sense := by
  intro L h
  obtain ⟨q, A, hdet, hdi, hL⟩ := h
  exact ⟨q + 1, oneWayToTwoWay A, oneWayToTwoWay_deterministic A hdet,
    oneWayToTwoWay_dataIndependent sense A hdi, (oneWayToTwoWay_language sense A).trans hL⟩

/-- The always-accept or always-reject machine stops immediately
at the left marker. This also handles the empty alphabet. -/
def twoWayConstant (α : Type) (k : ℕ) (answer : Bool) : TwoWayMachine α k 1 where
  start := 0
  final := fun _ => answer
  table := fun _ _ => ∅

private theorem tw_constant_noStep {α : Type} {k : ℕ}
    (sense answer : Bool) (w : List α) (c d : Config k 1) :
    ¬ TwoWayStep sense (twoWayConstant α k answer) w c d := by
  rintro ⟨_, a, ha, _, _, _⟩
  change a ∈ (∅ : Finset (TwoWayAction 1 k)) at ha
  simp at ha

theorem twoWayConstant_language (α : Type) (k : ℕ) (sense answer : Bool) :
    twoWayLanguage sense (twoWayConstant α k answer) =
      {_w : List α | answer = true} := by
  ext w
  change TwoWayAccepts sense (twoWayConstant α k answer) w ↔ answer = true
  constructor
  · rintro ⟨_, _, hc, _⟩
    exact hc
  · intro ha
    exact ⟨twoWayInitial (twoWayConstant α k answer), Relation.ReflTransGen.refl, ha,
      tw_constant_noStep sense answer w _⟩

theorem twoWayConstant_deterministic (α : Type) (k : ℕ) (answer : Bool) :
    TwoWayDeterministic (twoWayConstant α k answer) := by
  intro s v a b ha _
  have ha' := ((twoWay_mem_legalActions (twoWayConstant α k answer) s v a).1 ha).1
  change a ∈ (∅ : Finset (TwoWayAction 1 k)) at ha'
  simp at ha'

theorem twoWayConstant_uniformDuration (α : Type) (k : ℕ) (sense answer : Bool) :
    TwoWayUniformDuration sense (twoWayConstant α k answer) := by
  refine ⟨⟨fun _ _ _ => 0, ?_⟩, ?_⟩
  · intro w t c hc
    induction t generalizing c with
    | zero =>
        change c = twoWayInitial (twoWayConstant α k answer) at hc
        subst c
        exact fun _ => rfl
    | succ t ih =>
        obtain ⟨d, hd, hs⟩ := hc
        rcases hs with hs | ⟨he, _⟩
        · exact (tw_constant_noStep sense answer w d c hs).elim
        · subst c
          exact ih d hd
  · intro w v _ _ c d _ _
    exact ⟨fun _ => tw_constant_noStep sense answer v d,
      fun _ => tw_constant_noStep sense answer w c⟩

/-- A nonempty example of the two-way data-independent class. -/
theorem twoWay_univ_mem_rdi (α : Type) (k : ℕ) (sense : Bool) :
    (Set.univ : Set (List α)) ∈ RDiTwoWay α k sense := by
  refine ⟨1, twoWayConstant α k true, twoWayConstant_deterministic α k true,
    (twoWayConstant_uniformDuration α k sense true).1, ?_⟩
  rw [twoWayConstant_language]
  ext w
  simp

end Agafonov.MultiheadLanguage

#print axioms Agafonov.MultiheadLanguage.twoWayLetter_left
#print axioms Agafonov.MultiheadLanguage.twoWayLetter_right
#print axioms Agafonov.MultiheadLanguage.twoWay_mem_legalActions
#print axioms Agafonov.MultiheadLanguage.twoWay_no_left_at_zero
#print axioms Agafonov.MultiheadLanguage.twoWayStep_iff_legal
#print axioms Agafonov.MultiheadLanguage.twoWayStep_deterministic
#print axioms Agafonov.MultiheadLanguage.twoWayPaddedReach_exists
#print axioms Agafonov.MultiheadLanguage.twoWayReachAt_padded
#print axioms Agafonov.MultiheadLanguage.twoWayDataIndependent_prefix
#print axioms Agafonov.MultiheadLanguage.oneWayToTwoWay_initial_step
#print axioms Agafonov.MultiheadLanguage.oneWayToTwoWay_language
#print axioms Agafonov.MultiheadLanguage.oneWayToTwoWay_deterministic
#print axioms Agafonov.MultiheadLanguage.oneWayToTwoWay_padded_succ
#print axioms Agafonov.MultiheadLanguage.oneWayToTwoWay_dataIndependent
#print axioms Agafonov.MultiheadLanguage.oneWay_rdi_subset_twoWay
#print axioms Agafonov.MultiheadLanguage.twoWayConstant_language
#print axioms Agafonov.MultiheadLanguage.twoWayConstant_deterministic
#print axioms Agafonov.MultiheadLanguage.twoWayConstant_uniformDuration
#print axioms Agafonov.MultiheadLanguage.twoWay_univ_mem_rdi
