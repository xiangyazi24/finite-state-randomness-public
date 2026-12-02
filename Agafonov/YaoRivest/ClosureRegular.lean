import Agafonov.YaoRivest.Consequences
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Finset.Filter
import Mathlib.Data.Finset.Basic

/-!
# Finite union and regular intersection

Yao and Rivest, *k+1 heads are better than k*, JACM 25 (1978),
339–340, consequence C1. All constructions keep the same heads and
the same sensing flag. The regular product drains an existing head
after source acceptance; the nondeterministic union chooses its
branch by one stationary transition.
-/

namespace Agafonov.MultiheadLanguage

noncomputable section

variable {α S : Type} {k q : ℕ}

/-- C1: finite-state control before enumeration of the states by Fin.
The action predicate sees only the ordinary finite local view. -/
structure C1Control (α S : Type) (k : ℕ) where
  start : S
  halt : S → Option Bool
  action : S → View α k → S → (Fin k → Bool) → Prop

abbrev C1Configuration (S : Type) (k : ℕ) := S × (Fin k → ℕ)

/-- C1: the usual observation, independent of the control state. -/
def c1View (sense : Bool) (w : List α) (p : Fin k → ℕ) : View α k :=
  observe sense w (⟨0, p⟩ : Config k 1)

def c1Start (P : C1Control α S k) : C1Configuration S k :=
  (P.start, fun _ => 0)

def C1Step (P : C1Control α S k) (sense : Bool) (w : List α)
    (c d : C1Configuration S k) : Prop :=
  P.halt c.1 = none ∧
    ∃ m : Fin k → Bool, P.action c.1 (c1View sense w c.2) d.1 m ∧
      (∀ i, d.2 i = c.2 i + (m i).toNat) ∧ ∀ i, d.2 i ≤ w.length

abbrev C1Reach (P : C1Control α S k) (sense : Bool) (w : List α) :=
  Relation.ReflTransGen (C1Step P sense w)

def C1Accepts (P : C1Control α S k) (sense : Bool) (w : List α) : Prop :=
  ∃ c, C1Reach P sense w (c1Start P) c ∧ P.halt c.1 = some true

/-- C1: enumerate the finite state set and filter the finite action set.
Classical choice here defines finite tables, not word-dependent oracles. -/
def c1Machine [Fintype S] (P : C1Control α S k) :
    Machine α k (Fintype.card S) := by
  classical
  exact {
    start := Fintype.equivFin S P.start
    halt := fun i => P.halt ((Fintype.equivFin S).symm i)
    delta := fun i v => Finset.univ.filter (fun a =>
      P.action ((Fintype.equivFin S).symm i) v ((Fintype.equivFin S).symm a.1) a.2) }

def c1Pack [Fintype S] (c : C1Configuration S k) :
    Config k (Fintype.card S) :=
  ⟨Fintype.equivFin S c.1, c.2⟩

def c1Unpack [Fintype S] (c : Config k (Fintype.card S)) :
    C1Configuration S k :=
  ((Fintype.equivFin S).symm c.state, c.pos)

private theorem c1_pack_unpack [Fintype S] (c : Config k (Fintype.card S)) :
    c1Pack (c1Unpack c) = c := by
  cases c
  simp [c1Pack, c1Unpack]

private theorem c1_unpack_pack [Fintype S] (c : C1Configuration S k) :
    c1Unpack (c1Pack c) = c := by
  cases c
  simp [c1Pack, c1Unpack]

private theorem c1_table [Fintype S] (P : C1Control α S k)
    (s : S) (v : View α k) (a : Action (Fintype.card S) k) :
    a ∈ (c1Machine P).delta (Fintype.equivFin S s) v ↔
      P.action s v ((Fintype.equivFin S).symm a.1) a.2 := by
  classical
  simp only [c1Machine, Finset.mem_filter, Finset.mem_univ, true_and,
    Equiv.symm_apply_apply]

private theorem c1_halt [Fintype S] (P : C1Control α S k)
    (c : C1Configuration S k) :
    (c1Machine P).halt (c1Pack c).state = P.halt c.1 := by
  change P.halt ((Fintype.equivFin S).symm (Fintype.equivFin S c.1)) = _
  rw [Equiv.symm_apply_apply]

/-- C1: the enumerated machine realizes exactly the specified steps. -/
theorem c1_step_iff [Fintype S] (P : C1Control α S k)
    (sense : Bool) (w : List α) (c d : C1Configuration S k) :
    Step sense (c1Machine P) w (c1Pack c) (c1Pack d) ↔ C1Step P sense w c d := by
  constructor
  · rintro ⟨hh, a, ha, hs, hm, hb⟩
    have ht := (c1_table P c.1 (c1View sense w c.2) a).mp ha
    have he : (Fintype.equivFin S).symm a.1 = d.1 := by
      change Fintype.equivFin S d.1 = a.1 at hs
      rw [← hs, Equiv.symm_apply_apply]
    rw [he] at ht
    exact ⟨(c1_halt P c).symm.trans hh, a.2, ht, hm, hb⟩
  · rintro ⟨hh, m, ha, hm, hb⟩
    refine ⟨(c1_halt P c).trans hh, (Fintype.equivFin S d.1, m), ?_, rfl, hm, hb⟩
    apply (c1_table P c.1 (c1View sense w c.2) _).mpr
    change P.action c.1 (c1View sense w c.2)
      ((Fintype.equivFin S).symm (Fintype.equivFin S d.1)) m
    rw [Equiv.symm_apply_apply]
    exact ha

/-- C1: state enumeration preserves arbitrary finite computations. -/
theorem c1_reach_iff [Fintype S] (P : C1Control α S k)
    (sense : Bool) (w : List α) (c d : C1Configuration S k) :
    Relation.ReflTransGen (Step sense (c1Machine P) w) (c1Pack c) (c1Pack d) ↔
      C1Reach P sense w c d := by
  constructor
  · intro h
    have aux : ∀ {a b : Config k (Fintype.card S)},
        Relation.ReflTransGen (Step sense (c1Machine P) w) a b →
          C1Reach P sense w (c1Unpack a) (c1Unpack b) := by
      intro a b hr
      induction hr with
      | refl => exact Relation.ReflTransGen.refl
      | tail _ hs ih =>
          apply ih.tail
          apply (c1_step_iff P sense w _ _).mp
          simpa only [c1_pack_unpack] using hs
    have he := aux h
    simpa only [c1_unpack_pack] using he
  · intro h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hs ih => exact ih.tail ((c1_step_iff P sense w _ _).mpr hs)

/-- C1: state enumeration preserves the accepting computation semantics. -/
theorem c1_accepts_iff [Fintype S] (P : C1Control α S k)
    (sense : Bool) (w : List α) :
    Accepts sense (c1Machine P) w ↔ C1Accepts P sense w := by
  constructor
  · rintro ⟨c, hc, hh⟩
    let d := c1Unpack c
    have he : c1Pack d = c := c1_pack_unpack c
    refine ⟨d, (c1_reach_iff P sense w _ _).mp ?_, ?_⟩
    · rw [he]
      exact hc
    · have ht := c1_halt P d
      rw [he, hh] at ht
      exact ht.symm
  · rintro ⟨c, hc, hh⟩
    exact ⟨c1Pack c, (c1_reach_iff P sense w _ _).mpr hc,
      (c1_halt P c).trans hh⟩

/-- C1: uniqueness of the local action implies the frozen raw-table
determinism predicate, including on views that cannot occur. -/
theorem c1_deterministic [Fintype S] (P : C1Control α S k)
    (hP : ∀ s v t u m n, P.action s v t m → P.action s v u n →
      t = u ∧ m = n) : Deterministic (c1Machine P) := by
  intro i v a b ha hb
  let s := (Fintype.equivFin S).symm i
  have he : Fintype.equivFin S s = i := Equiv.apply_symm_apply _ _
  have ha' := (c1_table P s v a).mp (by rwa [he])
  have hb' := (c1_table P s v b).mp (by rwa [he])
  obtain ⟨ht, hm⟩ := hP s v _ _ _ _ ha' hb'
  exact Prod.ext ((Fintype.equivFin S).symm.injective ht) hm

def c1Stay (k : ℕ) : Fin k → Bool := fun _ => false

def c1MoveHead (j : Fin k) : Fin k → Bool := fun i => decide (i = j)

def c1Moved (p : Fin k → ℕ) (m : Fin k → Bool) : Fin k → ℕ :=
  fun i => p i + (m i).toNat

theorem c1_stay_pos {p r : Fin k → ℕ}
    (hm : ∀ i, r i = p i + (c1Stay k i).toNat) : r = p :=
  funext hm

/-! ### Nondeterministic finite union -/

abbrev C1UnionState {m : ℕ} (sizes : Fin m → ℕ) :=
  Option (Σ i : Fin m, Fin (sizes i))

inductive C1UnionAction {m : ℕ} {sizes : Fin m → ℕ}
    (A : (i : Fin m) → Machine α k (sizes i)) (v : View α k) :
    C1UnionState sizes → C1UnionState sizes → (Fin k → Bool) → Prop
  | choose (i : Fin m) :
      C1UnionAction A v none (some ⟨i, (A i).start⟩) (c1Stay k)
  | run (i : Fin m) (s : Fin (sizes i)) (a : Action (sizes i) k)
      (ha : a ∈ (A i).delta s v) :
      C1UnionAction A v (some ⟨i, s⟩) (some ⟨i, a.1⟩) a.2

def c1UnionControl {m : ℕ} {sizes : Fin m → ℕ}
    (A : (i : Fin m) → Machine α k (sizes i)) :
    C1Control α (C1UnionState sizes) k where
  start := none
  halt
    | none => none
    | some ⟨i, s⟩ => (A i).halt s
  action := fun s v t d => C1UnionAction A v s t d

private def c1UnionInvariant {m : ℕ} {sizes : Fin m → ℕ}
    (A : (i : Fin m) → Machine α k (sizes i))
    (sense : Bool) (w : List α) (c : C1Configuration (C1UnionState sizes) k) : Prop :=
  match c.1 with
  | none => c.2 = fun _ => 0
  | some ⟨i, s⟩ =>
      Relation.ReflTransGen (Step sense (A i) w) (initial (A i)) ⟨s, c.2⟩

private theorem c1_union_invariant_step {m : ℕ} {sizes : Fin m → ℕ}
    (A : (i : Fin m) → Machine α k (sizes i)) (sense : Bool) (w : List α)
    {c d : C1Configuration (C1UnionState sizes) k}
    (hi : c1UnionInvariant A sense w c)
    (hs : C1Step (c1UnionControl A) sense w c d) :
    c1UnionInvariant A sense w d := by
  rcases c with ⟨s, p⟩
  rcases d with ⟨t, r⟩
  obtain ⟨hh, mv, ha, hm, hb⟩ := hs
  change C1UnionAction A (c1View sense w p) s t mv at ha
  cases ha with
  | choose i =>
      change p = (fun _ => 0) at hi
      have he : r = (fun _ => 0) := (c1_stay_pos hm).trans hi
      change Relation.ReflTransGen (Step sense (A i) w) (initial (A i))
        ⟨(A i).start, r⟩
      subst r
      exact Relation.ReflTransGen.refl
  | run i s a ha =>
      change (A i).halt s = none at hh
      change Relation.ReflTransGen (Step sense (A i) w) (initial (A i)) ⟨s, p⟩ at hi
      change Relation.ReflTransGen (Step sense (A i) w) (initial (A i)) ⟨a.1, r⟩
      exact hi.tail ⟨hh, a, ha, rfl, hm, hb⟩

private theorem c1_union_lift {m : ℕ} {sizes : Fin m → ℕ}
    (A : (i : Fin m) → Machine α k (sizes i)) (sense : Bool) (w : List α)
    (i : Fin m) {c : Config k (sizes i)}
    (hc : Relation.ReflTransGen (Step sense (A i) w) (initial (A i)) c) :
    C1Reach (c1UnionControl A) sense w (c1Start (c1UnionControl A))
      (some ⟨i, c.state⟩, c.pos) := by
  induction hc with
  | refl =>
      apply Relation.ReflTransGen.single
      exact ⟨rfl, c1Stay k, C1UnionAction.choose i, fun _ => rfl,
        fun _ => Nat.zero_le _⟩
  | @tail c d _ hs ih =>
      obtain ⟨hh, a, ha, he, hm, hb⟩ := hs
      apply ih.tail
      refine ⟨hh, a.2, ?_, hm, hb⟩
      change C1UnionAction A (c1View sense w c.pos)
        (some ⟨i, c.state⟩) (some ⟨i, d.state⟩) a.2
      rw [he]
      exact C1UnionAction.run i c.state a ha

/-- C1: the initial branch choice recognizes precisely the union,
including the empty union when no branch is available. -/
theorem c1_union_accepts {m : ℕ} {sizes : Fin m → ℕ}
    (A : (i : Fin m) → Machine α k (sizes i)) (sense : Bool) (w : List α) :
    C1Accepts (c1UnionControl A) sense w ↔ ∃ i, Accepts sense (A i) w := by
  constructor
  · rintro ⟨c, hc, hh⟩
    have hi : c1UnionInvariant A sense w c := by
      clear hh
      induction hc with
      | refl => rfl
      | tail _ hs ih => exact c1_union_invariant_step A sense w ih hs
    rcases c with ⟨s, p⟩
    cases s with
    | none => cases hh
    | some z =>
        rcases z with ⟨i, s⟩
        exact ⟨i, ⟨s, p⟩, hi, hh⟩
  · rintro ⟨i, c, hc, hh⟩
    exact ⟨(some ⟨i, c.state⟩, c.pos), c1_union_lift A sense w i hc, hh⟩

/-- C1, finite nondeterministic union of k-head languages. -/
theorem c1UnionStatement_holds : c1UnionStatement := by
  classical
  intro α _inst k _hk sense m L hL
  let sizes (i : Fin m) : ℕ := Classical.choose (hL i)
  let A (i : Fin m) : Machine α k (sizes i) :=
    Classical.choose (Classical.choose_spec (hL i))
  have hA (i : Fin m) : language sense (A i) = L i :=
    Classical.choose_spec (Classical.choose_spec (hL i))
  let P := c1UnionControl A
  refine ⟨Fintype.card (C1UnionState sizes), c1Machine P, ?_⟩
  ext w
  change Accepts sense (c1Machine P) w ↔ ∃ i, w ∈ L i
  rw [c1_accepts_iff P sense w]
  change C1Accepts (c1UnionControl A) sense w ↔ _
  rw [c1_union_accepts A sense w]
  constructor
  · rintro ⟨i, hi⟩
    refine ⟨i, ?_⟩
    rw [← hA i]
    exact hi
  · rintro ⟨i, hi⟩
    refine ⟨i, ?_⟩
    change w ∈ language sense (A i)
    rw [hA i]
    exact hi

/-! ### Product with an ordinary DFA -/

variable {σ : Type}

/-- C1: advance the regular state only when the chosen head consumes
a letter. A move past the endmarker will be excluded by C1Step. -/
def c1DfaUpdate (D : DFA α σ) (j : Fin k) (r : σ)
    (v : View α k) (m : Fin k → Bool) : σ :=
  if m j then
    match v.letters j with
    | none => r
    | some a => D.step r a
  else r

def c1DfaAccept (D : DFA α σ) (r : σ) : Bool := by
  classical
  exact decide (r ∈ D.accept)

private theorem c1_dfa_accept_iff (D : DFA α σ) (r : σ) :
    c1DfaAccept D r = true ↔ r ∈ D.accept := by
  classical
  exact decide_eq_true_iff

private theorem c1_eval_advance (D : DFA α σ) (w : List α) (p : ℕ) (a : α)
    (ha : w[p]? = some a) :
    D.step (D.eval (w.take p)) a = D.eval (w.take (p + 1)) := by
  rw [List.take_add_one, ha]
  exact (D.eval_append_singleton (w.take p) a).symm

private theorem c1_update_eval (D : DFA α σ) (j : Fin k) (sense : Bool)
    (w : List α) (p r : Fin k → ℕ) (m : Fin k → Bool)
    (hm : ∀ i, r i = p i + (m i).toNat) (hb : ∀ i, r i ≤ w.length) :
    c1DfaUpdate D j (D.eval (w.take (p j))) (c1View sense w p) m =
      D.eval (w.take (r j)) := by
  cases he : m j with
  | false =>
      have hp := hm j
      rw [he] at hp
      change r j = p j at hp
      rw [hp]
      simp [c1DfaUpdate, he]
  | true =>
      have hp := hm j
      rw [he] at hp
      change r j = p j + 1 at hp
      have hr := hb j
      cases ha : w[p j]? with
      | none =>
          have hn := List.getElem?_eq_none_iff.mp ha
          omega
      | some a =>
          rw [hp]
          unfold c1DfaUpdate
          rw [he]
          change (match w[p j]? with
            | none => D.eval (w.take (p j))
            | some b => D.step (D.eval (w.take (p j))) b) = _
          rw [ha]
          exact c1_eval_advance D w (p j) a ha

abbrev C1RegularState (q : ℕ) (σ : Type) :=
  (Fin q × σ) ⊕ (σ ⊕ Bool)

inductive C1RegularAction (A : Machine α k q) (D : DFA α σ)
    (j : Fin k) (v : View α k) :
    C1RegularState q σ → C1RegularState q σ → (Fin k → Bool) → Prop
  | run (s : Fin q) (r : σ) (a : Action q k) (hh : A.halt s = none)
      (ha : a ∈ A.delta s v) :
      C1RegularAction A D j v (.inl (s, r))
        (.inl (a.1, c1DfaUpdate D j r v a.2)) a.2
  | enter (s : Fin q) (r : σ) (hh : A.halt s = some true) :
      C1RegularAction A D j v (.inl (s, r)) (.inr (.inl r)) (c1Stay k)
  | read (r : σ) (a : α) (ha : v.letters j = some a) :
      C1RegularAction A D j v (.inr (.inl r)) (.inr (.inl (D.step r a))) (c1MoveHead j)
  | stop (r : σ) (ha : v.letters j = none) :
      C1RegularAction A D j v (.inr (.inl r))
        (.inr (.inr (c1DfaAccept D r))) (c1Stay k)

/-- C1: simulation, drain, and the Boolean terminal outcome. -/
def c1RegularControl (A : Machine α k q) (D : DFA α σ) (j : Fin k) :
    C1Control α (C1RegularState q σ) k where
  start := .inl (A.start, D.start)
  halt
    | .inl _ => none
    | .inr (.inl _) => none
    | .inr (.inr b) => some b
  action := fun s v t m => C1RegularAction A D j v s t m

private theorem c1_regular_action_unique (A : Machine α k q) (hA : Deterministic A)
    (D : DFA α σ) (j : Fin k) (v : View α k)
    {s t u : C1RegularState q σ} {m n : Fin k → Bool}
    (ha : C1RegularAction A D j v s t m) (hb : C1RegularAction A D j v s u n) :
    t = u ∧ m = n := by
  cases ha <;> cases hb
  case run.run =>
    rename_i s z a hhalt hmem b hhalt' hmem'
    have he : a = b := hA s v a b hmem hmem'
    subst b
    exact ⟨rfl, rfl⟩
  case read.read =>
    rename_i z a hread b hread'
    have he : a = b := Option.some.inj (hread.symm.trans hread')
    subst b
    exact ⟨rfl, rfl⟩
  all_goals simp_all

/-- C1: the regular product preserves raw-table determinism. -/
theorem c1_regular_deterministic [Fintype σ] (A : Machine α k q)
    (hA : Deterministic A) (D : DFA α σ) (j : Fin k) :
    Deterministic (c1Machine (c1RegularControl A D j)) :=
  c1_deterministic _ (fun _ v _ _ _ _ ha hb => c1_regular_action_unique A hA D j v ha hb)

private def c1RegularInvariant (A : Machine α k q) (D : DFA α σ) (j : Fin k)
    (sense : Bool) (w : List α) (c : C1Configuration (C1RegularState q σ) k) : Prop :=
  match c.1 with
  | .inl (s, r) =>
      Relation.ReflTransGen (Step sense A w) (initial A) ⟨s, c.2⟩ ∧
        r = D.eval (w.take (c.2 j))
  | .inr (.inl r) => Accepts sense A w ∧ r = D.eval (w.take (c.2 j))
  | .inr (.inr b) => Accepts sense A w ∧ (b = true → w ∈ D.accepts)

private theorem c1_regular_invariant_step (A : Machine α k q) (D : DFA α σ)
    (j : Fin k) (sense : Bool) (w : List α)
    {c d : C1Configuration (C1RegularState q σ) k}
    (hi : c1RegularInvariant A D j sense w c)
    (hs : C1Step (c1RegularControl A D j) sense w c d) :
    c1RegularInvariant A D j sense w d := by
  rcases c with ⟨s, p⟩
  rcases d with ⟨t, r⟩
  obtain ⟨_, m, ha, hm, hb⟩ := hs
  change C1RegularAction A D j (c1View sense w p) s t m at ha
  cases ha with
  | run s z a hh ha =>
      change Relation.ReflTransGen (Step sense A w) (initial A) ⟨s, p⟩ ∧
        z = D.eval (w.take (p j)) at hi
      change Relation.ReflTransGen (Step sense A w) (initial A) ⟨a.1, r⟩ ∧
        c1DfaUpdate D j z (c1View sense w p) a.2 = D.eval (w.take (r j))
      refine ⟨hi.1.tail ⟨hh, a, ha, rfl, hm, hb⟩, ?_⟩
      rw [hi.2]
      exact c1_update_eval D j sense w p r a.2 hm hb
  | enter s z hh =>
      change Relation.ReflTransGen (Step sense A w) (initial A) ⟨s, p⟩ ∧
        z = D.eval (w.take (p j)) at hi
      change Accepts sense A w ∧ z = D.eval (w.take (r j))
      have he : r = p := c1_stay_pos hm
      rw [he]
      exact ⟨⟨⟨s, p⟩, hi.1, hh⟩, hi.2⟩
  | read z a ha =>
      change Accepts sense A w ∧ z = D.eval (w.take (p j)) at hi
      change Accepts sense A w ∧ D.step z a = D.eval (w.take (r j))
      change w[p j]? = some a at ha
      have hp : r j = p j + 1 := by
        have he := hm j
        simpa [c1MoveHead] using he
      rw [hi.2, hp]
      exact ⟨hi.1, c1_eval_advance D w (p j) a ha⟩
  | stop z ha =>
      change Accepts sense A w ∧ z = D.eval (w.take (p j)) at hi
      change Accepts sense A w ∧ (c1DfaAccept D z = true → w ∈ D.accepts)
      change w[p j]? = none at ha
      have hp := List.getElem?_eq_none_iff.mp ha
      refine ⟨hi.1, fun h => ?_⟩
      have hz := hi.2
      rw [List.take_of_length_le hp] at hz
      rw [hz] at h
      exact (D.mem_accepts).mpr ((c1_dfa_accept_iff D _).mp h)

private def c1RegularRun (D : DFA α σ) (j : Fin k) (w : List α)
    (c : Config k q) : C1Configuration (C1RegularState q σ) k :=
  (.inl (c.state, D.eval (w.take (c.pos j))), c.pos)

private theorem c1_regular_lift (A : Machine α k q) (D : DFA α σ)
    (j : Fin k) (sense : Bool) (w : List α) {c : Config k q}
    (hc : Relation.ReflTransGen (Step sense A w) (initial A) c) :
    C1Reach (c1RegularControl A D j) sense w (c1Start (c1RegularControl A D j))
      (c1RegularRun D j w c) := by
  induction hc with
  | refl => exact Relation.ReflTransGen.refl
  | @tail c d _ hs ih =>
      obtain ⟨hh, a, ha, he, hm, hb⟩ := hs
      apply ih.tail
      refine ⟨rfl, a.2, ?_, hm, hb⟩
      change C1RegularAction A D j (c1View sense w c.pos)
        (.inl (c.state, D.eval (w.take (c.pos j))))
        (.inl (d.state, D.eval (w.take (d.pos j)))) a.2
      have hD := c1_update_eval D j sense w c.pos d.pos a.2 hm hb
      rw [he, ← hD]
      exact C1RegularAction.run c.state _ a hh ha

private theorem c1_reach_bound (A : Machine α k q) (sense : Bool) (w : List α)
    {c : Config k q} (hc : Relation.ReflTransGen (Step sense A w) (initial A) c) :
    ∀ i, c.pos i ≤ w.length := by
  cases hc with
  | refl => exact fun _ => Nat.zero_le _
  | tail _ hs =>
      obtain ⟨_, _, _, _, _, hb⟩ := hs
      exact hb

private theorem c1_drain (A : Machine α k q) (D : DFA α σ) (j : Fin k)
    (sense : Bool) (w : List α) (p : Fin k → ℕ) (hp : ∀ i, p i ≤ w.length) :
    ∃ r, C1Reach (c1RegularControl A D j) sense w
      (.inr (.inl (D.eval (w.take (p j)))), p)
      (.inr (.inr (c1DfaAccept D (D.eval w))), r) := by
  generalize hn : w.length - p j = n
  induction n generalizing p with
  | zero =>
      have hj : w.length ≤ p j := by omega
      have ha : w[p j]? = none := List.getElem?_eq_none_iff.mpr hj
      rw [List.take_of_length_le hj]
      refine ⟨p, Relation.ReflTransGen.single ?_⟩
      exact ⟨rfl, c1Stay k, C1RegularAction.stop (D.eval w) ha, fun _ => rfl, hp⟩
  | succ n ih =>
      have hj : p j < w.length := by omega
      cases ha : w[p j]? with
      | none =>
          have hnone := List.getElem?_eq_none_iff.mp ha
          omega
      | some a =>
          let r := c1Moved p (c1MoveHead j)
          have hrj : r j = p j + 1 := by
            simp [r, c1Moved, c1MoveHead]
          have hr : ∀ i, r i ≤ w.length := by
            intro i
            by_cases he : i = j
            · subst i
              rw [hrj]
              omega
            · have hh : r i = p i := by simp [r, c1Moved, c1MoveHead, he]
              rw [hh]
              exact hp i
          have hd : D.step (D.eval (w.take (p j))) a = D.eval (w.take (r j)) := by
            rw [hrj]
            exact c1_eval_advance D w (p j) a ha
          have hs : C1Step (c1RegularControl A D j) sense w
              (.inr (.inl (D.eval (w.take (p j)))), p)
              (.inr (.inl (D.eval (w.take (r j)))), r) := by
            refine ⟨rfl, c1MoveHead j, ?_, fun _ => rfl, hr⟩
            change C1RegularAction A D j (c1View sense w p)
              (.inr (.inl (D.eval (w.take (p j)))))
              (.inr (.inl (D.eval (w.take (r j))))) (c1MoveHead j)
            rw [← hd]
            exact C1RegularAction.read _ a ha
          have hn' : w.length - r j = n := by rw [hrj]; omega
          obtain ⟨z, hz⟩ := ih r hr hn'
          exact ⟨z, Relation.ReflTransGen.head hs hz⟩

/-- C1: the product accepts exactly the intersection. The forward
invariant covers every nondeterministic computation; the reverse
direction lifts an accepting source computation and drains the head. -/
theorem c1_regular_accepts (A : Machine α k q) (D : DFA α σ)
    (j : Fin k) (sense : Bool) (w : List α) :
    C1Accepts (c1RegularControl A D j) sense w ↔
      Accepts sense A w ∧ w ∈ D.accepts := by
  constructor
  · rintro ⟨c, hc, hh⟩
    have hi : c1RegularInvariant A D j sense w c := by
      clear hh
      induction hc with
      | refl => exact ⟨Relation.ReflTransGen.refl, rfl⟩
      | tail _ hs ih => exact c1_regular_invariant_step A D j sense w ih hs
    rcases c with ⟨s, p⟩
    cases s with
    | inl s => cases hh
    | inr z =>
        cases z with
        | inl r => cases hh
        | inr b =>
            change some b = some true at hh
            exact ⟨hi.1, hi.2 (Option.some.inj hh)⟩
  · rintro ⟨⟨c, hc, hh⟩, hD⟩
    have hp := c1_reach_bound A sense w hc
    have hrun := c1_regular_lift A D j sense w hc
    have hs : C1Step (c1RegularControl A D j) sense w (c1RegularRun D j w c)
        (.inr (.inl (D.eval (w.take (c.pos j)))), c.pos) :=
      ⟨rfl, c1Stay k, C1RegularAction.enter c.state _ hh, fun _ => rfl, hp⟩
    obtain ⟨r, hr⟩ := c1_drain A D j sense w c.pos hp
    have ha : c1DfaAccept D (D.eval w) = true :=
      (c1_dfa_accept_iff D _).mpr ((D.mem_accepts).mp hD)
    exact ⟨(.inr (.inr (c1DfaAccept D (D.eval w))), r),
      (hrun.tail hs).trans hr, congrArg some ha⟩

/-- C1, regular intersection for both classes and both sensing flags. -/
theorem c1IntersectionRegularStatement_holds : c1IntersectionRegularStatement := by
  classical
  intro α _inst k hk sense L K hK
  obtain ⟨σ, hσ, D, hD⟩ := hK
  letI : Fintype σ := hσ
  let j : Fin k := ⟨0, by omega⟩
  have product_language (q : ℕ) (A : Machine α k q) (hA : language sense A = L) :
      language sense (c1Machine (c1RegularControl A D j)) = L ∩ K := by
    ext w
    change Accepts sense (c1Machine (c1RegularControl A D j)) w ↔ _
    rw [c1_accepts_iff, c1_regular_accepts]
    change (w ∈ language sense A ∧ w ∈ (D.accepts : Set (List α))) ↔
      (w ∈ L ∧ w ∈ K)
    have hDK : (D.accepts : Set (List α)) = K := hD
    rw [hA, hDK]
    exact Iff.rfl
  constructor
  · rintro ⟨q, A, hA, he⟩
    exact ⟨Fintype.card (C1RegularState q σ), c1Machine (c1RegularControl A D j),
      c1_regular_deterministic A hA D j, product_language q A he⟩
  · rintro ⟨q, A, he⟩
    exact ⟨Fintype.card (C1RegularState q σ), c1Machine (c1RegularControl A D j),
      product_language q A he⟩

end

end Agafonov.MultiheadLanguage

#print axioms Agafonov.MultiheadLanguage.c1_step_iff
#print axioms Agafonov.MultiheadLanguage.c1_reach_iff
#print axioms Agafonov.MultiheadLanguage.c1_accepts_iff
#print axioms Agafonov.MultiheadLanguage.c1_deterministic
#print axioms Agafonov.MultiheadLanguage.c1_stay_pos
#print axioms Agafonov.MultiheadLanguage.c1_union_accepts
#print axioms Agafonov.MultiheadLanguage.c1UnionStatement_holds
#print axioms Agafonov.MultiheadLanguage.c1_regular_deterministic
#print axioms Agafonov.MultiheadLanguage.c1_regular_accepts
#print axioms Agafonov.MultiheadLanguage.c1IntersectionRegularStatement_holds
