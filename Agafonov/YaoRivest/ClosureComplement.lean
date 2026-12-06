module
public import Agafonov.YaoRivest.ClosureRegular
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
@[expose] public section

/-!
# Complement of deterministic one-way multi-head languages

Yao and Rivest, *k+1 heads are better than k*, JACM 25 (1978),
pp. 339–340, consequence C1.

Saturate the stationary part of the finite control separately for
each local view. The resulting transition either decides the
complement or advances at least one head. The saturation depends
only on the finite local view, not on the input word or on its
length. In particular, a stationary cycle with no accepting exit
is treated as rejection of the source machine.
-/

namespace Agafonov.MultiheadLanguage

open scoped BigOperators

noncomputable section

variable {α : Type} {k q : ℕ}

private abbrev ComplementState (q : ℕ) := Fin q ⊕ Bool

private def complementStationary (A : Machine α k q) (v : View α k)
    (s t : Fin q) : Prop :=
  A.halt s = none ∧ (t, c1Stay k) ∈ A.delta s v

private abbrev ComplementStationaryReach (A : Machine α k q) (v : View α k) :=
  Relation.ReflTransGen (complementStationary A v)

private def complementLocalAccept (A : Machine α k q)
    (v : View α k) (s : Fin q) : Prop :=
  ∃ t, ComplementStationaryReach A v s t ∧ A.halt t = some true

private def complementLegal (v : View α k) (m : Fin k → Bool) : Prop :=
  ∀ i, m i = true → v.letters i ≠ none

private def complementLocalAdvance (A : Machine α k q)
    (v : View α k) (s : Fin q) (a : Action q k) : Prop :=
  ∃ t, ComplementStationaryReach A v s t ∧
    A.halt t = none ∧ a ∈ A.delta t v ∧
    (∃ i, a.2 i = true) ∧ complementLegal v a.2

/-- C1: take the finite stationary closure at the current view.
A reachable accepting halt gives a rejecting outcome. Otherwise
choose an available legal advancing exit, if one exists; when
neither exists the source cannot accept from this view. -/
private def complementChoice (A : Machine α k q)
    (s : Fin q) (v : View α k) :
    ComplementState q × (Fin k → Bool) := by
  classical
  exact if complementLocalAccept A v s then
    (.inr false, c1Stay k)
  else if h : ∃ a, complementLocalAdvance A v s a then
    let a := Classical.choose h
    (.inl a.1, a.2)
  else (.inr true, c1Stay k)

/-- C1: the macro controller retains the original heads and view.
Its two terminal states carry the complementary Boolean outcome. -/
private def complementControl (A : Machine α k q) :
    C1Control α (ComplementState q) k where
  start := .inl A.start
  halt
    | .inl _ => none
    | .inr b => some b
  action := fun s v t m =>
    match s with
    | .inl p => (t, m) = complementChoice A p v
    | .inr _ => False

private theorem complement_deterministic (A : Machine α k q) :
    Deterministic (c1Machine (complementControl A)) := by
  apply c1_deterministic
  intro s v t u m n ha hb
  cases s with
  | inl p =>
      change (t, m) = complementChoice A p v at ha
      change (u, n) = complementChoice A p v at hb
      exact Prod.mk.inj (ha.trans hb.symm)
  | inr b =>
      change False at ha
      exact ha.elim

/-! ### Source computations and stationary closure -/

private abbrev ComplementSourceReach (A : Machine α k q)
    (sense : Bool) (w : List α) :=
  Relation.ReflTransGen (Step sense A w)

private def complementCanAccept (A : Machine α k q)
    (sense : Bool) (w : List α) (c : Config k q) : Prop :=
  ∃ d, ComplementSourceReach A sense w c d ∧ A.halt d.state = some true

private theorem complement_config_ext {c d : Config k q}
    (hs : c.state = d.state) (hp : ∀ i, c.pos i = d.pos i) : c = d := by
  cases c with
  | mk s p =>
      cases d with
      | mk t r =>
          change s = t at hs
          change ∀ i, p i = r i at hp
          have he : p = r := funext hp
          subst t
          subst r
          rfl

private theorem complement_source_step_unique (A : Machine α k q)
    (hA : Deterministic A) (sense : Bool) (w : List α)
    {c d e : Config k q} (hd : Step sense A w c d)
    (he : Step sense A w c e) : d = e := by
  obtain ⟨_, a, ha, hdstate, hdpos, _⟩ := hd
  obtain ⟨_, b, hb, hestate, hepos, _⟩ := he
  have hab := hA c.state (observe sense w c) a b ha hb
  subst b
  exact complement_config_ext (hdstate.trans hestate.symm)
    (fun i => (hdpos i).trans (hepos i).symm)

/-- An actual step of a deterministic machine preserves the
possibility of reaching acceptance, in both directions. -/
private theorem complement_can_step (A : Machine α k q)
    (hA : Deterministic A) (sense : Bool) (w : List α)
    {c d : Config k q} (hs : Step sense A w c d) :
    complementCanAccept A sense w c ↔ complementCanAccept A sense w d := by
  constructor
  · rintro ⟨z, hz, hh⟩
    rcases hz.cases_head with he | ⟨u, hu, hr⟩
    · have hbad : A.halt c.state = some true := by
        rw [he]
        exact hh
      rw [hs.1] at hbad
      cases hbad
    · have he := complement_source_step_unique A hA sense w hs hu
      rw [← he] at hr
      exact ⟨z, hr, hh⟩
  · rintro ⟨z, hz, hh⟩
    exact ⟨z, Relation.ReflTransGen.head hs hz, hh⟩

private theorem complement_can_reach (A : Machine α k q)
    (hA : Deterministic A) (sense : Bool) (w : List α)
    {c d : Config k q} (hr : ComplementSourceReach A sense w c d) :
    complementCanAccept A sense w c ↔ complementCanAccept A sense w d := by
  induction hr with
  | refl => exact Iff.rfl
  | tail _ hs ih => exact ih.trans (complement_can_step A hA sense w hs)

private theorem complement_observe (sense : Bool) (w : List α)
    (c : Config k q) :
    observe sense w c = c1View sense w c.pos := rfl

private theorem complement_stationary_lift (A : Machine α k q)
    (sense : Bool) (w : List α) (p : Fin k → ℕ)
    (hp : ∀ i, p i ≤ w.length) {s t : Fin q}
    (hr : ComplementStationaryReach A (c1View sense w p) s t) :
    ComplementSourceReach A sense w (⟨s, p⟩ : Config k q) ⟨t, p⟩ := by
  induction hr with
  | refl => exact Relation.ReflTransGen.refl
  | @tail u v _ hs ih =>
      exact ih.tail ⟨hs.1, (v, c1Stay k), hs.2, rfl, fun _ => rfl, hp⟩

private theorem complement_legal_of_bound (sense : Bool) (w : List α)
    (p : Fin k → ℕ) (m : Fin k → Bool)
    (h : ∀ i, c1Moved p m i ≤ w.length) :
    complementLegal (c1View sense w p) m := by
  intro i hi hn
  change w[p i]? = none at hn
  have hge := List.getElem?_eq_none_iff.mp hn
  have hb := h i
  change p i + (m i).toNat ≤ w.length at hb
  rw [hi] at hb
  change p i + 1 ≤ w.length at hb
  omega

private theorem complement_bound_of_legal (sense : Bool) (w : List α)
    (p : Fin k → ℕ) (m : Fin k → Bool)
    (hp : ∀ i, p i ≤ w.length)
    (hm : complementLegal (c1View sense w p) m) :
    ∀ i, c1Moved p m i ≤ w.length := by
  intro i
  change p i + (m i).toNat ≤ w.length
  cases hi : m i with
  | false => exact hp i
  | true =>
      change p i + 1 ≤ w.length
      by_contra hn
      have hge : w.length ≤ p i := by omega
      exact hm i hi (List.getElem?_eq_none_iff.mpr hge)

private theorem complement_local_accept_sound (A : Machine α k q)
    (sense : Bool) (w : List α) (s : Fin q) (p : Fin k → ℕ)
    (hp : ∀ i, p i ≤ w.length)
    (h : complementLocalAccept A (c1View sense w p) s) :
    complementCanAccept A sense w ⟨s, p⟩ := by
  obtain ⟨t, ht, hh⟩ := h
  exact ⟨⟨t, p⟩, complement_stationary_lift A sense w p hp ht, hh⟩

private theorem complement_local_advance_sound (A : Machine α k q)
    (sense : Bool) (w : List α) (s : Fin q) (p : Fin k → ℕ)
    (hp : ∀ i, p i ≤ w.length) (a : Action q k)
    (h : complementLocalAdvance A (c1View sense w p) s a) :
    ComplementSourceReach A sense w ⟨s, p⟩ ⟨a.1, c1Moved p a.2⟩ := by
  obtain ⟨t, ht, hh, ha, _, hm⟩ := h
  have hr := complement_stationary_lift A sense w p hp ht
  exact hr.tail ⟨hh, a, ha, rfl, fun _ => rfl,
    complement_bound_of_legal sense w p a.2 hp hm⟩

/-- A finite source path either has a first advancing transition
or remains at the original head positions. In the latter case
its entire control path is in the stationary closure of the
original view. This needs no determinism hypothesis. -/
private theorem complement_path_split (A : Machine α k q)
    (sense : Bool) (w : List α) (s : Fin q) (p : Fin k → ℕ)
    {c : Config k q}
    (hr : ComplementSourceReach A sense w ⟨s, p⟩ c) :
    (∃ a, complementLocalAdvance A (c1View sense w p) s a) ∨
      (c.pos = p ∧ ComplementStationaryReach A (c1View sense w p) s c.state) := by
  induction hr with
  | refl => exact Or.inr ⟨rfl, Relation.ReflTransGen.refl⟩
  | @tail c d _ hs ih =>
      rcases ih with h | ⟨hpos, hstat⟩
      · exact Or.inl h
      · obtain ⟨hh, a, ha, he, hm, hb⟩ := hs
        rw [complement_observe sense w c, hpos] at ha
        by_cases hmove : ∃ i, a.2 i = true
        · have hbound : ∀ i, c1Moved p a.2 i ≤ w.length := by
            intro i
            have hi := hm i
            rw [hpos] at hi
            change d.pos i = c1Moved p a.2 i at hi
            exact hi ▸ hb i
          have hlegal := complement_legal_of_bound sense w p a.2 hbound
          exact Or.inl ⟨a, c.state, hstat, hh, ha, hmove, hlegal⟩
        · have hstay : a.2 = c1Stay k := by
            funext i
            cases hi : a.2 i with
            | false => rfl
            | true => exact (hmove ⟨i, hi⟩).elim
          have hp : d.pos = p := by
            rw [hstay] at hm
            exact (c1_stay_pos hm).trans hpos
          have hpair : a = (d.state, c1Stay k) := Prod.ext he.symm hstay
          have hrel : complementStationary A (c1View sense w p) c.state d.state := by
            refine ⟨hh, ?_⟩
            rw [← hpair]
            exact ha
          exact Or.inr ⟨hp, hstat.tail hrel⟩

private theorem complement_local_complete (A : Machine α k q)
    (sense : Bool) (w : List α) (s : Fin q) (p : Fin k → ℕ)
    (h : complementCanAccept A sense w ⟨s, p⟩) :
    complementLocalAccept A (c1View sense w p) s ∨
      (∃ a, complementLocalAdvance A (c1View sense w p) s a) := by
  obtain ⟨c, hc, hh⟩ := h
  rcases complement_path_split A sense w s p hc with ha | ⟨_, ht⟩
  · exact Or.inr ha
  · exact Or.inl ⟨c.state, ht, hh⟩

/-! ### Macro transitions and a decreasing measure -/

private def complementFuel (w : List α) (p : Fin k → ℕ) : ℕ :=
  ∑ i, (w.length - p i)

private theorem complement_fuel_decreases (w : List α)
    (p : Fin k → ℕ) (m : Fin k → Bool)
    (hb : ∀ i, c1Moved p m i ≤ w.length)
    (hmove : ∃ i, m i = true) :
    complementFuel w (c1Moved p m) < complementFuel w p := by
  obtain ⟨j, hj⟩ := hmove
  unfold complementFuel
  apply Finset.sum_lt_sum
  · intro i _
    change w.length - (p i + (m i).toNat) ≤ w.length - p i
    omega
  · refine ⟨j, Finset.mem_univ j, ?_⟩
    have hbj := hb j
    change p j + (m j).toNat ≤ w.length at hbj
    change w.length - (p j + (m j).toNat) < w.length - p j
    rw [hj] at hbj ⊢
    change p j + 1 ≤ w.length at hbj
    change w.length - (p j + 1) < w.length - p j
    omega

private def complementValue (A : Machine α k q) (sense : Bool) (w : List α)
    (c : C1Configuration (ComplementState q) k) : Prop :=
  match c.1 with
  | .inl s => ¬ complementCanAccept A sense w ⟨s, c.2⟩
  | .inr b => b = true

private theorem complement_stay_moved (p : Fin k → ℕ) :
    c1Moved p (c1Stay k) = p := by
  funext i
  rfl

/-- The chosen action is legal at bounded positions. It preserves
the complementary acceptance predicate, and any action with
a nonterminal target strictly decreases the remaining distance. -/
private theorem complement_choice_properties (A : Machine α k q)
    (hA : Deterministic A) (sense : Bool) (w : List α)
    (s : Fin q) (p : Fin k → ℕ) (hp : ∀ i, p i ≤ w.length)
    (a : ComplementState q × (Fin k → Bool))
    (ha : a = complementChoice A s (c1View sense w p)) :
    (∀ i, c1Moved p a.2 i ≤ w.length) ∧
    (complementValue A sense w (.inl s, p) ↔
      complementValue A sense w (a.1, c1Moved p a.2)) ∧
    (∀ t : Fin q, a.1 = .inl t →
      complementFuel w (c1Moved p a.2) < complementFuel w p) := by
  classical
  by_cases hacc : complementLocalAccept A (c1View sense w p) s
  · have he : a = (.inr false, c1Stay k) := by
      rw [ha, complementChoice, ite_eq_left hacc]
    rw [he]
    refine ⟨?_, ?_, ?_⟩
    · change ∀ i, c1Moved p (c1Stay k) i ≤ w.length
      rw [complement_stay_moved]
      exact hp
    · change (¬ complementCanAccept A sense w ⟨s, p⟩) ↔ false = true
      have hc := complement_local_accept_sound A sense w s p hp hacc
      constructor
      · intro hn
        exact (hn hc).elim
      · intro hn
        cases hn
    · intro t ht
      cases ht
  · by_cases hex : ∃ b, complementLocalAdvance A (c1View sense w p) s b
    · let b := Classical.choose hex
      have hb : complementLocalAdvance A (c1View sense w p) s b :=
        Classical.choose_spec hex
      have he : a = (.inl b.1, b.2) := by
        rw [ha, complementChoice, ite_eq_right hacc, dite_eq_left hex]
      have hr := complement_local_advance_sound A sense w s p hp b hb
      obtain ⟨_, _, _, _, hmove, hlegal⟩ := hb
      have hbound := complement_bound_of_legal sense w p b.2 hp hlegal
      rw [he]
      refine ⟨hbound, ?_, ?_⟩
      · change (¬ complementCanAccept A sense w ⟨s, p⟩) ↔
          ¬ complementCanAccept A sense w ⟨b.1, c1Moved p b.2⟩
        exact not_congr (complement_can_reach A hA sense w hr)
      · intro _ _
        exact complement_fuel_decreases w p b.2 hbound hmove
    · have he : a = (.inr true, c1Stay k) := by
        rw [ha, complementChoice, ite_eq_right hacc, dite_eq_right hex]
      have hn : ¬ complementCanAccept A sense w ⟨s, p⟩ := by
        intro h
        exact (complement_local_complete A sense w s p h).elim hacc hex
      rw [he]
      refine ⟨?_, ?_, ?_⟩
      · change ∀ i, c1Moved p (c1Stay k) i ≤ w.length
        rw [complement_stay_moved]
        exact hp
      · change (¬ complementCanAccept A sense w ⟨s, p⟩) ↔ true = true
        exact ⟨fun _ => rfl, fun _ => hn⟩
      · intro t ht
        cases ht

private theorem complement_step_value (A : Machine α k q)
    (hA : Deterministic A) (sense : Bool) (w : List α)
    {c d : C1Configuration (ComplementState q) k}
    (hs : C1Step (complementControl A) sense w c d) :
    complementValue A sense w c ↔ complementValue A sense w d := by
  rcases c with ⟨s, p⟩
  rcases d with ⟨t, r⟩
  obtain ⟨hh, m, ha, hm, hb⟩ := hs
  cases s with
  | inr b =>
      change some b = none at hh
      cases hh
  | inl s =>
      change (t, m) = complementChoice A s (c1View sense w p) at ha
      have hp : ∀ i, p i ≤ w.length := by
        intro i
        have hi := hm i
        have hbi := hb i
        change r i = p i + (m i).toNat at hi
        change r i ≤ w.length at hbi
        omega
      have hpos : r = c1Moved p m := funext hm
      have hvalue := (complement_choice_properties A hA sense w s p hp (t, m) ha).2.1
      rw [hpos]
      exact hvalue

private theorem complement_reach_value (A : Machine α k q)
    (hA : Deterministic A) (sense : Bool) (w : List α)
    {c d : C1Configuration (ComplementState q) k}
    (hr : C1Reach (complementControl A) sense w c d) :
    complementValue A sense w c ↔ complementValue A sense w d := by
  induction hr with
  | refl => exact Iff.rfl
  | tail _ hs ih => exact ih.trans (complement_step_value A hA sense w hs)

/-- Every bounded live configuration of the saturated controller
reaches a Boolean terminal state. A nonterminal macro transition
consumes at least one remaining input cell, so strong induction
on the sum of remaining distances suffices. -/
private theorem complement_terminates (A : Machine α k q)
    (hA : Deterministic A) (sense : Bool) (w : List α)
    (s : Fin q) (p : Fin k → ℕ) (hp : ∀ i, p i ≤ w.length) :
    ∃ b : Bool, ∃ r : Fin k → ℕ,
      C1Reach (complementControl A) sense w (.inl s, p) (.inr b, r) := by
  have aux : ∀ n : ℕ, ∀ (t : Fin q) (u : Fin k → ℕ),
      complementFuel w u = n → (∀ i, u i ≤ w.length) →
      ∃ b : Bool, ∃ v : Fin k → ℕ,
        C1Reach (complementControl A) sense w (.inl t, u) (.inr b, v) := by
    intro n
    refine Nat.strong_induction_on n ?_
    intro n ih t u hn hu
    let a := complementChoice A t (c1View sense w u)
    let r := c1Moved u a.2
    obtain ⟨hb, _, hf⟩ := complement_choice_properties A hA sense w t u hu a rfl
    have hs : C1Step (complementControl A) sense w (.inl t, u) (a.1, r) := by
      refine ⟨rfl, a.2, ?_, fun _ => rfl, hb⟩
      change (a.1, a.2) = complementChoice A t (c1View sense w u)
      rfl
    cases htag : a.1 with
    | inl v =>
        have hlt : complementFuel w r < n := by
          rw [← hn]
          exact hf v htag
        obtain ⟨b, z, hz⟩ := ih (complementFuel w r) hlt v r rfl hb
        rw [htag] at hs
        exact ⟨b, z, Relation.ReflTransGen.head hs hz⟩
    | inr b =>
        rw [htag] at hs
        exact ⟨b, r, Relation.ReflTransGen.single hs⟩
  exact aux (complementFuel w p) s p rfl hp

/-- C1: the finite saturated control recognizes exactly the
complement of the source language, including on source runs
that get stuck, halt rejecting, or stutter forever. -/
private theorem complement_accepts (A : Machine α k q)
    (hA : Deterministic A) (sense : Bool) (w : List α) :
    C1Accepts (complementControl A) sense w ↔ ¬ Accepts sense A w := by
  constructor
  · rintro ⟨c, hc, hh⟩
    have hv := complement_reach_value A hA sense w hc
    have ht : complementValue A sense w c := by
      rcases c with ⟨s, p⟩
      cases s with
      | inl s =>
          change none = some true at hh
          cases hh
      | inr b =>
          change some b = some true at hh
          exact Option.some.inj hh
    exact hv.mpr ht
  · intro hn
    obtain ⟨b, p, hp⟩ := complement_terminates A hA sense w A.start
      (fun _ => 0) (fun _ => Nat.zero_le _)
    have hr : C1Reach (complementControl A) sense w
        (c1Start (complementControl A)) (.inr b, p) := hp
    have hv := complement_reach_value A hA sense w hr
    have hb : b = true := hv.mp hn
    exact ⟨(.inr b, p), hr, congrArg some hb⟩

/-- Consequence C1 of Yao and Rivest: the deterministic ordinary
and sensing k-head language classes are closed under complement.
The source need not halt on every word. -/
theorem c1ComplementStatement_holds : c1ComplementStatement := by
  classical
  intro α _inst k _hk sense L hL
  obtain ⟨q, A, hA, he⟩ := hL
  let P := complementControl A
  refine ⟨Fintype.card (ComplementState q), c1Machine P,
    complement_deterministic A, ?_⟩
  ext w
  change Accepts sense (c1Machine P) w ↔ w ∉ L
  rw [c1_accepts_iff P sense w]
  change C1Accepts (complementControl A) sense w ↔ w ∉ L
  rw [complement_accepts A hA sense w]
  change w ∉ language sense A ↔ w ∉ L
  rw [he]

end

end Agafonov.MultiheadLanguage
