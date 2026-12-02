import Agafonov.MultiheadLanguage.Model

/-!
# Data-independent one-way multi-head automata

Ďuriš, Královič and Pardubská, *Tight hierarchy of data-independent multi-head automata*,
J. Comput. System Sci. 114 (2020), Definition 2 (data independence), together with the language
classes of Section 1.

A machine is data independent when the position of every head after `t` steps depends only on
the length of the input, not on its letters. The full-trajectory convention extends the
paper’s schedule through halting: a run that cannot move any more (a halting state, or a view without an enabled action)
keeps its last configuration for all later times, so that the positions at all times are
compared, not only at the times at which both runs are still alive. `PaddedReach sense A w t c`
says that `c` is a configuration at time `t` of a padded run of `A` on `w`; for a deterministic
machine there is exactly one such configuration for every `t`.

The classes `RDi α k sense` are the languages recognized by deterministic data-independent
`k`-head machines (`1DiDFA(k)` in the paper). The flag `sense` is the one of `Model.lean`:
coincidence sensing is available to the machine only if it is `true`. Upper bounds are stated
with `sense = false` and lower bounds with `sense = true`, which makes both the strongest forms.
-/

namespace Agafonov.MultiheadLanguage

/-- Configurations reachable at time `t` of a padded run: a configuration with an enabled step
moves along it, a configuration without an enabled step stays where it is. -/
def PaddedReach {α : Type} {k q : ℕ} (sense : Bool) (A : Machine α k q) (w : List α) :
    ℕ → Config k q → Prop
  | 0, c => c = initial A
  | t + 1, c => ∃ d, PaddedReach sense A w t d ∧
      (Step sense A w d c ∨ (c = d ∧ ∀ e, ¬ Step sense A w d e))

/-- Data independence (Definition 2 of the paper): there is a schedule `f n t i`, the position of
head `i` after `t` steps on every input of length `n`, valid along every padded run. -/
def DataIndependent {α : Type} {k q : ℕ} (sense : Bool) (A : Machine α k q) : Prop :=
  ∃ f : ℕ → ℕ → Fin k → ℕ, ∀ (w : List α) (t : ℕ) (c : Config k q),
    PaddedReach sense A w t c → ∀ i, c.pos i = f w.length t i

/-- Languages recognized by one-way deterministic data-independent `k`-head automata
(`1DiDFA(k)`). -/
def RDi (α : Type) (k : ℕ) (sense : Bool) : Set (Set (List α)) :=
  {L | ∃ (q : ℕ) (A : Machine α k q),
    Deterministic A ∧ DataIndependent sense A ∧ language sense A = L}

/-- Configuration at a defined time of a one-way computation (Definition 2). -/
def OneWayReachAt {α : Type} {k q : ℕ} (sense : Bool)
    (A : Machine α k q) (w : List α) : ℕ → Config k q → Prop
  | 0, c => c = initial A
  | t + 1, c => ∃ d, OneWayReachAt sense A w t d ∧ Step sense A w d c

/-- Definition 2 on actual prefixes, without requiring a halted head to stay
at its last position in the schedules of longer computations. -/
def OneWayPrefixIndependent {α : Type} {k q : ℕ} (sense : Bool)
    (A : Machine α k q) : Prop :=
  ∃ f : ℕ → ℕ → Fin k → ℕ, ∀ w t c, OneWayReachAt sense A w t c →
    ∀ i, c.pos i = f w.length t i

/-- One-way deterministic language class at defined times (Theorems 12 and 17). -/
def RDiPrefix (α : Type) (k : ℕ) (sense : Bool) : Set (Set (List α)) :=
  {L | ∃ q : ℕ, ∃ A : Machine α k q,
    Deterministic A ∧ OneWayPrefixIndependent sense A ∧ language sense A = L}

/-- An actual prefix is a padded prefix at the same time (Definition 2). -/
theorem oneWayReachAt_padded {α : Type} {k q : ℕ} {sense : Bool}
    {A : Machine α k q} {w : List α} {t : ℕ} {c : Config k q}
    (hc : OneWayReachAt sense A w t c) : PaddedReach sense A w t c := by
  induction t generalizing c with
  | zero => exact hc
  | succ t ih =>
    obtain ⟨d, hd, hstep⟩ := hc
    exact ⟨d, ih hd, Or.inl hstep⟩

/-- Padded independence implies agreement at defined times (Definition 2). -/
theorem dataIndependent_prefix {α : Type} {k q : ℕ} {sense : Bool}
    {A : Machine α k q} (hA : DataIndependent sense A) :
    OneWayPrefixIndependent sense A := by
  obtain ⟨f, hf⟩ := hA
  exact ⟨f, fun w t c hc => hf w t c (oneWayReachAt_padded hc)⟩

/-- Earlier prefixes are realized on the same input with no head farther right. -/
private theorem oneWayReachAt_earlier {α : Type} {k q : ℕ} {sense : Bool}
    {A : Machine α k q} {w : List α} (t s : ℕ) (hts : t ≤ s)
    {c : Config k q} (hc : OneWayReachAt sense A w s c) :
    ∃ d, OneWayReachAt sense A w t d ∧ ∀ i, d.pos i ≤ c.pos i := by
  induction s generalizing c with
  | zero =>
    obtain rfl : t = 0 := Nat.eq_zero_of_le_zero hts
    exact ⟨c, hc, fun _ => le_rfl⟩
  | succ s ih =>
    by_cases he : t = s + 1
    · subst t
      exact ⟨c, hc, fun _ => le_rfl⟩
    · obtain ⟨b, hb, _, a, _, _, hm, _⟩ := hc
      obtain ⟨d, hd, hdb⟩ := ih (by omega) hb
      exact ⟨d, hd, fun i => (hdb i).trans (by rw [hm i]; omega)⟩

/-- A defined-time one-way schedule extends monotonically by assigning the
right-marker coordinate at every time which no run realizes (Theorem 17). -/
theorem oneWayPrefixIndependent_monotone {α : Type} {k q : ℕ} {sense : Bool}
    {A : Machine α k q} (hA : OneWayPrefixIndependent sense A) :
    ∃ f : ℕ → ℕ → Fin k → ℕ,
      (∀ w t c, OneWayReachAt sense A w t c → ∀ i, c.pos i = f w.length t i) ∧
      ∀ n (i : Fin k), Monotone (fun t => f n t i) := by
  classical
  obtain ⟨g, hg⟩ := hA
  let realized (n t : ℕ) := ∃ (w : List α) (c : Config k q),
    w.length = n ∧ OneWayReachAt sense A w t c
  let f (n t : ℕ) (i : Fin k) := if realized n t then g n t i else n
  refine ⟨f, ?_, ?_⟩
  · intro w t c hc i
    exact (hg w t c hc i).trans (if_pos ⟨w, c, rfl, hc⟩).symm
  · intro n i t s hts
    by_cases hs : realized n s
    · obtain ⟨w, c, hw, hc⟩ := hs
      obtain ⟨d, hd, hdc⟩ := oneWayReachAt_earlier t s hts hc
      have ht : realized n t := ⟨w, d, hw, hd⟩
      have hs' : realized n s := ⟨w, c, hw, hc⟩
      change (if realized n t then g n t i else n) ≤ (if realized n s then g n s i else n)
      rw [if_pos ht, if_pos hs', ← hw, ← hg w t d hd i, ← hg w s c hc i]
      exact hdc i
    · by_cases ht : realized n t
      · obtain ⟨w, d, hw, hd⟩ := ht
        have hb : d.pos i ≤ w.length := by
          cases t with
          | zero =>
            change d = initial A at hd
            subst d
            exact Nat.zero_le _
          | succ t =>
            obtain ⟨_, _, _, _, _, _, _, hbound⟩ := hd
            exact hbound i
        have ht' : realized n t := ⟨w, d, hw, hd⟩
        change (if realized n t then g n t i else n) ≤ (if realized n s then g n s i else n)
        rw [if_pos ht', if_neg hs, ← hw, ← hg w t d hd i]
        exact hb
      · simp only [f, if_neg ht, if_neg hs, le_rfl]

#print axioms oneWayReachAt_padded
#print axioms dataIndependent_prefix
#print axioms oneWayPrefixIndependent_monotone

end Agafonov.MultiheadLanguage
