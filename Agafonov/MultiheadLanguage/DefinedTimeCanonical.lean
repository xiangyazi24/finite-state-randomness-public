import Agafonov.MultiheadLanguage.DefinedTimeStatements
import Agafonov.MultiheadLanguage.Theorem12MotionCompiler

/-!
# Canonical runs and right-marker halts

Ďuriš, Královič and Pardubská, Theorem 12. Agreement at defined times
allows the constant-letter reference to stop while a different input
of the same length continues to move. A shared right-marker tuple at
every finite halt suffices to recover padded independence.
-/

namespace Agafonov.MultiheadLanguage

private def advance : TwoWayAction 1 1 := (0, fun _ => .right)

private def earlyStop : TwoWayMachine Bool 1 1 where
  start := 0
  final := fun _ => true
  table := fun _ v =>
    match v.letters 0 with
    | .left | .data true => {advance}
    | .data false | .right => ∅

private theorem earlyStop_action {s : Fin 1} {v : TwoWayView Bool 1}
    {a : TwoWayAction 1 1} (h : a ∈ earlyStop.table s v) : a = advance := by
  cases hl : v.letters 0 with
  | left => simpa only [earlyStop, hl, Finset.mem_singleton] using h
  | right =>
    have he : a ∈ (∅ : Finset (TwoWayAction 1 1)) := by
      simpa only [earlyStop, hl] using h
    exact (Finset.notMem_empty _ he).elim
  | data b =>
    cases b
    · have he : a ∈ (∅ : Finset (TwoWayAction 1 1)) := by
        simpa only [earlyStop, hl] using h
      exact (Finset.notMem_empty _ he).elim
    · simpa only [earlyStop, hl, Finset.mem_singleton] using h

private theorem earlyStop_deterministic : TwoWayDeterministic earlyStop := by
  intro s v a b ha hb
  exact (earlyStop_action ((twoWay_mem_legalActions _ s v a).mp ha).1).trans
    (earlyStop_action ((twoWay_mem_legalActions _ s v b).mp hb).1).symm

private theorem earlyStop_oneWay : TwoMarkerOneWay earlyStop := by
  intro s v a _ ha i
  rw [earlyStop_action ((twoWay_mem_legalActions _ s v a).mp ha).1]
  intro h
  cases h

private theorem earlyStop_position (w : List Bool) (t : ℕ) (c : Config 1 1)
    (h : TwoWayReachAt false earlyStop w t c) (i : Fin 1) : c.pos i = t := by
  induction t generalizing c with
  | zero =>
    change c = twoWayInitial earlyStop at h
    subst c
    rfl
  | succ t ih =>
    obtain ⟨d, hd, _, a, ha, _, hm, _⟩ := h
    rw [earlyStop_action ha] at hm
    have hi := hm i
    change c.pos i = d.pos i + 1 at hi
    rw [hi, ih d hd]

private theorem earlyStop_prefixIndependent : TwoWayPrefixIndependent false earlyStop :=
  ⟨fun _ t _ => t, earlyStop_position⟩

private def atCell (p : ℕ) : Config 1 1 := ⟨0, fun _ => p⟩

private theorem initial_step (b : Bool) :
    TwoWayStep false earlyStop [b] (twoWayInitial earlyStop) (atCell 1) := by
  refine ⟨fun _ => by change 0 ≤ 2; decide, advance, ?_, rfl, fun _ => rfl,
    fun _ => by change 1 ≤ 2; decide⟩
  change advance ∈ ({advance} : Finset (TwoWayAction 1 1))
  exact Finset.mem_singleton_self _

private theorem true_step :
    TwoWayStep false earlyStop [true] (atCell 1) (atCell 2) := by
  refine ⟨fun _ => by change 1 ≤ 2; decide, advance, ?_, rfl, fun _ => rfl,
    fun _ => by change 2 ≤ 2; decide⟩
  change advance ∈ ({advance} : Finset (TwoWayAction 1 1))
  exact Finset.mem_singleton_self _

private theorem false_stops : TwoWayTerminal false earlyStop [false] (atCell 1) := by
  rintro d ⟨_, a, ha, _, _, _⟩
  change a ∈ (∅ : Finset (TwoWayAction 1 1)) at ha
  exact Finset.notMem_empty a ha

private theorem false_no_run (c : Config 1 1) :
    ¬ TwoWayReachAt false earlyStop [false] 2 c := by
  rintro ⟨d, ⟨e, he, hd⟩, hc⟩
  change e = twoWayInitial earlyStop at he
  subst e
  have hde := twoWayStep_deterministic false earlyStop earlyStop_deterministic _
    hd (initial_step false)
  exact false_stops c (hde ▸ hc)

/-- For Theorem 12, a unary reference can lack a real configuration at a
simulation time. Padding that reference at its terminal coordinate also
fails to describe the other word at that time. -/
theorem exists_definedTime_canonical_shortfall :
    ∃ A : TwoWayMachine Bool 1 1,
      TwoWayDeterministic A ∧ TwoMarkerOneWay A ∧ TwoWayPrefixIndependent false A ∧
      ¬ TwoWayDataIndependent false A ∧
      (∀ c, ¬ TwoWayReachAt false A [false] 2 c) ∧
      ∃ c, TwoWayReachAt false A [true] 2 c := by
  have htrue : TwoWayReachAt false earlyStop [true] 2 (atCell 2) :=
    ⟨atCell 1, ⟨twoWayInitial earlyStop, rfl, initial_step true⟩, true_step⟩
  have hpfalse : TwoWayPaddedReach false earlyStop [false] 2 (atCell 1) :=
    ⟨atCell 1, ⟨twoWayInitial earlyStop, rfl, Or.inl (initial_step false)⟩,
      Or.inr ⟨rfl, false_stops⟩⟩
  refine ⟨earlyStop, earlyStop_deterministic, earlyStop_oneWay, earlyStop_prefixIndependent,
    ?_, false_no_run, atCell 2, htrue⟩
  intro ⟨f, hf⟩
  have hfalse := hf [false] 2 (atCell 1) hpfalse 0
  have hlong := hf [true] 2 (atCell 2)
    (twoWayReachAt_padded false earlyStop [true] 2 (atCell 2) htrue) 0
  have he : (1 : ℕ) = 2 := hfalse.trans hlong.symm
  omega

private theorem padded_reach_or_blocked {α : Type} {k q : ℕ} {A : Machine α k q}
    {w : List α} {t : ℕ} {c : Config k q} (hc : PaddedReach false A w t c) :
    OneWayReachAt false A w t c ∨
      ∃ s ≤ t, OneWayReachAt false A w s c ∧ ∀ d, ¬ Step false A w c d := by
  induction t generalizing c with
  | zero => exact Or.inl hc
  | succ t ih =>
    obtain ⟨d, hd, hstep | ⟨rfl, hb⟩⟩ := hc
    · rcases ih hd with hr | ⟨_, _, _, hblock⟩
      · exact Or.inl ⟨d, hr, hstep⟩
      · exact (hblock _ hstep).elim
    · rcases ih hd with hr | ⟨s, hs, hr, hblock⟩
      · exact Or.inr ⟨t, Nat.le_succ t, hr, hb⟩
      · exact Or.inr ⟨s, hs.trans (Nat.le_succ t), hr, hblock⟩

private theorem oneWay_live_bound {α : Type} {k q : ℕ} {A : Machine α k q}
    {w : List α} {t : ℕ} {c : Config k q} (h : OneWayReachAt false A w t c)
    (i : Fin k) : c.pos i ≤ w.length := by
  cases t with
  | zero =>
    change c = initial A at h
    subst c
    exact Nat.zero_le _
  | succ t =>
    obtain ⟨_, _, _, _, _, _, _, hb⟩ := h
    exact hb i

/-- In Theorem 12, if all terminal source configurations have reached
the right marker with every head, agreement at defined times also
holds after padding. -/
theorem oneWayDataIndependent_of_terminal_at_right {α : Type} {k q : ℕ}
    {A : Machine α k q} (hP : OneWayPrefixIndependent false A)
    (hRight : ∀ w t c, OneWayReachAt false A w t c →
      (∀ d, ¬ Step false A w c d) → ∀ i, c.pos i = w.length) :
    DataIndependent false A := by
  classical
  obtain ⟨g, hg, hm⟩ := oneWayPrefixIndependent_monotone hP
  let Live (n t : ℕ) := ∃ (w : List α) (c : Config k q),
    w.length = n ∧ OneWayReachAt false A w t c
  refine ⟨fun n t i => if Live n t then g n t i else n, ?_⟩
  intro w t c hpad i
  change c.pos i = (if Live w.length t then g w.length t i else w.length)
  rcases padded_reach_or_blocked hpad with hc | ⟨s, hs, hc, hb⟩
  · rw [if_pos (show Live w.length t from ⟨w, c, rfl, hc⟩)]
    exact hg w t c hc i
  · rw [hRight w s c hc hb i]
    by_cases h : Live w.length t
    · rw [if_pos h]
      obtain ⟨v, d, hw, hd⟩ := h
      have hupper : g w.length t i ≤ w.length := by
        rw [← hw, ← hg v t d hd i]
        exact oneWay_live_bound hd i
      have hlower : w.length ≤ g w.length t i := by
        calc
          w.length = c.pos i := (hRight w s c hc hb i).symm
          _ = g w.length s i := hg w s c hc i
          _ ≤ g w.length t i := hm w.length i hs
      exact le_antisymm hlower hupper
    · rw [if_neg h]

/-- Theorem 12 for a source with defined-time agreement whose finite
maximal computations all end with every head on the right marker. -/
theorem theorem12_of_terminal_at_right (α : Type) [Fintype α] {k q : ℕ} (hk : 1 ≤ k)
    (A : Machine α k q) (hd : Deterministic A) (hP : OneWayPrefixIndependent false A)
    (hRight : ∀ w t c, OneWayReachAt false A w t c →
      (∀ d, ¬ Step false A w c d) → ∀ i, c.pos i = w.length) :
    language false A ∈ RDiTwoWay α 3 false :=
  theorem12 α inferInstance k hk _ ⟨q, A, hd, oneWayDataIndependent_of_terminal_at_right hP hRight, rfl⟩

#print axioms exists_definedTime_canonical_shortfall
#print axioms oneWayDataIndependent_of_terminal_at_right
#print axioms theorem12_of_terminal_at_right

end Agafonov.MultiheadLanguage
