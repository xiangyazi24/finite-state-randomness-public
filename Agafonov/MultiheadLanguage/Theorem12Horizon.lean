import Agafonov.MultiheadLanguage.Theorem12Plan
import Mathlib.Data.Nat.Find
import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Order.Monotone.Basic

/-!
# Padded computation horizons and marker phases

Ďuriš, Královič and Pardubská, Tight hierarchy of data-independent
multi-head automata, JCSS 114 (2020), Theorem 12, the conservative
halting horizon (E9) and constant-marker phases (E8).

The one-way source starts at the first data cell, with the right
marker at the word length. Thus the source marker vector changes
at most once per head. A repeated configuration has a repeated
future; the first terminal configuration cannot have such a repeat
among its predecessors. The horizon counts the sum of positions
together with the finite control state, not every possible position
vector independently.
-/

namespace Agafonov.MultiheadLanguage

open scoped BigOperators

variable {α : Type} {h q : ℕ}

/-- Choose an enabled successor, or keep the configuration when
there is no legal successor. -/
private noncomputable def twelvePaddedNext (A : Machine α h q)
    (w : List α) (c : Config h q) : Config h q := by
  classical
  exact if he : ∃ d, Step false A w c d then Classical.choose he else c

private theorem twelve_next_spec (A : Machine α h q) (w : List α)
    (c : Config h q) :
    Step false A w c (twelvePaddedNext A w c) ∨
      (twelvePaddedNext A w c = c ∧ ∀ e, ¬ Step false A w c e) := by
  classical
  by_cases he : ∃ d, Step false A w c d
  · left
    rw [twelvePaddedNext, dif_pos he]
    exact Classical.choose_spec he
  · right
    rw [twelvePaddedNext, dif_neg he]
    exact ⟨rfl, fun e hs => he ⟨e, hs⟩⟩

private theorem twelve_config_ext {c d : Config h q}
    (hs : c.state = d.state) (hp : c.pos = d.pos) : c = d := by
  cases c
  cases d
  cases hs
  cases hp
  rfl

private theorem twelve_step_unique (A : Machine α h q) (hA : Deterministic A)
    (w : List α) {c d e : Config h q}
    (hd : Step false A w c d) (he : Step false A w c e) : d = e := by
  obtain ⟨_, a, ha, hds, hdp, _⟩ := hd
  obtain ⟨_, b, hb, hes, hep, _⟩ := he
  have hab := hA c.state (observe false w c) a b ha hb
  subst b
  exact twelve_config_ext (hds.trans hes.symm)
    (funext fun i => (hdp i).trans (hep i).symm)

private theorem twelve_next_unique (A : Machine α h q) (hA : Deterministic A)
    (w : List α) {c d : Config h q}
    (hd : Step false A w c d ∨ (d = c ∧ ∀ e, ¬ Step false A w c e)) :
    d = twelvePaddedNext A w c := by
  rcases hd with hd | ⟨hd, hdead⟩
  · rcases twelve_next_spec A w c with he | ⟨_, hdead⟩
    · exact twelve_step_unique A hA w hd he
    · exact (hdead d hd).elim
  · rcases twelve_next_spec A w c with he | ⟨he, _⟩
    · exact (hdead _ he).elim
    · exact hd.trans he.symm

/-- A selected padded trace, defined for every time on every word.
For deterministic tables this selection is unique. -/
noncomputable def twelvePaddedTrace (A : Machine α h q)
    (w : List α) : ℕ → Config h q
  | 0 => initial A
  | t + 1 => twelvePaddedNext A w (twelvePaddedTrace A w t)

/-- Each adjacent pair of the padded trace is either a legal step
or a repetition of a terminal configuration. -/
theorem twelvePaddedTrace_succ_cases (A : Machine α h q) (w : List α) (t : ℕ) :
    Step false A w (twelvePaddedTrace A w t) (twelvePaddedTrace A w (t + 1)) ∨
      (twelvePaddedTrace A w (t + 1) = twelvePaddedTrace A w t ∧
        ∀ e, ¬ Step false A w (twelvePaddedTrace A w t) e) :=
  twelve_next_spec A w (twelvePaddedTrace A w t)

/-- The selected padded trace satisfies the existing reachability
predicate, without a determinism premise. -/
theorem twelvePaddedTrace_reaches (A : Machine α h q) (w : List α) (t : ℕ) :
    PaddedReach false A w t (twelvePaddedTrace A w t) := by
  induction t with
  | zero => rfl
  | succ t ih =>
      exact ⟨twelvePaddedTrace A w t, ih, twelvePaddedTrace_succ_cases A w t⟩

/-- Every padded configuration of a deterministic source is the
selected configuration at that time. -/
theorem twelvePaddedTrace_eq (A : Machine α h q) (hA : Deterministic A)
    (w : List α) (t : ℕ) (c : Config h q)
    (hc : PaddedReach false A w t c) : c = twelvePaddedTrace A w t := by
  induction t generalizing c with
  | zero => exact hc
  | succ t ih =>
      obtain ⟨d, hd, hs⟩ := hc
      have he := ih d hd
      rw [he] at hs
      exact twelve_next_unique A hA w hs

/-- All positions in the selected padded trace are at or before
the right marker, including on the empty word. -/
theorem twelvePaddedTrace_pos_le (A : Machine α h q) (w : List α) (t : ℕ) :
    ∀ i, (twelvePaddedTrace A w t).pos i ≤ w.length := by
  induction t with
  | zero => exact fun _ => Nat.zero_le _
  | succ t ih =>
      rcases twelvePaddedTrace_succ_cases A w t with hs | ⟨he, _⟩
      · obtain ⟨_, _, _, _, _, hb⟩ := hs
        exact hb
      · rw [he]
        exact ih

/-- The one-way source has nondecreasing head positions, with
terminal repetitions included. -/
theorem twelvePaddedTrace_pos_mono (A : Machine α h q) (w : List α)
    (t s : ℕ) (hts : t ≤ s) (i : Fin h) :
    (twelvePaddedTrace A w t).pos i ≤ (twelvePaddedTrace A w s).pos i := by
  have hm : Monotone (fun r : ℕ => (twelvePaddedTrace A w r).pos i) := by
    apply monotone_nat_of_le_succ
    intro r
    rcases twelvePaddedTrace_succ_cases A w r with hs | ⟨he, _⟩
    · obtain ⟨_, a, _, _, hp, _⟩ := hs
      change (twelvePaddedTrace A w r).pos i ≤ (twelvePaddedTrace A w (r + 1)).pos i
      rw [hp i]
      exact Nat.le_add_right _ _
    · change (twelvePaddedTrace A w r).pos i ≤ (twelvePaddedTrace A w (r + 1)).pos i
      rw [he]
  exact hm hts

/-- An equal pair of configurations has identical subsequent
configurations at every common offset. -/
theorem twelvePaddedTrace_add_eq (A : Machine α h q) (w : List α)
    {u v : ℕ} (he : twelvePaddedTrace A w u = twelvePaddedTrace A w v) (r : ℕ) :
    twelvePaddedTrace A w (u + r) = twelvePaddedTrace A w (v + r) := by
  induction r with
  | zero => exact he
  | succ r ih =>
      change twelvePaddedNext A w (twelvePaddedTrace A w (u + r)) =
        twelvePaddedNext A w (twelvePaddedTrace A w (v + r))
      exact congrArg (twelvePaddedNext A w) ih

/-- A terminal configuration is preserved at every later padded time. -/
theorem twelvePaddedTrace_terminal_add (A : Machine α h q) (w : List α)
    (t : ℕ) (ht : ∀ d, ¬ Step false A w (twelvePaddedTrace A w t) d)
    (r : ℕ) :
    twelvePaddedTrace A w (t + r) = twelvePaddedTrace A w t := by
  have he : twelvePaddedNext A w (twelvePaddedTrace A w t) =
      twelvePaddedTrace A w t := by
    rcases twelve_next_spec A w (twelvePaddedTrace A w t) with hs | ⟨hs, _⟩
    · exact (ht _ hs).elim
    · exact hs
  induction r with
  | zero => rfl
  | succ r ih =>
      change twelvePaddedNext A w (twelvePaddedTrace A w (t + r)) =
        twelvePaddedTrace A w t
      rw [ih]
      exact he

/-- Coordinatewise ordered vectors with equal sums coincide. -/
private theorem twelve_sum_eq_components (f g : Fin h → ℕ)
    (hle : ∀ i, f i ≤ g i) (he : (∑ i, f i) = ∑ i, g i) : f = g := by
  funext i
  apply le_antisymm (hle i)
  apply le_of_not_gt
  intro hi
  have hlt : (∑ j, f j) < ∑ j, g j :=
    Finset.sum_lt_sum (fun j _ => hle j) ⟨i, Finset.mem_univ i, hi⟩
  exact (ne_of_lt hlt) he

private theorem twelve_sum_bound (A : Machine α h q) (w : List α) (t : ℕ) :
    (∑ i : Fin h, (twelvePaddedTrace A w t).pos i) ≤ h * (w.length + 1) := by
  calc
    _ ≤ ∑ _i : Fin h, (w.length + 1) := by
      apply Finset.sum_le_sum
      intro i _
      exact (twelvePaddedTrace_pos_le A w t i).trans (Nat.le_succ _)
    _ = _ := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Nat.nsmul_eq_mul]

private theorem twelve_trace_eq_of_code (A : Machine α h q) (w : List α)
    {u v : ℕ} (huv : u ≤ v)
    (hs : (twelvePaddedTrace A w u).state = (twelvePaddedTrace A w v).state)
    (hp : (∑ i : Fin h, (twelvePaddedTrace A w u).pos i) =
      ∑ i : Fin h, (twelvePaddedTrace A w v).pos i) :
    twelvePaddedTrace A w u = twelvePaddedTrace A w v :=
  twelve_config_ext hs (twelve_sum_eq_components _ _
    (twelvePaddedTrace_pos_mono A w u v huv) hp)

/-- No repeated configuration occurs among the configurations through
the first terminal time. A repetition would transport the terminal
configuration to a strictly earlier time. -/
private theorem twelve_before_terminal_injective (A : Machine α h q)
    (w : List α) (T : ℕ)
    (hT : ∀ d, ¬ Step false A w (twelvePaddedTrace A w T) d)
    (hmin : ∀ t < T, ¬ (∀ d, ¬ Step false A w (twelvePaddedTrace A w t) d))
    {u v : ℕ} (huv : u < v) (hv : v ≤ T) :
    twelvePaddedTrace A w u ≠ twelvePaddedTrace A w v := by
  intro he
  have hsame := twelvePaddedTrace_add_eq A w he (T - v)
  have hidx : v + (T - v) = T := by omega
  rw [hidx] at hsame
  apply hmin (u + (T - v)) (by omega)
  rw [hsame]
  exact hT

/-- Bound the first terminal time by the product of the number of
control states and the range of the monotone position sum. -/
private theorem twelve_first_terminal_bound (A : Machine α h q)
    (w : List α) (T : ℕ)
    (hT : ∀ d, ¬ Step false A w (twelvePaddedTrace A w T) d)
    (hmin : ∀ t < T, ¬ (∀ d, ¬ Step false A w (twelvePaddedTrace A w t) d)) :
    T + 1 ≤ q * (h * (w.length + 1) + 1) := by
  let code : Fin (T + 1) → Fin q × Fin (h * (w.length + 1) + 1) :=
    fun i => ((twelvePaddedTrace A w i.val).state,
      ⟨∑ j : Fin h, (twelvePaddedTrace A w i.val).pos j,
        Nat.lt_succ_of_le (twelve_sum_bound A w i.val)⟩)
  have hinj : Function.Injective code := by
    intro i j he
    have hs : (twelvePaddedTrace A w i.val).state =
        (twelvePaddedTrace A w j.val).state := congrArg Prod.fst he
    have hp : (∑ a : Fin h, (twelvePaddedTrace A w i.val).pos a) =
        ∑ a : Fin h, (twelvePaddedTrace A w j.val).pos a :=
      congrArg (fun z : Fin q × Fin (h * (w.length + 1) + 1) => z.2.val) he
    apply Fin.ext
    rcases lt_trichotomy i.val j.val with hij | hij | hij
    · exact (twelve_before_terminal_injective A w T hT hmin hij
        (Nat.le_of_lt_succ j.isLt)
        (twelve_trace_eq_of_code A w hij.le hs hp)).elim
    · exact hij
    · exact (twelve_before_terminal_injective A w T hT hmin hij
        (Nat.le_of_lt_succ i.isLt)
        (twelve_trace_eq_of_code A w hij.le hs.symm hp.symm)).elim
  have hc := Fintype.card_le_of_injective code hinj
  simpa only [Fintype.card_fin, Fintype.card_prod] using hc

/-- Theorem 12, E9: every terminal configuration of a deterministic
one-way source is reached at the conservative padded horizon.
This does not assert that a nonterminating computation halts. -/
theorem twelveHorizonStatement_holds : twelveHorizonStatement := by
  classical
  intro α h q A hA w t c hc hdead
  have he := twelvePaddedTrace_eq A hA w t c hc
  subst c
  have hex : ∃ r : ℕ, ∀ d, ¬ Step false A w (twelvePaddedTrace A w r) d :=
    ⟨t, hdead⟩
  let T := Nat.find hex
  have hT : ∀ d, ¬ Step false A w (twelvePaddedTrace A w T) d :=
    Nat.find_spec hex
  have hmin (r : ℕ) (hr : r < T) :
      ¬ (∀ d, ¬ Step false A w (twelvePaddedTrace A w r) d) :=
    Nat.find_min hex hr
  have hcard := twelve_first_terminal_bound A w T hT hmin
  have hTt : T ≤ t := Nat.find_min' hex hdead
  have hTH : T ≤ TwelveHorizon q h w.length := by
    unfold TwelveHorizon
    omega
  have htime : twelvePaddedTrace A w t = twelvePaddedTrace A w T := by
    have hf := twelvePaddedTrace_terminal_add A w T hT (t - T)
    have heq : T + (t - T) = t := by omega
    rw [heq] at hf
    exact hf
  have hhorizon : twelvePaddedTrace A w (TwelveHorizon q h w.length) =
      twelvePaddedTrace A w T := by
    have hf := twelvePaddedTrace_terminal_add A w T hT (TwelveHorizon q h w.length - T)
    have heq : T + (TwelveHorizon q h w.length - T) = TwelveHorizon q h w.length := by omega
    rw [heq] at hf
    exact hf
  have hsame : twelvePaddedTrace A w (TwelveHorizon q h w.length) =
      twelvePaddedTrace A w t := hhorizon.trans htime.symm
  rw [← hsame]
  exact twelvePaddedTrace_reaches A w (TwelveHorizon q h w.length)

/-- The right-marker bit of each head in the padded unary trace. -/
noncomputable def twelveRightStatus (A : Machine α h q) (a : α)
    (n t : ℕ) : Fin h → Bool :=
  fun i => decide ((twelvePaddedTrace A (List.replicate n a) t).pos i = n)

/-- The marker bit is true exactly at the right marker. -/
theorem twelveRightStatus_spec (A : Machine α h q) (a : α)
    (n t : ℕ) (i : Fin h) :
    (twelvePaddedTrace A (List.replicate n a) t).pos i = n ↔
      twelveRightStatus A a n t i = true := by
  simp [twelveRightStatus]

private theorem twelve_status_mono (A : Machine α h q) (a : α)
    (n s t : ℕ) (hst : s ≤ t) (i : Fin h) :
    (twelveRightStatus A a n s i).toNat ≤ (twelveRightStatus A a n t i).toNat := by
  by_cases hs : (twelvePaddedTrace A (List.replicate n a) s).pos i = n
  · have hm := twelvePaddedTrace_pos_mono A (List.replicate n a) s t hst i
    rw [hs] at hm
    have hb : (twelvePaddedTrace A (List.replicate n a) t).pos i ≤ n := by
      simpa only [List.length_replicate] using
        twelvePaddedTrace_pos_le A (List.replicate n a) t i
    have ht := le_antisymm hb hm
    simp [twelveRightStatus, hs, ht]
  · simp [twelveRightStatus, hs]

private noncomputable def twelveMarkerCount (A : Machine α h q) (a : α)
    (n t : ℕ) : ℕ :=
  ∑ i : Fin h, (twelveRightStatus A a n t i).toNat

private theorem twelve_marker_count_bound (A : Machine α h q) (a : α)
    (n t : ℕ) : twelveMarkerCount A a n t ≤ h := by
  unfold twelveMarkerCount
  calc
    _ ≤ ∑ _i : Fin h, (1 : ℕ) :=
      Finset.sum_le_sum (fun i _ => Bool.toNat_le (twelveRightStatus A a n t i))
    _ = h := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Nat.nsmul_eq_mul, Nat.mul_one]

private theorem twelve_bool_of_nat {a b : Bool} (he : a.toNat = b.toNat) : a = b := by
  cases a <;> cases b <;> simp_all

private theorem twelve_marker_count_lt (A : Machine α h q) (a : α)
    (n s t : ℕ) (hst : s ≤ t)
    (hne : twelveRightStatus A a n t ≠ twelveRightStatus A a n s) :
    twelveMarkerCount A a n s < twelveMarkerCount A a n t := by
  classical
  have hle := twelve_status_mono A a n s t hst
  have hex : ∃ i, (twelveRightStatus A a n s i).toNat <
      (twelveRightStatus A a n t i).toNat := by
    by_contra hh
    apply hne
    funext i
    exact twelve_bool_of_nat (le_antisymm
      (le_of_not_gt (fun hi => hh ⟨i, hi⟩)) (hle i))
  obtain ⟨i, hi⟩ := hex
  unfold twelveMarkerCount
  exact Finset.sum_lt_sum (fun j _ => hle j) ⟨i, Finset.mem_univ i, hi⟩

/-- Constant marker bits on the sources of an interval and a genuine
change at a non-horizon endpoint give the frozen realization
predicate. The test includes the last source of the interval. -/
private theorem twelve_interval_realizes (A : Machine α h q) (a : α)
    (n S L : ℕ)
    (hsame : ∀ t < L, twelveRightStatus A a n (S + t) = twelveRightStatus A a n S)
    (hend : S + L < TwelveHorizon q h n →
      twelveRightStatus A a n (S + L) ≠ twelveRightStatus A a n S) :
    TwelveIntervalRealizes A a n ⟨S, L, twelveRightStatus A a n S⟩ := by
  classical
  constructor
  · intro t ht
    refine ⟨twelvePaddedTrace A (List.replicate n a) (S + t),
      twelvePaddedTrace_reaches A (List.replicate n a) (S + t), ?_⟩
    intro i
    change (twelvePaddedTrace A (List.replicate n a) (S + t)).pos i = n ↔
      twelveRightStatus A a n S i = true
    exact (twelveRightStatus_spec A a n (S + t) i).trans
      (iff_of_eq (congrArg (fun v : Fin h → Bool => v i = true) (hsame t ht)))
  · intro hh
    change S + L < TwelveHorizon q h n at hh
    have hne := hend hh
    have hex : ∃ i, twelveRightStatus A a n (S + L) i ≠ twelveRightStatus A a n S i := by
      by_contra hno
      apply hne
      funext i
      by_contra hi
      exact hno ⟨i, hi⟩
    obtain ⟨i, hi⟩ := hex
    refine ⟨twelvePaddedTrace A (List.replicate n a) (S + L),
      twelvePaddedTrace_reaches A (List.replicate n a) (S + L), i, ?_⟩
    intro hiff
    apply hi
    have hb : twelveRightStatus A a n (S + L) i = true ↔
        twelveRightStatus A a n S i = true :=
      (twelveRightStatus_spec A a n (S + L) i).symm.trans hiff
    exact Bool.eq_iff_iff.mpr hb

/-- Construct the partition from any starting time, with a bound by
the number of heads not yet at the right marker plus one. Each
non-horizon cut is at the least positive offset at which a marker
bit changes. No spurious phase is appended at the horizon. -/
private theorem twelve_partition_from (A : Machine α h q) (a : α) (n : ℕ) :
    ∀ m S : ℕ, S + m = TwelveHorizon q h n →
      ∃ ps : List (TwelveInterval h),
        ps.length ≤ h - twelveMarkerCount A a n S + 1 ∧
        TwelvePartition (TwelveHorizon q h n) S ps ∧
        ∀ p ∈ ps, TwelveIntervalRealizes A a n p := by
  classical
  intro m
  refine Nat.strong_induction_on m ?_
  intro m ih S hS
  by_cases hm : m = 0
  · subst m
    refine ⟨[], ?_, ?_, ?_⟩
    · exact Nat.zero_le _
    · change S = TwelveHorizon q h n
      exact hS
    · intro p hp
      simp at hp
  · have hmpos : 0 < m := Nat.pos_of_ne_zero hm
    by_cases hchange : ∃ r : ℕ, r < m ∧
        twelveRightStatus A a n (S + r) ≠ twelveRightStatus A a n S
    · let r := Nat.find hchange
      have hr : r < m ∧
          twelveRightStatus A a n (S + r) ≠ twelveRightStatus A a n S :=
        Nat.find_spec hchange
      have hrpos : 0 < r := by
        by_contra hnot
        have hsame : S + r = S := by omega
        exact hr.2 (congrArg (twelveRightStatus A a n) hsame)
      have hbefore (t : ℕ) (ht : t < r) :
          twelveRightStatus A a n (S + t) = twelveRightStatus A a n S := by
        by_contra hne
        exact (Nat.find_min hchange ht) ⟨lt_trans ht hr.1, hne⟩
      obtain ⟨ps, hlen, hpart, hreal⟩ :=
        ih (m - r) (by omega) (S + r) (by omega)
      have hinc := twelve_marker_count_lt A a n S (S + r)
        (Nat.le_add_right _ _) hr.2
      have hb := twelve_marker_count_bound A a n (S + r)
      let p : TwelveInterval h := ⟨S, r, twelveRightStatus A a n S⟩
      refine ⟨p :: ps, ?_, ?_, ?_⟩
      · change ps.length + 1 ≤ h - twelveMarkerCount A a n S + 1
        omega
      · change S = S ∧ 0 < r ∧ S + r ≤ TwelveHorizon q h n ∧
          TwelvePartition (TwelveHorizon q h n) (S + r) ps
        exact ⟨rfl, hrpos, by omega, hpart⟩
      · intro d hd
        rcases List.mem_cons.mp hd with hd | hd
        · subst d
          exact twelve_interval_realizes A a n S r hbefore (fun _ => hr.2)
        · exact hreal d hd
    · have hsame (t : ℕ) (ht : t < m) :
          twelveRightStatus A a n (S + t) = twelveRightStatus A a n S := by
        by_contra hne
        exact hchange ⟨t, ht, hne⟩
      let p : TwelveInterval h := ⟨S, m, twelveRightStatus A a n S⟩
      refine ⟨[p], ?_, ?_, ?_⟩
      · change 1 ≤ h - twelveMarkerCount A a n S + 1
        omega
      · change S = S ∧ 0 < m ∧ S + m ≤ TwelveHorizon q h n ∧
          S + m = TwelveHorizon q h n
        exact ⟨rfl, hmpos, hS.le, hS⟩
      · intro d hd
        have he : d = p := List.mem_singleton.mp hd
        subst d
        apply twelve_interval_realizes A a n S m hsame
        intro hh
        exact (Nat.not_lt_of_ge hS.ge hh).elim

/-- Theorem 12, E8: the unary padded computation has a partition
into positive-duration constant-marker phases, with an actual marker
change at each non-horizon endpoint. In first-data coordinates the
bound is even h+1, hence the requested 2h+1. -/
theorem twelveMarkerPhasesStatement_holds : twelveMarkerPhasesStatement := by
  intro α h q A a _hA n _hn
  obtain ⟨ps, hlen, hpart, hreal⟩ :=
    twelve_partition_from A a n (TwelveHorizon q h n) 0 (Nat.zero_add _)
  exact ⟨ps, by omega, hpart, hreal⟩

end Agafonov.MultiheadLanguage

#print axioms Agafonov.MultiheadLanguage.twelvePaddedTrace_succ_cases
#print axioms Agafonov.MultiheadLanguage.twelvePaddedTrace_reaches
#print axioms Agafonov.MultiheadLanguage.twelvePaddedTrace_eq
#print axioms Agafonov.MultiheadLanguage.twelvePaddedTrace_pos_le
#print axioms Agafonov.MultiheadLanguage.twelvePaddedTrace_pos_mono
#print axioms Agafonov.MultiheadLanguage.twelvePaddedTrace_add_eq
#print axioms Agafonov.MultiheadLanguage.twelvePaddedTrace_terminal_add
#print axioms Agafonov.MultiheadLanguage.twelveHorizonStatement_holds
#print axioms Agafonov.MultiheadLanguage.twelveRightStatus_spec
#print axioms Agafonov.MultiheadLanguage.twelveMarkerPhasesStatement_holds
