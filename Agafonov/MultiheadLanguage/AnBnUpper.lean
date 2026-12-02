import Agafonov.MultiheadLanguage.ObliviousProof
import Agafonov.MultiheadLanguage.DefinitionFive
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.FinCases

/-!
# The two-head data-independent recognizer of the equal-block language

Ďuriš, Královič and Pardubská, *Tight hierarchy of data-independent
multi-head automata*, J. Comput. System Sci. 114 (2020), Theorem 7,
case h = 1.

The fast head moves once per ordinary cell; the slow head moves on
every second such transition. A data-only flag tests the shape a*b*.
The final control checks even length, the slow head's last observed
letter before a move, and its current letter. These two observations
also enforce nonemptiness of both blocks. The halting time, including
on rejected inputs, depends only on the fast head's endmarker.
-/

namespace Agafonov.MultiheadLanguage

noncomputable section

-- The three controls are even, odd, and finished. The data bits are
-- whether b has occurred, whether the shape is valid, and whether
-- the last letter left by the slow head was a.
private abbrev ABState := Fin 3 × Bool × Bool × Bool
private abbrev ABQ : ℕ := Fintype.card ABState
private def abCode : ABState ≃ Fin ABQ := Fintype.equivFin _

private def abHalt (s : ABState) : Option Bool :=
  if s.1 = 2 then some s.2.2.1 else none

private def abNxt (c : Fin 3) (e : Fin 2 → Bool) : Fin 3 :=
  if e 0 then 2 else if c = 0 then 1 else 0

private def abMove (c : Fin 3) (e : Fin 2 → Bool) (i : Fin 2) : Bool :=
  !e 0 && !e i && (decide (i = 0) || decide (c = 1))

private def abFinish (s : ABState) (v : View (Fin 2) 2) : Bool :=
  decide (s.1 = 0) && s.2.2.1 && s.2.2.2 && decide (v.letters 1 = some 1)

private def abUpdate (s : ABState) (v : View (Fin 2) 2) : ABState :=
  if endPattern v 0 then (2, false, abFinish s v, false)
  else
    (abNxt s.1 (endPattern v),
      s.2.1 || decide (v.letters 0 = some 1),
      s.2.2.1 && !(s.2.1 && decide (v.letters 0 = some 0)),
      if abMove s.1 (endPattern v) 1 then decide (v.letters 1 = some 0)
      else s.2.2.2)

private def abAction (s : ABState) (v : View (Fin 2) 2) : Action ABQ 2 :=
  (abCode (abUpdate s v), abMove s.1 (endPattern v))

/-- The finite control for the h = 1 case of Theorem 7. The table is
a singleton in every view; entries at halting states are immaterial
because Step requires a nonhalting source. -/
def anbnMachine : Machine (Fin 2) 2 ABQ where
  start := abCode (0, false, true, false)
  halt := fun p => abHalt (abCode.symm p)
  delta := fun p v => {abAction (abCode.symm p) v}

/-- There is exactly one raw action in every view. -/
theorem anbnMachine_deterministic : Deterministic anbnMachine := by
  intro p v a d ha hd
  change a ∈ ({abAction (abCode.symm p) v} : Finset (Action ABQ 2)) at ha
  change d ∈ ({abAction (abCode.symm p) v} : Finset (Action ABQ 2)) at hd
  exact (Finset.mem_singleton.mp ha).trans (Finset.mem_singleton.mp hd).symm

private theorem ab_update_ctl (s : ABState) (v : View (Fin 2) 2) :
    (abUpdate s v).1 = abNxt s.1 (endPattern v) := by
  cases he : endPattern v 0 with
  | false => simp [abUpdate, he]
  | true => simp [abUpdate, abNxt, he]

/-- Halting status, projected next control, and movement are functions
of the control and endmarker pattern alone. The action table is total,
and even on unrealizable views no head on an endmarker is moved. -/
theorem anbnMachine_oblivious : Oblivious anbnMachine := by
  refine ⟨3, fun p => (abCode.symm p).1, fun c => decide (c = 2),
    abNxt, abMove, ?_, ?_, ?_, ?_⟩
  · intro p
    change (abHalt (abCode.symm p)).isNone = !decide ((abCode.symm p).1 = 2)
    by_cases he : (abCode.symm p).1 = 2 <;> simp [abHalt, he]
  · intro p v a _ ha
    change a ∈ ({abAction (abCode.symm p) v} : Finset (Action ABQ 2)) at ha
    have he := Finset.mem_singleton.mp ha
    subst a
    change (abCode.symm (abCode (abUpdate (abCode.symm p) v))).1 =
      abNxt (abCode.symm p).1 (endPattern v) ∧
      abMove (abCode.symm p).1 (endPattern v) =
        abMove (abCode.symm p).1 (endPattern v)
    rw [Equiv.symm_apply_apply]
    exact ⟨ab_update_ctl (abCode.symm p) v, rfl⟩
  · intro p v _
    exact ⟨abAction (abCode.symm p) v, Finset.mem_singleton_self _⟩
  · intro p v i _ hm
    cases he : endPattern v i with
    | false => rfl
    | true => simp [abMove, he] at hm

/-- The padded trajectory, including rejected inputs, is data independent. -/
theorem anbnMachine_dataIndependent : DataIndependent false anbnMachine :=
  oblivious_dataIndependent (Fin 2) 2 ABQ anbnMachine
    anbnMachine_deterministic anbnMachine_oblivious

private theorem ab_bool_eq {a d : Bool} (h : (a = true) ↔ (d = true)) :
    a = d := by
  cases a <;> cases d <;> simp_all

private def abSeen (w : List (Fin 2)) (t : ℕ) : Prop :=
  ∃ i : ℕ, i < t ∧ w[i]? = some 1

private def abGood (w : List (Fin 2)) (t : ℕ) : Prop :=
  ∀ i j : ℕ, i < j → j < t → w[i]? = some 1 → w[j]? ≠ some 0

private def abSeenFlag (w : List (Fin 2)) (t : ℕ) : Bool := by
  classical
  exact decide (abSeen w t)

private def abGoodFlag (w : List (Fin 2)) (t : ℕ) : Bool := by
  classical
  exact decide (abGood w t)

private theorem ab_seen_true (w : List (Fin 2)) (t : ℕ) :
    abSeenFlag w t = true ↔ abSeen w t := by
  classical
  unfold abSeenFlag
  exact decide_eq_true_iff

private theorem ab_good_true (w : List (Fin 2)) (t : ℕ) :
    abGoodFlag w t = true ↔ abGood w t := by
  classical
  unfold abGoodFlag
  exact decide_eq_true_iff

private theorem ab_seen_zero (w : List (Fin 2)) : abSeenFlag w 0 = false := by
  classical
  simp [abSeenFlag, abSeen]

private theorem ab_good_zero (w : List (Fin 2)) : abGoodFlag w 0 = true := by
  apply (ab_good_true w 0).mpr
  intro i j hij hj
  omega

private theorem ab_seen_extend (w : List (Fin 2)) (t : ℕ) :
    abSeen w (t + 1) ↔ abSeen w t ∨ w[t]? = some 1 := by
  constructor
  · rintro ⟨i, hi, he⟩
    by_cases h : i < t
    · exact Or.inl ⟨i, h, he⟩
    · have hi' : i = t := by omega
      subst i
      exact Or.inr he
  · rintro (⟨i, hi, he⟩ | he)
    · exact ⟨i, by omega, he⟩
    · exact ⟨t, by omega, he⟩

/-- Appending one letter cannot repair an inversion; the only new
possible inversion has the appended letter as its second member. -/
private theorem ab_good_extend (w : List (Fin 2)) (t : ℕ) :
    abGood w (t + 1) ↔ abGood w t ∧ ¬ (abSeen w t ∧ w[t]? = some 0) := by
  constructor
  · intro h
    refine ⟨fun i j hij hj hi => h i j hij (by omega) hi, ?_⟩
    rintro ⟨⟨i, hi, hletter⟩, he⟩
    exact h i t hi (by omega) hletter he
  · rintro ⟨h, hnew⟩ i j hij hj hi he
    by_cases hlt : j < t
    · exact h i j hij hlt hi he
    · have hj' : j = t := by omega
      subst j
      exact hnew ⟨⟨i, hij, hi⟩, he⟩

private theorem ab_seen_succ (w : List (Fin 2)) (t : ℕ) :
    abSeenFlag w (t + 1) = (abSeenFlag w t || decide (w[t]? = some 1)) := by
  apply ab_bool_eq
  simp only [Bool.or_eq_true, ab_seen_true, decide_eq_true_eq]
  exact ab_seen_extend w t

private theorem ab_good_succ (w : List (Fin 2)) (t : ℕ) :
    abGoodFlag w (t + 1) =
      (abGoodFlag w t && !(abSeenFlag w t && decide (w[t]? = some 0))) := by
  classical
  apply ab_bool_eq
  rw [ab_good_true, ab_good_extend]
  by_cases hS : abSeen w t <;> by_cases hG : abGood w t <;>
    by_cases hL : w[t]? = some 0 <;>
    simp [abSeenFlag, abGoodFlag, hS, hG, hL]

private def abParity (t : ℕ) : Fin 3 := if t % 2 = 0 then 0 else 1

private def abLast (w : List (Fin 2)) (t : ℕ) : Bool :=
  if t / 2 = 0 then false else decide (w[t / 2 - 1]? = some 0)

private theorem ab_parity_zero_iff (t : ℕ) :
    abParity t = 0 ↔ t % 2 = 0 := by
  by_cases h : t % 2 = 0 <;> simp [abParity, h]

private theorem ab_parity_live (t : ℕ) : abParity t ≠ 2 := by
  by_cases h : t % 2 = 0 <;> simp [abParity, h]

private theorem ab_next_parity (t : ℕ) (e : Fin 2 → Bool) (he : e 0 = false) :
    abNxt (abParity t) e = abParity (t + 1) := by
  by_cases ht : t % 2 = 0
  · have ht' : (t + 1) % 2 ≠ 0 := by omega
    simp [abNxt, abParity, he, ht, ht']
  · have ht' : (t + 1) % 2 = 0 := by omega
    simp [abNxt, abParity, he, ht, ht']

private theorem ab_last_succ (w : List (Fin 2)) (t : ℕ) :
    abLast w (t + 1) =
      (if decide (t % 2 ≠ 0) then decide (w[t / 2]? = some 0) else abLast w t) := by
  by_cases h : t % 2 = 0
  · have hd : (t + 1) / 2 = t / 2 := by omega
    have hm : decide (t % 2 ≠ 0) = false := by simp [h]
    rw [hm]
    change abLast w (t + 1) = abLast w t
    unfold abLast
    rw [hd]
  · have hd : (t + 1) / 2 = t / 2 + 1 := by omega
    have hm : decide (t % 2 ≠ 0) = true := by simp [h]
    rw [hm]
    change abLast w (t + 1) = decide (w[t / 2]? = some 0)
    unfold abLast
    rw [hd]
    simp

private def abPos (p r : ℕ) : Fin 2 → ℕ :=
  fun i => if i = 0 then p else r

private def abPack (s : ABState) (p r : ℕ) : Config 2 ABQ :=
  ⟨abCode s, abPos p r⟩

private def abLiveState (w : List (Fin 2)) (t : ℕ) : ABState :=
  (abParity t, abSeenFlag w t, abGoodFlag w t, abLast w t)

/-- Canonical configuration after t ordinary fast-head transitions.
The slow head has left floor(t/2) cells, and its saved observation
comes from the last of those cells, if one exists. -/
private def abLive (w : List (Fin 2)) (t : ℕ) : Config 2 ABQ :=
  abPack (abLiveState w t) t (t / 2)

private def abAnswer (w : List (Fin 2)) : Bool :=
  abFinish (abLiveState w w.length) (observe false w (abLive w w.length))

private def abTerminal (w : List (Fin 2)) : Config 2 ABQ :=
  abPack (2, false, abAnswer w, false) w.length (w.length / 2)

private theorem ab_config_eq {c d : Config 2 ABQ}
    (hs : c.state = d.state) (hp : ∀ i, c.pos i = d.pos i) : c = d := by
  cases c with
  | mk s p =>
    cases d with
    | mk s' p' =>
      change s = s' at hs
      change ∀ i, p i = p' i at hp
      have he : p = p' := funext hp
      subst s'
      subst p'
      rfl

private theorem ab_pos_bound (p r L : ℕ) (hp : p ≤ L) (hr : r ≤ L) :
    ∀ i, abPos p r i ≤ L := by
  intro i
  unfold abPos
  split
  · exact hp
  · exact hr

private theorem ab_live_initial (w : List (Fin 2)) : abLive w 0 = initial anbnMachine := by
  have hs : abLiveState w 0 = (0, false, true, false) := by
    unfold abLiveState
    rw [ab_seen_zero, ab_good_zero]
    rfl
  change abPack (abLiveState w 0) 0 0 = initial anbnMachine
  rw [hs]
  refine ab_config_eq ?_ ?_
  · rfl
  · intro i
    change abPos 0 0 i = 0
    simp [abPos]

private theorem ab_live_halt (w : List (Fin 2)) (t : ℕ) :
    anbnMachine.halt (abLive w t).state = none := by
  change abHalt (abCode.symm (abCode (abLiveState w t))) = none
  rw [Equiv.symm_apply_apply]
  unfold abHalt
  exact if_neg (ab_parity_live t)

private theorem ab_terminal_halt (w : List (Fin 2)) :
    anbnMachine.halt (abTerminal w).state = some (abAnswer w) := by
  change abHalt (abCode.symm (abCode (2, false, abAnswer w, false))) = _
  rw [Equiv.symm_apply_apply]
  rfl

private theorem ab_live_fast (w : List (Fin 2)) (t : ℕ) :
    (observe false w (abLive w t)).letters 0 = w[t]? := rfl

private theorem ab_live_slow (w : List (Fin 2)) (t : ℕ) :
    (observe false w (abLive w t)).letters 1 = w[t / 2]? := rfl

private theorem ab_live_end_fast (w : List (Fin 2)) (t : ℕ) (ht : t < w.length) :
    endPattern (observe false w (abLive w t)) 0 = false := by
  change (w[t]?).isNone = false
  rw [getElem?_pos w t ht]
  rfl

private theorem ab_live_end_slow (w : List (Fin 2)) (t : ℕ) (ht : t < w.length) :
    endPattern (observe false w (abLive w t)) 1 = false := by
  change (w[t / 2]?).isNone = false
  rw [getElem?_pos w (t / 2) (by omega)]
  rfl

private theorem ab_live_move (w : List (Fin 2)) (t : ℕ) (ht : t < w.length) :
    abMove (abParity t) (endPattern (observe false w (abLive w t))) =
      fun i => if i = 0 then true else decide (t % 2 ≠ 0) := by
  have hf := ab_live_end_fast w t ht
  have hs := ab_live_end_slow w t ht
  funext i
  fin_cases i
  · change abMove (abParity t) (endPattern (observe false w (abLive w t))) 0 = true
    simp [abMove, hf]
  · change abMove (abParity t) (endPattern (observe false w (abLive w t))) 1 =
      decide (t % 2 ≠ 0)
    by_cases he : t % 2 = 0 <;> simp [abMove, hf, hs, abParity, he]

/-- The ordinary transition preserves the prefix invariant and saves
the slow letter precisely on a slow-head movement. -/
private theorem ab_live_update (w : List (Fin 2)) (t : ℕ) (ht : t < w.length) :
    abUpdate (abLiveState w t) (observe false w (abLive w t)) =
      abLiveState w (t + 1) := by
  let v := observe false w (abLive w t)
  have hf : endPattern v 0 = false := ab_live_end_fast w t ht
  have hn := ab_next_parity t (endPattern v) hf
  have hm : abMove (abParity t) (endPattern v) 1 = decide (t % 2 ≠ 0) :=
    congrFun (ab_live_move w t ht) (1 : Fin 2)
  have hfast : v.letters 0 = w[t]? := ab_live_fast w t
  have hslow : v.letters 1 = w[t / 2]? := ab_live_slow w t
  change abUpdate (abLiveState w t) v = _
  rw [abUpdate, hf]
  change (abNxt (abParity t) (endPattern v),
    abSeenFlag w t || decide (v.letters 0 = some 1),
    abGoodFlag w t && !(abSeenFlag w t && decide (v.letters 0 = some 0)),
    if abMove (abParity t) (endPattern v) 1 then decide (v.letters 1 = some 0)
      else abLast w t) =
    (abParity (t + 1), abSeenFlag w (t + 1), abGoodFlag w (t + 1), abLast w (t + 1))
  rw [hn, hfast, hslow, hm, ← ab_seen_succ w t, ← ab_good_succ w t, ← ab_last_succ w t]

private theorem ab_live_pos_update (w : List (Fin 2)) (t : ℕ) (ht : t < w.length) :
    ∀ i, (abLive w (t + 1)).pos i = (abLive w t).pos i +
      (abMove (abParity t) (endPattern (observe false w (abLive w t))) i).toNat := by
  intro i
  rw [ab_live_move w t ht]
  fin_cases i
  · rfl
  · change (t + 1) / 2 = t / 2 + (decide (t % 2 ≠ 0)).toNat
    by_cases h : t % 2 = 0
    · have hd : decide (t % 2 ≠ 0) = false := by simp [h]
      rw [hd]
      change (t + 1) / 2 = t / 2 + 0
      omega
    · have hd : decide (t % 2 ≠ 0) = true := by simp [h]
      rw [hd]
      change (t + 1) / 2 = t / 2 + 1
      omega

/-- A successful step from a packed state must use the unique action,
and its destination must obey the ordinary tape bounds. -/
private theorem ab_step_iff (w : List (Fin 2)) (s : ABState) (p r : ℕ)
    (d : Config 2 ABQ) :
    Step false anbnMachine w (abPack s p r) d ↔
      s.1 ≠ 2 ∧
      d.state = abCode (abUpdate s (observe false w (abPack s p r))) ∧
      (∀ i, d.pos i = abPos p r i +
        (abMove s.1 (endPattern (observe false w (abPack s p r))) i).toNat) ∧
      ∀ i, d.pos i ≤ w.length := by
  let v := observe false w (abPack s p r)
  have hh : anbnMachine.halt (abPack s p r).state = none ↔ s.1 ≠ 2 := by
    change abHalt (abCode.symm (abCode s)) = none ↔ s.1 ≠ 2
    rw [Equiv.symm_apply_apply]
    by_cases h : s.1 = 2 <;> simp [abHalt, h]
  have hd : anbnMachine.delta (abPack s p r).state v = {abAction s v} := by
    change ({abAction (abCode.symm (abCode s)) v} : Finset (Action ABQ 2)) = _
    rw [Equiv.symm_apply_apply]
  change (anbnMachine.halt (abPack s p r).state = none ∧
    ∃ a ∈ anbnMachine.delta (abPack s p r).state v,
      d.state = a.1 ∧ (∀ i, d.pos i = abPos p r i + (a.2 i).toNat) ∧
      ∀ i, d.pos i ≤ w.length) ↔ _
  rw [hh, hd]
  constructor
  · rintro ⟨h, a, ha, hstate, hpos, hb⟩
    have he := Finset.mem_singleton.mp ha
    subst a
    exact ⟨h, hstate, hpos, hb⟩
  · rintro ⟨h, hstate, hpos, hb⟩
    exact ⟨h, abAction s v, Finset.mem_singleton_self _, hstate, hpos, hb⟩

private theorem ab_live_step (w : List (Fin 2)) (t : ℕ) (ht : t < w.length) :
    Step false anbnMachine w (abLive w t) (abLive w (t + 1)) := by
  apply (ab_step_iff w (abLiveState w t) t (t / 2) (abLive w (t + 1))).mpr
  refine ⟨ab_parity_live t, ?_, ab_live_pos_update w t ht, ?_⟩
  · change abCode (abLiveState w (t + 1)) =
      abCode (abUpdate (abLiveState w t) (observe false w (abLive w t)))
    rw [ab_live_update w t ht]
  · exact ab_pos_bound (t + 1) ((t + 1) / 2) w.length (by omega) (by omega)

private theorem ab_terminal_end (w : List (Fin 2)) :
    endPattern (observe false w (abLive w w.length)) 0 = true := by
  change (w[w.length]?).isNone = true
  rw [getElem?_neg w w.length (by omega)]
  rfl

/-- The final observation is a genuine stationary transition. No move
is requested on the fast endmarker or on any other head. -/
private theorem ab_terminal_step (w : List (Fin 2)) :
    Step false anbnMachine w (abLive w w.length) (abTerminal w) := by
  have hf := ab_terminal_end w
  apply (ab_step_iff w (abLiveState w w.length) w.length (w.length / 2) (abTerminal w)).mpr
  refine ⟨ab_parity_live w.length, ?_, ?_, ?_⟩
  · change abCode (2, false, abAnswer w, false) =
      abCode (abUpdate (abLiveState w w.length) (observe false w (abLive w w.length)))
    rw [abUpdate, hf]
    rfl
  · intro i
    change abPos w.length (w.length / 2) i =
      abPos w.length (w.length / 2) i +
        (abMove (abParity w.length) (endPattern (observe false w (abLive w w.length))) i).toNat
    simp [abMove, hf]
  · exact ab_pos_bound w.length (w.length / 2) w.length le_rfl (by omega)

private theorem ab_step_unique (w : List (Fin 2)) (c d e : Config 2 ABQ)
    (hd : Step false anbnMachine w c d) (he : Step false anbnMachine w c e) : d = e := by
  obtain ⟨_, a, ha, hda, hdp, _⟩ := hd
  obtain ⟨_, a', ha', hea, hep, _⟩ := he
  have hh := anbnMachine_deterministic c.state (observe false w c) a a' ha ha'
  subst a'
  exact ab_config_eq (hda.trans hea.symm) (fun i => (hdp i).trans (hep i).symm)

private abbrev ABReach (w : List (Fin 2)) :=
  Relation.ReflTransGen (Step false anbnMachine w)

/-- Every canonical prefix is reachable. -/
private theorem ab_live_reach (w : List (Fin 2)) (t : ℕ) (ht : t ≤ w.length) :
    ABReach w (initial anbnMachine) (abLive w t) := by
  induction t with
  | zero =>
    rw [ab_live_initial]
  | succ t ih =>
    exact (ih (by omega)).tail (ab_live_step w t (by omega))

private theorem ab_terminal_reach (w : List (Fin 2)) :
    ABReach w (initial anbnMachine) (abTerminal w) :=
  (ab_live_reach w w.length le_rfl).tail (ab_terminal_step w)

/-- Conversely, every finite reachable configuration is either an
ordinary canonical prefix or the single final configuration. -/
private theorem ab_reach_cases (w : List (Fin 2)) (d : Config 2 ABQ)
    (hr : ABReach w (initial anbnMachine) d) :
    (∃ t, t ≤ w.length ∧ d = abLive w t) ∨ d = abTerminal w := by
  induction hr with
  | refl =>
    exact Or.inl ⟨0, Nat.zero_le _, (ab_live_initial w).symm⟩
  | tail _ hs ih =>
    rcases ih with ⟨t, ht, rfl⟩ | rfl
    · by_cases hlt : t < w.length
      · exact Or.inl ⟨t + 1, by omega, ab_step_unique w _ _ _ hs (ab_live_step w t hlt)⟩
      · have he : t = w.length := by omega
        subst t
        exact Or.inr (ab_step_unique w _ _ _ hs (ab_terminal_step w))
    · have hn := hs.1
      rw [ab_terminal_halt] at hn
      cases hn

private theorem ab_accepts_iff (w : List (Fin 2)) :
    Accepts false anbnMachine w ↔ abAnswer w = true := by
  constructor
  · rintro ⟨d, hr, ha⟩
    rcases ab_reach_cases w d hr with ⟨t, _, rfl⟩ | rfl
    · rw [ab_live_halt] at ha
      cases ha
    · rw [ab_terminal_halt] at ha
      exact Option.some.inj ha
  · intro h
    refine ⟨abTerminal w, ab_terminal_reach w, ?_⟩
    rw [ab_terminal_halt, h]

private theorem ab_last_true (w : List (Fin 2)) (t : ℕ) :
    abLast w t = true ↔ 0 < t / 2 ∧ w[t / 2 - 1]? = some 0 := by
  by_cases h : t / 2 = 0
  · simp [abLast, h]
  · have hp : 0 < t / 2 := by omega
    simp [abLast, h, hp]

/-- The final test has a direct statement in terms of input positions,
with no reference to the machine state encoding. -/
private theorem ab_answer_iff (w : List (Fin 2)) :
    abAnswer w = true ↔
      w.length % 2 = 0 ∧ abGood w w.length ∧ 0 < w.length / 2 ∧
      w[w.length / 2 - 1]? = some 0 ∧ w[w.length / 2]? = some 1 := by
  change (decide (abParity w.length = 0) && abGoodFlag w w.length &&
    abLast w w.length && decide ((observe false w (abLive w w.length)).letters 1 = some 1)) =
      true ↔ _
  simp only [Bool.and_eq_true, decide_eq_true_eq, ab_parity_zero_iff, ab_good_true,
    ab_last_true, ab_live_slow, and_assoc]

private theorem ab_letter_cases (w : List (Fin 2)) (i : ℕ) (hi : i < w.length) :
    w[i]? = some 0 ∨ w[i]? = some 1 := by
  have h : w[i] = 0 ∨ w[i] = 1 := by
    have aux (a : Fin 2) : a = 0 ∨ a = 1 := by
      fin_cases a <;> simp
    exact aux w[i]
  rw [getElem?_pos w i hi]
  rcases h with h | h
  · exact Or.inl (congrArg some h)
  · exact Or.inr (congrArg some h)

/-- Explicit indexed letters of an equal-block word. -/
private theorem ab_pair_word_cells (n i : ℕ) :
    (List.replicate n (0 : Fin 2) ++ List.replicate n 1)[i]? =
      if i < n then some 0 else if i < 2 * n then some 1 else none := by
  simp only [List.getElem?_append, List.length_replicate, List.getElem?_replicate]
  by_cases h : i < n
  · simp [h]
  · have he : i - n < n ↔ i < 2 * n := by omega
    simp [h, he]

private theorem ab_left_letter (w : List (Fin 2)) (n : ℕ) (hn : 0 < n)
    (hlen : w.length = 2 * n) (hg : abGood w w.length)
    (hlast : w[n - 1]? = some 0) (i : ℕ) (hi : i < n) :
    w[i]? = some 0 := by
  by_cases he : i = n - 1
  · subst i
    exact hlast
  · rcases ab_letter_cases w i (by omega) with ha | hb
    · exact ha
    · exact (hg i (n - 1) (by omega) (by omega) hb hlast).elim

private theorem ab_right_letter (w : List (Fin 2)) (n : ℕ) (_hlen : w.length = 2 * n)
    (hg : abGood w w.length) (hfirst : w[n]? = some 1)
    (i : ℕ) (hi : n ≤ i) (hj : i < w.length) :
    w[i]? = some 1 := by
  by_cases he : i = n
  · subst i
    exact hfirst
  · rcases ab_letter_cases w i hj with ha | hb
    · exact (hg n i (by omega) hj hfirst ha).elim
    · exact hb

/-- The midpoint observations, together with the absence of inversions,
force the word to be the concatenation of two equally long blocks. -/
private theorem ab_answer_sound (w : List (Fin 2)) (h : abAnswer w = true) :
    w ∈ langAnBn := by
  obtain ⟨heven, hg, hn, hl, hr⟩ := (ab_answer_iff w).mp h
  let n := w.length / 2
  have hlen : w.length = 2 * n := by
    change w.length = 2 * (w.length / 2)
    omega
  refine ⟨n, hn, ?_⟩
  apply List.ext_getElem?
  intro i
  rw [ab_pair_word_cells]
  by_cases hi : i < n
  · rw [if_pos hi]
    exact ab_left_letter w n hn hlen hg hl i hi
  · rw [if_neg hi]
    by_cases hj : i < w.length
    · rw [if_pos (show i < 2 * n by omega)]
      exact ab_right_letter w n hlen hg hr i (by omega) hj
    · rw [if_neg (show ¬ i < 2 * n by omega), getElem?_neg w i hj]

/-- Every nonempty equal-block word has the correct shape and the two
required midpoint observations. -/
private theorem ab_answer_complete (w : List (Fin 2)) (h : w ∈ langAnBn) :
    abAnswer w = true := by
  obtain ⟨n, hn, rfl⟩ := h
  let u := List.replicate n (0 : Fin 2) ++ List.replicate n 1
  have hlen : u.length = 2 * n := by
    change (List.replicate n (0 : Fin 2) ++ List.replicate n 1).length = _
    rw [List.length_append, List.length_replicate, List.length_replicate]
    omega
  have hhalf : u.length / 2 = n := by omega
  change abAnswer u = true
  apply (ab_answer_iff u).mpr
  refine ⟨by omega, ?_, by omega, ?_, ?_⟩
  · intro i j hij hj hi
    change (List.replicate n (0 : Fin 2) ++ List.replicate n 1)[i]? = some 1 at hi
    change (List.replicate n (0 : Fin 2) ++ List.replicate n 1)[j]? ≠ some 0
    rw [ab_pair_word_cells] at hi ⊢
    by_cases hit : i < n
    · rw [if_pos hit] at hi
      cases hi
    · have hjn : ¬ j < n := by omega
      rw [if_neg hjn, if_pos (show j < 2 * n by omega)]
      decide
  · rw [hhalf]
    change (List.replicate n (0 : Fin 2) ++ List.replicate n 1)[n - 1]? = some 0
    rw [ab_pair_word_cells, if_pos (show n - 1 < n by omega)]
  · rw [hhalf]
    change (List.replicate n (0 : Fin 2) ++ List.replicate n 1)[n]? = some 1
    rw [ab_pair_word_cells, if_neg (lt_irrefl n),
      if_pos (show n < 2 * n by omega)]

/-- The deterministic machine recognizes precisely a^n b^n for positive n. -/
theorem anbnMachine_language : language false anbnMachine = langAnBn := by
  ext w
  change Accepts false anbnMachine w ↔ w ∈ langAnBn
  rw [ab_accepts_iff]
  exact ⟨ab_answer_sound w, ab_answer_complete w⟩

/-- a^n b^n is recognized by a deterministic data-independent two-head machine. -/
theorem anbn_upper : anbnUpperStatement :=
  ⟨ABQ, anbnMachine, anbnMachine_deterministic,
    anbnMachine_dataIndependent, anbnMachine_language⟩

end

end Agafonov.MultiheadLanguage

#print axioms Agafonov.MultiheadLanguage.anbnMachine_deterministic
#print axioms Agafonov.MultiheadLanguage.anbnMachine_oblivious
#print axioms Agafonov.MultiheadLanguage.anbnMachine_dataIndependent
#print axioms Agafonov.MultiheadLanguage.anbnMachine_language
#print axioms Agafonov.MultiheadLanguage.anbn_upper
