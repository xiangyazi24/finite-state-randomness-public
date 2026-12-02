import Agafonov.MultiheadLanguage.Oblivious
import Mathlib.Data.List.Basic

/-!
# Oblivious control determines the head schedule

Ďuriš, Královič and Pardubská, “Tight hierarchy of data-independent
multi-head automata,” Journal of Computer and System Sciences 114 (2020),
Definition 2 and the proof of Theorem 8.

For two inputs of the same length, configurations at the same padded time
have the same head positions and the same projected control. The endmarker
pattern is therefore the same. Obliviousness fixes the next projected
control and every head movement, while its totality and endmarker condition
ensure that every nonhalting configuration has a legal step. Induction
through the padded runs gives the data-independent schedule.

The proof does not need determinism: the oblivious clauses synchronize the
projected control and positions even when several actions are available.
-/

namespace Agafonov.MultiheadLanguage

private theorem option_isNone_true_iff {α : Type} (o : Option α) :
    o.isNone = true ↔ o = none := by
  cases o <;> simp

private theorem bool_eq_of_true_iff {a b : Bool}
    (h : (a = true) ↔ (b = true)) : a = b := by
  cases a <;> cases b <;> simp_all

/-- Equal positions on equal-length words give the same endmarker pattern. -/
private theorem endPattern_observe_eq {α : Type} {k q : ℕ}
    {w w' : List α} {d d' : Config k q}
    (hlen : w.length = w'.length) (hpos : d.pos = d'.pos) :
    endPattern (observe false w d) = endPattern (observe false w' d') := by
  funext i
  change (w[d.pos i]?).isNone = (w'[d'.pos i]?).isNone
  apply bool_eq_of_true_iff
  simp only [option_isNone_true_iff, List.getElem?_eq_none_iff]
  rw [hlen, hpos]

/-- The halting status is determined by the projected control. -/
private theorem halt_none_iff_of_ctl {α : Type} {k q r : ℕ}
    (A : Machine α k q) (ctl : Fin q → Fin r) (fin : Fin r → Bool)
    (hfin : ∀ s, (A.halt s).isNone = !fin (ctl s))
    {s s' : Fin q} (hctl : ctl s = ctl s') :
    A.halt s = none ↔ A.halt s' = none := by
  have htrue :
      ((A.halt s).isNone = true) ↔ ((A.halt s').isNone = true) := by
    rw [hfin s, hfin s', hctl]
  simpa only [option_isNone_true_iff] using htrue

/-- A nonhalting configuration whose heads have not passed the endmarker
has an enabled step. The move/endmarker clause ensures that every moving
head advances to a position still within the input-plus-endmarker word. -/
private theorem exists_step_of_halt_none {α : Type} {k q r : ℕ}
    (A : Machine α k q) (ctl : Fin q → Fin r)
    (mv : Fin r → (Fin k → Bool) → (Fin k → Bool))
    (hnonempty : ∀ s v, A.halt s = none → (A.delta s v).Nonempty)
    (hmvact : ∀ s (v : View α k) (a : Action q k), A.halt s = none →
      a ∈ A.delta s v → a.2 = mv (ctl s) (endPattern v))
    (hmove : ∀ s (v : View α k) i, A.halt s = none →
      mv (ctl s) (endPattern v) i = true → endPattern v i = false)
    (w : List α) (d : Config k q)
    (hbound : ∀ i, d.pos i ≤ w.length)
    (hnone : A.halt d.state = none) :
    ∃ e, Step false A w d e := by
  cases hnonempty d.state (observe false w d) hnone with
  | intro a ha =>
    refine ⟨⟨a.1, fun i => d.pos i + (a.2 i).toNat⟩,
      hnone, a, ha, rfl, ?_, ?_⟩
    · intro i
      rfl
    · intro i
      by_cases hm : a.2 i = true
      · have hmv : mv (ctl d.state) (endPattern (observe false w d)) i = true := by
          rw [← hmvact d.state (observe false w d) a hnone ha]
          exact hm
        have hfalse := hmove d.state (observe false w d) i hnone hmv
        change (w[d.pos i]?).isNone = false at hfalse
        have hlt : d.pos i < w.length := by
          by_contra hnot
          have hnone' : w[d.pos i]? = none :=
            List.getElem?_eq_none_iff.mpr (Nat.le_of_not_gt hnot)
          simp [hnone'] at hfalse
        simpa [hm] using Nat.succ_le_of_lt hlt
      · simpa [hm] using hbound i

/-- A step is enabled exactly when the state is nonhalting, provided the
configuration satisfies the head-position invariant. -/
private theorem stepEnabled_iff_haltNone {α : Type} {k q r : ℕ}
    (A : Machine α k q) (ctl : Fin q → Fin r)
    (mv : Fin r → (Fin k → Bool) → (Fin k → Bool))
    (hnonempty : ∀ s v, A.halt s = none → (A.delta s v).Nonempty)
    (hmvact : ∀ s (v : View α k) (a : Action q k), A.halt s = none →
      a ∈ A.delta s v → a.2 = mv (ctl s) (endPattern v))
    (hmove : ∀ s (v : View α k) i, A.halt s = none →
      mv (ctl s) (endPattern v) i = true → endPattern v i = false)
    (w : List α) (d : Config k q)
    (hbound : ∀ i, d.pos i ≤ w.length) :
    (∃ e, Step false A w d e) ↔ A.halt d.state = none := by
  constructor
  · intro hex
    cases hex with
    | intro e he => exact he.1
  · exact exists_step_of_halt_none A ctl mv hnonempty hmvact hmove w d hbound

/-- Any two steps from alike configurations lead to alike configurations.
Their actions may differ, but their projected next control and movement
vector are fixed by the common control and endmarker pattern. -/
private theorem step_successors_alike {α : Type} {k q r : ℕ}
    (A : Machine α k q) (ctl : Fin q → Fin r)
    (nxt : Fin r → (Fin k → Bool) → Fin r)
    (mv : Fin r → (Fin k → Bool) → (Fin k → Bool))
    (hobstep : ∀ s (v : View α k) (a : Action q k), A.halt s = none →
      a ∈ A.delta s v →
        ctl a.1 = nxt (ctl s) (endPattern v) ∧
          a.2 = mv (ctl s) (endPattern v))
    {w w' : List α} {d d' e e' : Config k q}
    (hlen : w.length = w'.length)
    (hctl : ctl d.state = ctl d'.state) (hpos : d.pos = d'.pos)
    (hs : Step false A w d e) (hs' : Step false A w' d' e') :
    ctl e.state = ctl e'.state ∧ e.pos = e'.pos := by
  rcases hs with ⟨hhalt, a, ha, hstate, hpositions, _⟩
  rcases hs' with ⟨hhalt', a', ha', hstate', hpositions', _⟩
  have hend := endPattern_observe_eq hlen hpos
  have haction := hobstep d.state (observe false w d) a hhalt ha
  have haction' := hobstep d'.state (observe false w' d') a' hhalt' ha'
  have hctlNext : ctl e.state = ctl e'.state := by
    calc
      ctl e.state = ctl a.1 := congrArg ctl hstate
      _ = nxt (ctl d.state) (endPattern (observe false w d)) := haction.1
      _ = nxt (ctl d'.state) (endPattern (observe false w' d')) := by
        rw [hctl, hend]
      _ = ctl a'.1 := haction'.1.symm
      _ = ctl e'.state := congrArg ctl (Eq.symm hstate')
  have hmoveEq : a.2 = a'.2 := by
    calc
      a.2 = mv (ctl d.state) (endPattern (observe false w d)) := haction.2
      _ = mv (ctl d'.state) (endPattern (observe false w' d')) := by
        rw [hctl, hend]
      _ = a'.2 := haction'.2.symm
  have hposNext : e.pos = e'.pos := by
    funext i
    calc
      e.pos i = d.pos i + (a.2 i).toNat := hpositions i
      _ = d'.pos i + (a'.2 i).toNat := by
        rw [hpos, congrFun hmoveEq i]
      _ = e'.pos i := (hpositions' i).symm
  exact ⟨hctlNext, hposNext⟩

/-- Every configuration in a padded run keeps every head at or before
the endmarker. -/
private theorem paddedReach_pos_le {α : Type} {k q : ℕ}
    (A : Machine α k q) (w : List α) :
    ∀ {t : ℕ} {d : Config k q},
      PaddedReach false A w t d → ∀ i, d.pos i ≤ w.length := by
  intro t
  induction t with
  | zero =>
      intro d hd i
      simp only [PaddedReach] at hd
      cases hd
      simp [initial]
  | succ t ih =>
      intro d hd i
      rcases hd with ⟨e, he, hnext⟩
      rcases hnext with hs | ⟨rfl, _⟩
      · rcases hs with ⟨_, _, _, _, _, hbound⟩
        exact hbound i
      · exact ih he i

/-- Two padded runs on words of equal length have the same projected
control and the same positions at every common time. -/
private theorem paddedReach_positions_unique {α : Type} {k q r : ℕ}
    (A : Machine α k q) (ctl : Fin q → Fin r) (fin : Fin r → Bool)
    (nxt : Fin r → (Fin k → Bool) → Fin r)
    (mv : Fin r → (Fin k → Bool) → (Fin k → Bool))
    (hfin : ∀ s, (A.halt s).isNone = !fin (ctl s))
    (hobstep : ∀ s (v : View α k) (a : Action q k), A.halt s = none →
      a ∈ A.delta s v →
        ctl a.1 = nxt (ctl s) (endPattern v) ∧
          a.2 = mv (ctl s) (endPattern v))
    (hnonempty : ∀ s v, A.halt s = none → (A.delta s v).Nonempty)
    (hmove : ∀ s (v : View α k) i, A.halt s = none →
      mv (ctl s) (endPattern v) i = true → endPattern v i = false)
    {w w' : List α} (hlen : w.length = w'.length) :
    ∀ {t : ℕ} {d d' : Config k q},
      PaddedReach false A w t d →
      PaddedReach false A w' t d' →
      ctl d.state = ctl d'.state ∧ d.pos = d'.pos := by
  intro t
  induction t with
  | zero =>
      intro d d' hd hd'
      simp only [PaddedReach] at hd hd'
      cases hd
      cases hd'
      exact ⟨rfl, rfl⟩
  | succ t ih =>
      intro d d' hd hd'
      rcases hd with ⟨e, he, hnext⟩
      rcases hd' with ⟨e', he', hnext'⟩
      have hpre := ih he he'
      have hbound : ∀ i, e.pos i ≤ w.length := paddedReach_pos_le A w he
      have hbound' : ∀ i, e'.pos i ≤ w'.length := paddedReach_pos_le A w' he'
      have hhalt := halt_none_iff_of_ctl A ctl fin hfin hpre.1
      by_cases hn : A.halt e.state = none
      · have hmvact : ∀ s (v : View α k) (a : Action q k), A.halt s = none →
            a ∈ A.delta s v → a.2 = mv (ctl s) (endPattern v) :=
          fun s v a h1 h2 => (hobstep s v a h1 h2).2
        have hex := (stepEnabled_iff_haltNone A ctl mv hnonempty hmvact hmove
          w e hbound).2 hn
        have hex' := (stepEnabled_iff_haltNone A ctl mv hnonempty hmvact hmove
          w' e' hbound').2 (hhalt.mp hn)
        cases hex with
        | intro f hf =>
          cases hex' with
          | intro f' hf' =>
            have hcur : Step false A w e d := by
              rcases hnext with hs | ⟨_, hno⟩
              · exact hs
              · exact (hno f hf).elim
            have hcur' : Step false A w' e' d' := by
              rcases hnext' with hs | ⟨_, hno⟩
              · exact hs
              · exact (hno f' hf').elim
            exact step_successors_alike A ctl nxt mv hobstep
              hlen hpre.1 hpre.2 hcur hcur'
      · have hno : ∀ f, ¬ Step false A w e f := by
          intro f hf
          exact hn hf.1
        have hno' : ∀ f, ¬ Step false A w' e' f := by
          intro f hf
          exact hn (hhalt.mpr hf.1)
        have hdeq : d = e := by
          rcases hnext with hs | ⟨heq, _⟩
          · exact (hno d hs).elim
          · exact heq
        have hdeq' : d' = e' := by
          rcases hnext' with hs | ⟨heq, _⟩
          · exact (hno' d' hs).elim
          · exact heq
        rw [hdeq, hdeq']
        exact hpre

/-- An oblivious deterministic machine without sensing is data independent. -/
theorem oblivious_dataIndependent : obliviousStatement := by
  intro α k q A _hdet hobl
  rcases hobl with ⟨r, ctl, fin, nxt, mv, hfin, hobstep, hnonempty, hmove⟩
  classical
  let f : ℕ → ℕ → Fin k → ℕ := fun n t i =>
    if h : ∃ p : List α × Config k q,
        p.1.length = n ∧ PaddedReach false A p.1 t p.2 then
      (Classical.choose h).2.pos i
    else 0
  refine ⟨f, ?_⟩
  intro w t d hd i
  have hex : ∃ p : List α × Config k q,
      p.1.length = w.length ∧ PaddedReach false A p.1 t p.2 :=
    ⟨(w, d), rfl, hd⟩
  have hp := Classical.choose_spec hex
  have hsame := paddedReach_positions_unique A ctl fin nxt mv
    hfin hobstep hnonempty hmove hp.1 hp.2 hd
  simp only [f, dif_pos hex]
  exact (congrFun hsame.2 i).symm

end Agafonov.MultiheadLanguage

#print axioms Agafonov.MultiheadLanguage.oblivious_dataIndependent
