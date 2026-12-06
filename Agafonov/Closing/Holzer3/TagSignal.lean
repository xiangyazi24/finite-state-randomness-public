module
public import Agafonov.Closing.Holzer3.LiveScheduleCorrectness
@[expose] public section

/-!
# Signalling a unique accepted input tag by a spare head

Holzer (2002), Definition 1 and Theorem 8. A synchronized verifier is
augmented with a stationary spare head at its first input cell. On
a blocked final configuration it takes one extra step, using the
first bit to choose the spare head's motion, and then blocks.
-/

namespace Agafonov.Closing.Holzer3

open Agafonov.Holzer

noncomputable section

variable {k q : ℕ}

/-- The tag is the first bit with false as the empty-word default. -/
def signalWordTag (w : List Bool) : Bool := w.getD 0 false

/-- All accepted words of any one length have the same tag, but there
may be many accepted words of that tag, or no accepted words. -/
def SignalTagUnique (M : HolzerMachine Bool k q) : Prop :=
  ∀ w v : List Bool, w.length=v.length →
    HolzerUniformAccepts M w → HolzerUniformAccepts M v →
    signalWordTag w=signalWordTag v

/-- Lift a numerical configuration with a stationary spare head. -/
def signalLift (c : Fin q × (Fin k → ℕ)) :
    Fin (q+1) × (Fin (k+1) → ℕ) :=
  (c.1.castSucc, Fin.snoc c.2 1)

/-- The extra step moves only the spare head, to position 2 on tag
true and position 1 on tag false. -/
def signalNumerical (w : List Bool) (c : Fin q × (Fin k → ℕ)) :
    Fin (q+1) × (Fin (k+1) → ℕ) :=
  (Fin.last q,Fin.snoc c.2 (if signalWordTag w then 2 else 1))

/-- The original observation tuple is the initial segment of the
lifted tuple. -/
theorem signalView_init (n : ℕ) (w : List Bool) (p : Fin k → ℕ) :
    Fin.init (refView n w (Fin.snoc p 1)) = refView n w p := by
  funext i
  simp [Fin.init,refView,Fin.snoc_castSucc]

/-- The stationary spare head observes the tag of the word. -/
theorem signalView_last (w : List Bool) (p : Fin k → ℕ) :
    refView w.length w (Fin.snoc p 1) (Fin.last k) = .letter true ↔
      signalWordTag w = true := by
  cases w with
  | nil => simp [refView,signalWordTag]
  | cons b w =>
      cases b <;> simp [refView,signalWordTag]

/-- A genuine action lifts by appending a stationary direction. -/
def signalLiftAction (a : HolzerAction k q) : HolzerAction (k+1) (q+1) :=
  (a.1.castSucc,Fin.snoc a.2 .stay)

/-- The one extra motion is determined by the physical observation
of the spare head, with the other heads stationary. -/
def signalEmitAction (v : HolzerView Bool (k+1)) : HolzerAction (k+1) (q+1) :=
  (Fin.last q,Fin.snoc (fun _ : Fin k => .stay)
    (if v (Fin.last k) = .letter true then .right else .stay))

/-- The augmented finite table, specified as its only possible
enabled action. The added terminal state has no successor. -/
def signalAction (M : HolzerMachine Bool k q) (s : Fin (q+1))
    (v : HolzerView Bool (k+1)) : Option (HolzerAction (k+1) (q+1)) :=
  if hs : s.val<q then
    match act0 M ⟨s.val,hs⟩ (Fin.init v) with
    | some a => some (signalLiftAction a)
    | none => if (⟨s.val,hs⟩ : Fin q) ∈ M.final then some (signalEmitAction v) else none
  else none

/-- The physical machine has one extra head and one extra state. -/
def signalMachine (M : HolzerMachine Bool k q) : HolzerMachine Bool (k+1) (q+1) where
  start := M.start.castSucc
  final := {Fin.last q}
  instruction := fun s v => match signalAction M s v with
    | none => ∅
    | some a => {a}

/-- Original legal actions remain legal when the new head stays. -/
theorem signalLift_legal (v : HolzerView Bool (k+1)) (a : HolzerAction k q)
    (ha : HolzerLegal (Fin.init v) a.2) : HolzerLegal v (signalLiftAction a).2 := by
  intro j
  induction j using Fin.lastCases with
  | last => simp [signalLiftAction]
  | cast i => simpa [signalLiftAction,Fin.init] using ha i

/-- The signal action is always legal, including at the right marker
where the spare head stays rather than moving right. -/
theorem signalEmit_legal (v : HolzerView Bool (k+1)) :
    HolzerLegal v (signalEmitAction (q := q) v).2 := by
  intro j
  induction j using Fin.lastCases with
  | cast i => simp [signalEmitAction]
  | last =>
      by_cases h : v (Fin.last k)=.letter true
      · simp [signalEmitAction,h]
      · simp [signalEmitAction,h]

/-- Every selected action of the augmented table is legal. -/
theorem signalAction_legal (M : HolzerMachine Bool k q) (s : Fin (q+1))
    (v : HolzerView Bool (k+1)) (a : HolzerAction (k+1) (q+1))
    (ha : signalAction M s v=some a) : HolzerLegal v a.2 := by
  unfold signalAction at ha
  split at ha
  · rename_i hs
    cases h : act0 M ⟨s.val,hs⟩ (Fin.init v) with
    | none =>
        rw [h] at ha
        change (if (⟨s.val,hs⟩ : Fin q) ∈ M.final then
          some (signalEmitAction v) else none) = some a at ha
        by_cases hf : (⟨s.val,hs⟩ : Fin q) ∈ M.final
        · rw [ite_eq_left hf] at ha
          have he := Option.some.inj ha
          subst a
          exact signalEmit_legal v
        · rw [ite_eq_right hf] at ha
          cases ha
    | some b =>
        rw [h] at ha
        change some (signalLiftAction b) = some a at ha
        have he := Option.some.inj ha
        subst a
        exact signalLift_legal v b (act0_enabled M h).2
  · cases ha

/-- The physical table is deterministic independently of unreachable
entries. -/
theorem signalMachine_det (M : HolzerMachine Bool k q) :
    HolzerDeterministic (signalMachine M).instruction := by
  intro s v a b ha hb
  have ha' := ha.1
  have hb' := hb.1
  cases h : signalAction M s v with
  | none => simp [signalMachine,h] at ha'
  | some c =>
      have h1 : a=c := by simpa [signalMachine,h] using ha'
      have h2 : b=c := by simpa [signalMachine,h] using hb'
      exact h1.trans h2.symm

/-- Numerical execution uses exactly the action specified by the
signal table. -/
theorem signalMachine_act (M : HolzerMachine Bool k q) (s : Fin (q+1))
    (v : HolzerView Bool (k+1)) :
    act0 (signalMachine M) s v=signalAction M s v := by
  cases h : signalAction M s v with
  | none =>
      unfold act0
      have hnone : ¬ ∃ a, HolzerEnabled (signalMachine M).instruction s v a := by
        rintro ⟨a,ha⟩
        have hm := ha.1
        simp [signalMachine,h] at hm
      rw [dite_eq_right hnone]
  | some a =>
      apply act0_eq_some _ (signalMachine_det M)
      exact ⟨by simp [signalMachine,h],signalAction_legal M s v a h⟩

/-- Before the verifier blocks, one numerical step commutes with the
lift that keeps the spare head stationary. -/
theorem signalStep_lift (M : HolzerMachine Bool k q) (n : ℕ) (w : List Bool)
    (c : Fin q × (Fin k → ℕ)) (a : HolzerAction k q)
    (ha : act0 M c.1 (refView n w c.2)=some a) :
    refStep (signalMachine M) n w (signalLift c) =
      signalLift (refStep M n w c) := by
  have hact : act0 (signalMachine M) (signalLift c).1
      (refView n w (signalLift c).2)=some (signalLiftAction a) := by
    rw [signalMachine_act]
    simp [signalAction,signalLift,c.1.isLt,signalView_init,ha]
  unfold refStep
  rw [hact,ha]
  simp only [signalLiftAction,signalLift]
  congr 1
  funext i
  induction i using Fin.lastCases with
  | last => simp [dirCode]
  | cast j => simp

/-- A blocking original configuration emits exactly when it is final. -/
theorem signalAction_at_block (M : HolzerMachine Bool k q) (n : ℕ) (w : List Bool)
    (c : Fin q × (Fin k → ℕ))
    (hb : act0 M c.1 (refView n w c.2)=none) :
    act0 (signalMachine M) (signalLift c).1 (refView n w (signalLift c).2) =
      if c.1 ∈ M.final then some (signalEmitAction (refView n w (signalLift c).2))
      else none := by
  rw [signalMachine_act]
  by_cases hf : c.1 ∈ M.final <;>
    simp [signalAction,signalLift,c.1.isLt,signalView_init,hb,hf]

/-- At a blocked final configuration, the additional numerical step
copies all other positions and writes the tag into the spare position. -/
theorem signalStep_emit (M : HolzerMachine Bool k q) (w : List Bool)
    (c : Fin q × (Fin k → ℕ))
    (hb : act0 M c.1 (refView w.length w c.2)=none) (hf : c.1 ∈ M.final) :
    refStep (signalMachine M) w.length w (signalLift c)=signalNumerical w c := by
  unfold refStep
  rw [signalAction_at_block M w.length w c hb,ite_eq_left hf]
  simp only [signalNumerical,signalEmitAction,signalLift]
  congr 1
  funext i
  induction i using Fin.lastCases with
  | cast j => simp [dirCode]
  | last =>
      simp only [Fin.snoc_last]
      by_cases h : signalWordTag w=true
      · have hv := (signalView_last w c.2).mpr h
        simp [dirCode,h,hv]
      · have hv : ¬ refView w.length w (Fin.snoc c.2 1) (Fin.last k) = .letter true :=
          fun hv => h ((signalView_last w c.2).mp hv)
        simp [dirCode,h,hv]

/-- In the added state the physical machine blocks. -/
theorem signalNumerical_blocked (M : HolzerMachine Bool k q) (w : List Bool)
    (c : Fin q × (Fin k → ℕ)) :
    act0 (signalMachine M) (signalNumerical w c).1
      (refView w.length w (signalNumerical w c).2)=none := by
  rw [signalMachine_act]
  simp [signalNumerical,signalAction]

/-- The numerical augmented run agrees with the lifted verifier run
all the way through the original blocked endpoint. -/
theorem signalRun_lift (M : HolzerMachine Bool k q) (w : List Bool) (T : ℕ)
    (hn : ∀ t<T, ¬ RefBlocked M w.length w t) :
    ∀ t≤T, refRun (signalMachine M) w.length w t =
      signalLift (refRun M w.length w t) := by
  intro t
  induction t with
  | zero =>
      intro _
      rw [refRun_zero,refRun_zero]
      unfold refInit signalLift signalMachine
      congr 1
      funext i
      induction i using Fin.lastCases <;> simp
  | succ t ih =>
      intro ht
      have hb := hn t (by omega)
      unfold RefBlocked at hb
      obtain ⟨a,ha⟩ : ∃ a, act0 M (refRun M w.length w t).1
          (refView w.length w (refRun M w.length w t).2)=some a := by
        cases h : act0 M (refRun M w.length w t).1
            (refView w.length w (refRun M w.length w t).2) with
        | none => exact absurd h hb
        | some a => exact ⟨a,rfl⟩
      rw [refRun_succ,refRun_succ,ih (by omega),signalStep_lift M _ _ _ a ha]

/-- An accepting verifier run reaches the signal configuration at
one additional transition. -/
theorem signalRun_emit (M : HolzerMachine Bool k q) (w : List Bool) (T : ℕ)
    (hn : ∀ t<T, ¬ RefBlocked M w.length w t)
    (hb : RefBlocked M w.length w T) (hf : (refRun M w.length w T).1 ∈ M.final) :
    refRun (signalMachine M) w.length w (T+1) =
      signalNumerical w (refRun M w.length w T) := by
  rw [refRun_succ,signalRun_lift M w T hn T le_rfl]
  exact signalStep_emit M w _ hb hf

/-- If the verifier is blocked outside its final set, the augmented
machine blocks at the same time. -/
theorem signalRun_nonfinal_blocked (M : HolzerMachine Bool k q) (w : List Bool) (T : ℕ)
    (hn : ∀ t<T, ¬ RefBlocked M w.length w t)
    (hb : RefBlocked M w.length w T) (hf : (refRun M w.length w T).1 ∉ M.final) :
    RefBlocked (signalMachine M) w.length w T := by
  unfold RefBlocked
  rw [signalRun_lift M w T hn T le_rfl,signalAction_at_block M _ _ _ hb,ite_eq_right hf]

/-- Every word of a synchronized verifier is blocked in the augmented
machine by one step after the verifier's blocking time. -/
theorem signalRun_blocked_after (M : HolzerMachine Bool k q) (w : List Bool) (T : ℕ)
    (hn : ∀ t<T, ¬ RefBlocked M w.length w t) (hb : RefBlocked M w.length w T) :
    RefBlocked (signalMachine M) w.length w (T+1) := by
  by_cases hf : (refRun M w.length w T).1 ∈ M.final
  · unfold RefBlocked
    rw [signalRun_emit M w T hn hb hf]
    exact signalNumerical_blocked M w _
  · exact (refRun_frozen (signalMachine M) (signalRun_nonfinal_blocked M w T hn hb hf) 1).2

end

end Agafonov.Closing.Holzer3
