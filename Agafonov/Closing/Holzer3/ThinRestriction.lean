module
public import Agafonov.Closing.Holzer3.TagSignal
@[expose] public section

/-!
# Sequential head-machine restriction

Holzer (2002), Definition 1 and Theorem 8. A verifier and a second
deterministic machine use disjoint head groups. Only a blocked final
verifier configuration transfers to the second machine; every other
blocked verifier configuration rejects.
-/

namespace Agafonov.Closing.Holzer3

open Agafonov.Holzer

noncomputable section

variable {k l q r : ℕ}

/-- First-group index in a disjoint head or state sum. -/
def thinLeftIndex (l : ℕ) (i : Fin k) : Fin (k+l) :=
  ⟨i.val,by have := i.isLt; omega⟩

/-- Second-group index in a disjoint head or state sum. -/
def thinRightIndex (k : ℕ) (i : Fin l) : Fin (k+l) :=
  ⟨k+i.val,by have := i.isLt; omega⟩

/-- Append tuples on the two disjoint groups. -/
def thinAppend {α : Type} (f : Fin k → α) (g : Fin l → α) (i : Fin (k+l)) : α :=
  if h : i.val<k then f ⟨i.val,h⟩ else g ⟨i.val-k,by have := i.isLt; omega⟩

/-- Restrict the appended tuple to its first group. -/
theorem thinAppend_left {α : Type} (f : Fin k → α) (g : Fin l → α) (i : Fin k) :
    thinAppend f g (thinLeftIndex l i)=f i := by
  simp [thinAppend,thinLeftIndex,i.isLt]

/-- Restrict the appended tuple to its second group. -/
theorem thinAppend_right {α : Type} (f : Fin k → α) (g : Fin l → α) (i : Fin l) :
    thinAppend f g (thinRightIndex k i)=g i := by
  have h : ¬ k+i.val<k := by omega
  simp [thinAppend,thinRightIndex,h]

/-- Every index belongs to one of the disjoint groups. -/
theorem thinIndex_cases (i : Fin (k+l)) :
    (∃ j : Fin k, i=thinLeftIndex l j) ∨
      (∃ j : Fin l, i=thinRightIndex k j) := by
  by_cases h : i.val<k
  · exact Or.inl ⟨⟨i.val,h⟩,Fin.ext rfl⟩
  · have hl : i.val-k<l := by have := i.isLt; omega
    refine Or.inr ⟨⟨i.val-k,hl⟩,Fin.ext ?_⟩
    change i.val=k+(i.val-k)
    omega

/-- Observation tuple of the first group. -/
def thinViewLeft (v : HolzerView Bool (k+l)) : HolzerView Bool k :=
  fun i => v (thinLeftIndex l i)

/-- Observation tuple of the second group. -/
def thinViewRight (v : HolzerView Bool (k+l)) : HolzerView Bool l :=
  fun i => v (thinRightIndex k i)

/-- Observations commute with the first-group restriction. -/
theorem thinViewLeft_ref (n : ℕ) (w : List Bool) (p : Fin k → ℕ) (z : Fin l → ℕ) :
    thinViewLeft (refView n w (thinAppend p z))=refView n w p := by
  funext i
  unfold thinViewLeft refView
  rw [thinAppend_left]

/-- Observations commute with the second-group restriction. -/
theorem thinViewRight_ref (n : ℕ) (w : List Bool) (p : Fin k → ℕ) (z : Fin l → ℕ) :
    thinViewRight (refView n w (thinAppend p z))=refView n w z := by
  funext i
  unfold thinViewRight refView
  rw [thinAppend_right]

/-- Appending two legal movement vectors is legal on the disjoint
head groups. -/
theorem thinAppend_legal (v : HolzerView Bool (k+l)) (m : Fin k → HolzerDir)
    (d : Fin l → HolzerDir) (hm : HolzerLegal (thinViewLeft v) m)
    (hd : HolzerLegal (thinViewRight v) d) : HolzerLegal v (thinAppend m d) := by
  intro i
  rcases thinIndex_cases i with ⟨j,hj⟩ | ⟨j,hj⟩
  · rw [hj,thinAppend_left]
    exact hm j
  · rw [hj,thinAppend_right]
    exact hd j

/-- Stationary movements are always legal. -/
theorem thinStay_legal (v : HolzerView Bool k) : HolzerLegal v (fun _ => .stay) := by
  intro i
  simp

/-- Lift a verifier action, leaving all second-group heads fixed. -/
def thinLeftAction (a : HolzerAction k q) : HolzerAction (k+l) (q+r) :=
  (thinLeftIndex r a.1,thinAppend a.2 (fun _ : Fin l => .stay))

/-- Lift a second-machine action, leaving all verifier heads fixed. -/
def thinRightAction (a : HolzerAction l r) : HolzerAction (k+l) (q+r) :=
  (thinRightIndex q a.1,thinAppend (fun _ : Fin k => .stay) a.2)

/-- The handoff itself is one stationary action into the second
machine's initial state. -/
def thinHandoff (A : HolzerMachine Bool l r) : HolzerAction (k+l) (q+r) :=
  (thinRightIndex q A.start,fun _ => .stay)

/-- The second phase begins only when the verifier blocks final.
The table contains a single action or no action. -/
def thinAction (V : HolzerMachine Bool k q) (A : HolzerMachine Bool l r)
    (s : Fin (q+r)) (v : HolzerView Bool (k+l)) : Option (HolzerAction (k+l) (q+r)) :=
  if hs : s.val<q then
    match act0 V ⟨s.val,hs⟩ (thinViewLeft v) with
    | some a => some (thinLeftAction a)
    | none => if (⟨s.val,hs⟩ : Fin q) ∈ V.final then some (thinHandoff A) else none
  else
    (act0 A ⟨s.val-q,by have := s.isLt; omega⟩ (thinViewRight v)).map thinRightAction

/-- Deterministic physical machine implementing the sequential test.
Only second-phase final states accept. -/
def thinMachine (V : HolzerMachine Bool k q) (A : HolzerMachine Bool l r) :
    HolzerMachine Bool (k+l) (q+r) where
  start := thinLeftIndex r V.start
  final := Finset.univ.filter (fun s => ∃ a ∈ A.final, s=thinRightIndex q a)
  instruction := fun s v => match thinAction V A s v with
    | none => ∅
    | some a => {a}

/-- Every selected action is legal. -/
theorem thinAction_legal (V : HolzerMachine Bool k q) (A : HolzerMachine Bool l r)
    (s : Fin (q+r)) (v : HolzerView Bool (k+l)) (a : HolzerAction (k+l) (q+r))
    (ha : thinAction V A s v=some a) : HolzerLegal v a.2 := by
  unfold thinAction at ha
  by_cases hs : s.val<q
  · rw [dite_eq_left hs] at ha
    cases h : act0 V ⟨s.val,hs⟩ (thinViewLeft v) with
    | none =>
        rw [h] at ha
        change (if (⟨s.val,hs⟩ : Fin q) ∈ V.final then some (thinHandoff A) else none)=some a at ha
        by_cases hf : (⟨s.val,hs⟩ : Fin q) ∈ V.final
        · rw [ite_eq_left hf] at ha
          have he := Option.some.inj ha
          subst a
          exact thinStay_legal v
        · rw [ite_eq_right hf] at ha
          cases ha
    | some b =>
        rw [h] at ha
        change some (thinLeftAction b)=some a at ha
        have he := Option.some.inj ha
        subst a
        exact thinAppend_legal v b.2 _ (act0_enabled V h).2 (thinStay_legal _)
  · rw [dite_eq_right hs] at ha
    have hi : s.val-q<r := by have := s.isLt; omega
    cases h : act0 A ⟨s.val-q,hi⟩ (thinViewRight v) with
    | none =>
        rw [h] at ha
        cases ha
    | some b =>
        rw [h] at ha
        change some (thinRightAction b)=some a at ha
        have he := Option.some.inj ha
        subst a
        exact thinAppend_legal v _ b.2 (thinStay_legal _) (act0_enabled A h).2

/-- The entire finite table is deterministic, not merely its
reachable fragment. -/
theorem thinMachine_det (V : HolzerMachine Bool k q) (A : HolzerMachine Bool l r) :
    HolzerDeterministic (thinMachine V A).instruction := by
  intro s v a b ha hb
  have ha' := ha.1
  have hb' := hb.1
  cases h : thinAction V A s v with
  | none => simp [thinMachine,h] at ha'
  | some c =>
      have h1 : a=c := by simpa [thinMachine,h] using ha'
      have h2 : b=c := by simpa [thinMachine,h] using hb'
      exact h1.trans h2.symm

/-- The numerical selected action agrees exactly with the table. -/
theorem thinMachine_act (V : HolzerMachine Bool k q) (A : HolzerMachine Bool l r)
    (s : Fin (q+r)) (v : HolzerView Bool (k+l)) :
    act0 (thinMachine V A) s v=thinAction V A s v := by
  cases h : thinAction V A s v with
  | none =>
      unfold act0
      have hn : ¬ ∃ a, HolzerEnabled (thinMachine V A).instruction s v a := by
        rintro ⟨a,ha⟩
        have hm := ha.1
        simp [thinMachine,h] at hm
      rw [dite_eq_right hn]
  | some a =>
      apply act0_eq_some _ (thinMachine_det V A)
      exact ⟨by simp [thinMachine,h],thinAction_legal V A s v a h⟩

/-- The verifier phase keeps the second group at the first cell. -/
def thinLiftLeft (c : Fin q × (Fin k → ℕ)) : Fin (q+r) × (Fin (k+l) → ℕ) :=
  (thinLeftIndex r c.1,thinAppend c.2 (fun _ : Fin l => 1))

/-- The second phase keeps the completed verifier positions fixed. -/
def thinLiftRight (p : Fin k → ℕ) (c : Fin r × (Fin l → ℕ)) :
    Fin (q+r) × (Fin (k+l) → ℕ) :=
  (thinRightIndex q c.1,thinAppend p c.2)

/-- A verifier step lifts as expected when it is enabled. -/
theorem thinStep_left (V : HolzerMachine Bool k q) (A : HolzerMachine Bool l r)
    (n : ℕ) (w : List Bool) (c : Fin q × (Fin k → ℕ)) (a : HolzerAction k q)
    (ha : act0 V c.1 (refView n w c.2)=some a) :
    refStep (thinMachine V A) n w (thinLiftLeft c) =
      thinLiftLeft (refStep V n w c) := by
  have hact : act0 (thinMachine V A) (thinLiftLeft (r:=r) (l:=l) c).1
      (refView n w (thinLiftLeft (r:=r) (l:=l) c).2)=some (thinLeftAction a) := by
    rw [thinMachine_act]
    simp [thinAction,thinLiftLeft,thinLeftIndex,c.1.isLt,thinViewLeft_ref,ha]
  unfold refStep
  rw [hact,ha]
  simp only [thinLeftAction,thinLiftLeft]
  congr 1
  funext i
  rcases thinIndex_cases i with ⟨j,hj⟩ | ⟨j,hj⟩
  · rw [hj]
    simp [thinAppend_left]
  · rw [hj]
    simp [thinAppend_right,dirCode]

/-- A blocked verifier action is a handoff precisely in its final set. -/
theorem thinAction_left_block (V : HolzerMachine Bool k q) (A : HolzerMachine Bool l r)
    (n : ℕ) (w : List Bool) (c : Fin q × (Fin k → ℕ))
    (hb : act0 V c.1 (refView n w c.2)=none) :
    act0 (thinMachine V A) (thinLiftLeft (r:=r) (l:=l) c).1
      (refView n w (thinLiftLeft (r:=r) (l:=l) c).2) =
      if c.1∈V.final then some (thinHandoff A) else none := by
  rw [thinMachine_act]
  by_cases hf : c.1 ∈ V.final <;>
    simp [thinAction,thinLiftLeft,thinLeftIndex,c.1.isLt,thinViewLeft_ref,hb,hf]

/-- A successful handoff starts the second machine at its ordinary
initial configuration. -/
theorem thinStep_handoff (V : HolzerMachine Bool k q) (A : HolzerMachine Bool l r)
    (n : ℕ) (w : List Bool) (c : Fin q × (Fin k → ℕ))
    (hb : act0 V c.1 (refView n w c.2)=none) (hf : c.1∈V.final) :
    refStep (thinMachine V A) n w (thinLiftLeft c) =
      thinLiftRight c.2 (refInit A) := by
  unfold refStep
  rw [thinAction_left_block V A n w c hb,ite_eq_left hf]
  simp only [thinHandoff,thinLiftLeft,thinLiftRight,refInit]
  congr 1

/-- In the second phase, the selected action is precisely the lifted
second-machine action. -/
theorem thinAction_right (V : HolzerMachine Bool k q) (A : HolzerMachine Bool l r)
    (n : ℕ) (w : List Bool) (p : Fin k → ℕ) (c : Fin r × (Fin l → ℕ)) :
    act0 (thinMachine V A) (thinLiftRight (q:=q) p c).1
      (refView n w (thinLiftRight (q:=q) p c).2) =
      (act0 A c.1 (refView n w c.2)).map thinRightAction := by
  rw [thinMachine_act]
  have hs : ¬ q+c.1.val<q := by omega
  simp [thinAction,thinLiftRight,thinRightIndex,hs,thinViewRight_ref]

/-- Every numerical second-machine step, including padding after a
block, preserves the completed verifier coordinates. -/
theorem thinStep_right (V : HolzerMachine Bool k q) (A : HolzerMachine Bool l r)
    (n : ℕ) (w : List Bool) (p : Fin k → ℕ) (c : Fin r × (Fin l → ℕ)) :
    refStep (thinMachine V A) n w (thinLiftRight p c) =
      thinLiftRight p (refStep A n w c) := by
  unfold refStep
  rw [thinAction_right V A n w p c]
  cases h : act0 A c.1 (refView n w c.2) with
  | none => rfl
  | some a =>
      simp only [Option.map_some,thinRightAction,thinLiftRight]
      congr 1
      funext i
      rcases thinIndex_cases i with ⟨j,hj⟩ | ⟨j,hj⟩
      · rw [hj]
        simp [thinAppend_left,dirCode]
      · rw [hj]
        simp [thinAppend_right]

end

end Agafonov.Closing.Holzer3
