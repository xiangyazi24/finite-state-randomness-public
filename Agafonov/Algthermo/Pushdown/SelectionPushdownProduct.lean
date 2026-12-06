module
public import Agafonov.Algthermo.CounterSelectionProduct
@[expose] public section

/-!
# Finite betting annotations of pushdown selectors

The selector stack and its transition table are preserved.
The finite annotation consists of the betting state and an optional
decision already evaluated at the beginning of the current read rank.

Theorem 8.2.
-/

namespace Agafonov.Algthermo.Pushdown

open Agafonov.Algthermo.Storage Agafonov.Algthermo Agafonov
open scoped BigOperators Classical
noncomputable section

abbrev pdSelectionAnnotation (P : PushdownSelector) (Q : Type) :=
  Fin P.states × Q × Option Bool

def pdSelectionAnnotationEquiv (P : PushdownSelector)
    (Q : Type) [Fintype Q] :
    pdSelectionAnnotation P Q ≃ Fin (Fintype.card (pdSelectionAnnotation P Q)) :=
  Fintype.equivFin _

def pdSelectionDecision (P : PushdownSelector)
    (p : Fin P.states) (v : Fin P.symbols) (f : Option Bool) : Bool :=
  if P.timing = .early then f.getD (P.keep p v) else P.keep p v

def pdSelectionAnnotationStep {Q : Type} (P : PushdownSelector)
    (next : Q → Bit → Q) (s : pdSelectionAnnotation P Q)
    (v : Fin P.symbols) (a : Option Bit) (p : Fin P.states) :
    pdSelectionAnnotation P Q :=
  match a with
  | none => (p,s.2.1,if P.timing = .early then
      some (pdSelectionDecision P s.1 v s.2.2) else none)
  | some b => (p,if pdSelectionDecision P s.1 v s.2.2 then
      next s.2.1 b else s.2.1,none)

def pdSelectionTable {Q : Type} [Fintype Q]
    (P : PushdownSelector) (next : Q → Bit → Q)
    (s : Fin (Fintype.card (pdSelectionAnnotation P Q)))
    (v : Fin P.symbols) (a : Option Bit) :
    Option (Fin (Fintype.card (pdSelectionAnnotation P Q)) × List (Fin P.symbols)) :=
  let e := pdSelectionAnnotationEquiv P Q
  let q := e.symm s
  (P.table q.1 v a).map (fun z =>
    (e (pdSelectionAnnotationStep P next q v a z.1),z.2))

theorem pdSelectionTable_isSome {Q : Type} [Fintype Q]
    (P : PushdownSelector) (next : Q → Bit → Q)
    (s : Fin (Fintype.card (pdSelectionAnnotation P Q)))
    (v : Fin P.symbols) (a : Option Bit) :
    (pdSelectionTable P next s v a).isSome =
      (P.table ((pdSelectionAnnotationEquiv P Q).symm s).1 v a).isSome := by
  simp only [pdSelectionTable, Option.isSome_map]

/-- Early timing retains the original starting gate even if its stack
initialization or rank-zero run takes silent steps. -/
def pdSelectionInitialFlag (P : PushdownSelector) : Option Bool :=
  if P.timing = .early then some (P.keep P.start.state P.start.top) else none

/-- Encode the finite annotation into the pushdown controller's
finite state set. No additional stack cell or machine step is used. -/
def pdSelectionGambler {Q : Type} [Fintype Q]
    (P : PushdownSelector) (initial : Q) (next : Q → Bit → Q)
    (W : Q → Wager) : PushdownGambler where
  states := Fintype.card (pdSelectionAnnotation P Q)
  symbols := P.symbols
  start := ⟨pdSelectionAnnotationEquiv P Q (P.start.state,initial,pdSelectionInitialFlag P),P.start.top,P.start.tail⟩
  table := pdSelectionTable P next
  exclusive := by
    intro s v h b
    rw [pdSelectionTable_isSome] at h
    unfold pdSelectionTable
    dsimp only
    simp only [P.exclusive _ _ h b, Option.map_none]
  timing := P.timing
  start_late := by
    intro h
    change (pdSelectionTable P next
      (pdSelectionAnnotationEquiv P Q (P.start.state,initial,pdSelectionInitialFlag P)) P.start.top none).isSome = false
    rw [pdSelectionTable_isSome,Equiv.symm_apply_apply]
    exact P.start_late h
  bet := fun s v =>
    let q := (pdSelectionAnnotationEquiv P Q).symm s
    if pdSelectionDecision P q.1 v q.2.2 then W q.2.1 else selectionFairWager

def pdSelectionLift {Q : Type} [Fintype Q] (P : PushdownSelector)
    (c : P.toPushdown.Config) (q : Q) (f : Option Bool) :
    StackConfig (Fin (Fintype.card (pdSelectionAnnotation P Q))) (Fin P.symbols) :=
  ⟨pdSelectionAnnotationEquiv P Q (c.state,q,f),c.top,c.tail⟩

def pdSelectionProject {Q : Type} [Fintype Q] (P : PushdownSelector)
    (c : StackConfig (Fin (Fintype.card (pdSelectionAnnotation P Q))) (Fin P.symbols)) :
    P.toPushdown.Config :=
  ⟨((pdSelectionAnnotationEquiv P Q).symm c.state).1,c.top,c.tail⟩

theorem pdSelectionProject_lift {Q : Type} [Fintype Q]
    (P : PushdownSelector) (c : P.toPushdown.Config) (q : Q) (f : Option Bool) :
    pdSelectionProject (Q:=Q) P (pdSelectionLift P c q f) = c := by
  cases c
  unfold pdSelectionProject pdSelectionLift
  rw [Equiv.symm_apply_apply]

theorem pdSelectionLift_project {Q : Type} [Fintype Q]
    (P : PushdownSelector)
    (c : StackConfig (Fin (Fintype.card (pdSelectionAnnotation P Q))) (Fin P.symbols)) :
    ∃ q : Q, ∃ f : Option Bool,
      pdSelectionLift P (pdSelectionProject (Q:=Q) P c) q f = c := by
  rcases c with ⟨s,v,l⟩
  let e := pdSelectionAnnotationEquiv P Q
  refine ⟨(e.symm s).2.1,(e.symm s).2.2,?_⟩
  change (⟨e ((e.symm s).1,(e.symm s).2.1,(e.symm s).2.2),v,l⟩ :
    StackConfig _ _) = ⟨s,v,l⟩
  rw [show ((e.symm s).1,(e.symm s).2.1,(e.symm s).2.2) = e.symm s from rfl,
    e.apply_symm_apply]

theorem pdSelectionGambler_silent {Q : Type} [Fintype Q]
    (P : PushdownSelector) (initial : Q) (next : Q → Bit → Q)
    (W : Q → Wager) (c : P.toPushdown.Config) (q : Q) (f : Option Bool) :
    (pdSelectionGambler P initial next W).toPushdown.control.silent
      (pdSelectionLift P c q f) = P.toPushdown.control.silent c := by
  change (pdSelectionTable P next (pdSelectionAnnotationEquiv P Q (c.state,q,f))
    c.top none).isSome = (P.table c.state c.top none).isSome
  rw [pdSelectionTable_isSome,Equiv.symm_apply_apply]

def pdSelectionLiftStep {Q : Type} [Fintype Q]
    (P : PushdownSelector) (next : Q → Bit → Q)
    (c d : P.toPushdown.Config) (q : Q) (f : Option Bool) (a : Option Bit) :
    StackConfig (Fin (Fintype.card (pdSelectionAnnotation P Q))) (Fin P.symbols) :=
  ⟨pdSelectionAnnotationEquiv P Q
    (pdSelectionAnnotationStep P next (c.state,q,f) c.top a d.state),d.top,d.tail⟩

/-- A table entry determines the stack replacement even for a silent step. -/
private theorem selectionAdvance_of_table (M : Pushdown) (c : M.Config)
    (a : Option Bit) (z : Fin M.states) (l : List (Fin M.symbols))
    (ht : M.table c.state c.top a = some (z,l)) :
    M.control.advance c a =
      (match l ++ c.tail with
       | [] => none
       | v :: u => some (StackConfig.mk z v u)) := by
  exact congrArg
    (fun entry : Option (Fin M.states × List (Fin M.symbols)) => do
      let (q', replacement) ← entry
      match replacement ++ c.tail with
      | [] => none
      | v :: u => some (StackConfig.mk q' v u)) ht

theorem selectionAdvance_of_missing (M : Pushdown) (c : M.Config)
    (a : Option Bit) (ht : M.table c.state c.top a = none) :
    M.control.advance c a = none := by
  simp [Agafonov.Algthermo.Storage.Pushdown.control,ht]

theorem selectionAdvance_of_nil (M : Pushdown) (c : M.Config)
    (a : Option Bit) (z : Fin M.states) (l : List (Fin M.symbols))
    (ht : M.table c.state c.top a = some (z,l))
    (hstack : l ++ c.tail = []) :
    M.control.advance c a = none := by
  rw [selectionAdvance_of_table M c a z l ht]
  simp only [hstack]

theorem selectionAdvance_of_cons (M : Pushdown) (c : M.Config)
    (a : Option Bit) (z : Fin M.states) (l : List (Fin M.symbols))
    (v : Fin M.symbols) (u : List (Fin M.symbols))
    (ht : M.table c.state c.top a = some (z,l))
    (hstack : l ++ c.tail = v :: u) :
    M.control.advance c a = some ⟨z,v,u⟩ := by
  rw [selectionAdvance_of_table M c a z l ht]
  simp only [hstack]

theorem pdSelectionGambler_advance {Q : Type} [Fintype Q]
    (P : PushdownSelector) (initial : Q) (next : Q → Bit → Q)
    (W : Q → Wager) (c : P.toPushdown.Config) (q : Q) (f : Option Bool)
    (a : Option Bit) :
    (pdSelectionGambler P initial next W).toPushdown.control.advance
      (pdSelectionLift P c q f) a =
      (P.toPushdown.control.advance c a).map
        (fun d => pdSelectionLiftStep P next c d q f a) := by
  let G := pdSelectionGambler P initial next W
  let C := pdSelectionLift P c q f
  let g : P.toPushdown.Config → G.toPushdown.Config :=
    fun d => pdSelectionLiftStep P next c d q f a
  change G.toPushdown.control.advance C a =
    (P.toPushdown.control.advance c a).map g
  cases ht : P.table c.state c.top a with
  | none =>
    have htG : G.table C.state C.top a = none := by
      change pdSelectionTable P next (pdSelectionAnnotationEquiv P Q (c.state,q,f)) c.top a = none
      simp only [pdSelectionTable,Equiv.symm_apply_apply,ht,Option.map_none]
    have hG := selectionAdvance_of_missing G.toPushdown C a htG
    have hP := selectionAdvance_of_missing P.toPushdown c a ht
    exact hG.trans (congrArg (fun e : Option P.toPushdown.Config => e.map g) hP).symm
  | some out =>
    obtain ⟨p,l⟩ := out
    let z := pdSelectionAnnotationEquiv P Q
      (pdSelectionAnnotationStep P next (c.state,q,f) c.top a p)
    have htG : G.table C.state C.top a = some (z,l) := by
      change pdSelectionTable P next (pdSelectionAnnotationEquiv P Q (c.state,q,f)) c.top a = _
      unfold pdSelectionTable
      dsimp only
      rw [Equiv.symm_apply_apply,ht]
      rfl
    cases hl : l ++ c.tail with
    | nil =>
      have hstack : @List.append (Fin G.symbols) l C.tail = [] := hl
      have hG := selectionAdvance_of_nil G.toPushdown C a z l htG hstack
      have hP := selectionAdvance_of_nil P.toPushdown c a p l ht hl
      exact hG.trans (congrArg (fun e : Option P.toPushdown.Config => e.map g) hP).symm
    | cons v u =>
      have hstack : @List.append (Fin G.symbols) l C.tail = v :: u := hl
      have hG := selectionAdvance_of_cons G.toPushdown C a z l v u htG hstack
      have hP := selectionAdvance_of_cons P.toPushdown c a p l v u ht hl
      exact hG.trans (congrArg (fun e : Option P.toPushdown.Config => e.map g) hP).symm

theorem pdSelectionLiftStep_project {Q : Type} [Fintype Q]
    (P : PushdownSelector) (next : Q → Bit → Q)
    (c d : P.toPushdown.Config) (q : Q) (f : Option Bool) (a : Option Bit) :
    pdSelectionProject (Q:=Q) P (pdSelectionLiftStep P next c d q f a) = d := by
  cases d
  unfold pdSelectionProject pdSelectionLiftStep
  rw [Equiv.symm_apply_apply]
  cases a <;> rfl

theorem pdSelectionGambler_bet {Q : Type} [Fintype Q]
    (P : PushdownSelector) (initial : Q) (next : Q → Bit → Q)
    (W : Q → Wager) (c : P.toPushdown.Config) (q : Q) (f : Option Bool) :
    (pdSelectionGambler P initial next W).bet (pdSelectionLift P c q f).state c.top =
      if pdSelectionDecision P c.state c.top f then W q else selectionFairWager := by
  change (let a := (pdSelectionAnnotationEquiv P Q).symm (pdSelectionAnnotationEquiv P Q (c.state,q,f))
    if pdSelectionDecision P a.1 c.top a.2.2 then W a.2.1 else selectionFairWager) = _
  rw [Equiv.symm_apply_apply]

/-- Projecting a compiled trace recovers the selector trace at the
same machine time, including undefined transitions. -/
theorem pdSelectionGambler_trace {Q : Type} [Fintype Q]
    (P : PushdownSelector) (initial : Q) (next : Q → Bit → Q)
    (W : Q → Wager) (w : Word) :
    ∀ t, ((pdSelectionGambler P initial next W).toPushdown.control.trace w t).map
      (fun cr => (pdSelectionProject (Q:=Q) P cr.1,cr.2)) =
        P.toPushdown.control.trace w t := by
  let G := pdSelectionGambler P initial next W
  let M := P.toPushdown.control
  let A := G.toPushdown.control
  let π := pdSelectionProject (Q:=Q) P
  change ∀ t,(A.trace w t).map (fun cr => (π cr.1,cr.2))=M.trace w t
  have hs (c : G.toPushdown.Config) : A.silent c=M.silent (π c) := by
    obtain ⟨q,f,h⟩ := pdSelectionLift_project (Q:=Q) P c
    calc
      _ = A.silent (pdSelectionLift P (π c) q f) := congrArg A.silent h.symm
      _ = _ := pdSelectionGambler_silent P initial next W (π c) q f
  have ha (c : G.toPushdown.Config) (a : Option Bit) :
      (A.advance c a).map π=M.advance (π c) a := by
    obtain ⟨q,f,h⟩ := pdSelectionLift_project (Q:=Q) P c
    calc
      _ = (A.advance (pdSelectionLift P (π c) q f) a).map π :=
        congrArg (fun z => (A.advance z a).map π) h.symm
      _ = ((M.advance (π c) a).map
          (fun d => pdSelectionLiftStep P next (π c) d q f a)).map π :=
        congrArg (fun z => z.map π)
          (pdSelectionGambler_advance P initial next W (π c) q f a)
      _ = _ := by
        cases hd : M.advance (π c) a with
        | none => rfl
        | some d =>
            change some (π (pdSelectionLiftStep P next (π c) d q f a))=some d
            exact congrArg some (pdSelectionLiftStep_project P next (π c) d q f a)
  intro t
  induction t with
  | zero =>
      change some (pdSelectionProject (Q:=Q) P
        (pdSelectionLift P M.initial initial (pdSelectionInitialFlag P)),0)=some (M.initial,0)
      rw [pdSelectionProject_lift]
  | succ t ih =>
      cases ht : A.trace w t with
      | none =>
          have hM : M.trace w t=none := by simpa [ht] using ih.symm
          simp [Control.trace,ht,hM]
      | some cr =>
          rcases cr with ⟨c,r⟩
          have hM : M.trace w t=some (π c,r) := by simpa [ht] using ih.symm
          cases hsil : A.silent c with
          | true =>
              have hm : M.silent (π c)=true := (hs c).symm.trans hsil
              cases hA : A.advance c none with
              | none =>
                  have H : M.advance (π c) none=none :=
                    (ha c none).symm.trans
                      ((congrArg (fun o => o.map π) hA).trans (Option.map_none π))
                  simp [Control.trace,ht,hM,hsil,hm,hA,H]
              | some d =>
                  have H : M.advance (π c) none=some (π d) :=
                    (ha c none).symm.trans
                      ((congrArg (fun o => o.map π) hA).trans (Option.map_some d π))
                  simp [Control.trace,ht,hM,hsil,hm,hA,H]
          | false =>
              have hm : M.silent (π c)=false := (hs c).symm.trans hsil
              cases hb : w[r]? with
              | none => simp [Control.trace,ht,hM,hsil,hm,hb]
              | some b =>
                  cases hA : A.advance c (some b) with
                  | none =>
                      have H : M.advance (π c) (some b)=none :=
                        (ha c (some b)).symm.trans
                          ((congrArg (fun o => o.map π) hA).trans (Option.map_none π))
                      simp [Control.trace,ht,hM,hsil,hm,hb,hA,H]
                  | some d =>
                      have H : M.advance (π c) (some b)=some (π d) :=
                        (ha c (some b)).symm.trans
                          ((congrArg (fun o => o.map π) hA).trans (Option.map_some d π))
                      simp [Control.trace,ht,hM,hsil,hm,hb,hA,H]

/-- The product controller satisfies the same uniform silent bound
as the selector, on every finite word. -/
theorem pdSelectionGambler_bounded {Q : Type} [Fintype Q]
    (P : PushdownSelector) (initial : Q) (next : Q → Bit → Q)
    (W : Q → Wager) {B : ℕ} (hB : P.toPushdown.control.Bounded B) :
    (pdSelectionGambler P initial next W).toPushdown.control.Bounded B := by
  intro w t n c d r hc hd
  have h₁ := pdSelectionGambler_trace P initial next W w t
  have h₂ := pdSelectionGambler_trace P initial next W w (t+n)
  rw [hc] at h₁
  rw [hd] at h₂
  exact hB w t n (pdSelectionProject (Q:=Q) P c)
    (pdSelectionProject (Q:=Q) P d) r h₁.symm h₂.symm

/-- The selector and product have identical snapshot candidates
at every read rank and either timing convention. -/
theorem pdSelectionGambler_atSnapshot {Q : Type} [Fintype Q]
    (P : PushdownSelector) (initial : Q) (next : Q → Bit → Q)
    (W : Q → Wager) (τ : Timing) (w : Word) (r t : ℕ) :
    (pdSelectionGambler P initial next W).toPushdown.control.atSnapshot τ w r t ↔
      P.toPushdown.control.atSnapshot τ w r t := by
  let G := pdSelectionGambler P initial next W
  let A := G.toPushdown.control
  let M := P.toPushdown.control
  let π := pdSelectionProject (Q:=Q) P
  change A.atSnapshot τ w r t ↔ M.atSnapshot τ w r t
  have H := pdSelectionGambler_trace P initial next W w t
  change (A.trace w t).map (fun cr => (π cr.1,cr.2))=M.trace w t at H
  have hs (c : G.toPushdown.Config) : A.silent c=M.silent (π c) := by
    obtain ⟨q,f,h⟩ := pdSelectionLift_project (Q:=Q) P c
    calc
      _ = A.silent (pdSelectionLift P (π c) q f) := congrArg A.silent h.symm
      _ = _ := pdSelectionGambler_silent P initial next W (π c) q f
  constructor
  · rintro ⟨c,hc,hstable⟩
    rw [hc] at H
    refine ⟨π c,H.symm,?_⟩
    intro hτ
    rw [← hs c]
    exact hstable hτ
  · rintro ⟨c,hc,hstable⟩
    cases hA : A.trace w t with
    | none =>
        rw [hA,hc] at H
        cases H
    | some cr =>
        rcases cr with ⟨d,s⟩
        rw [hA,hc] at H
        have he : (π d,s)=(c,r) := Option.some.inj H
        have hr : s=r := congrArg Prod.snd he
        have hπ : π d=c := congrArg Prod.fst he
        refine ⟨d,?_,?_⟩
        · rw [← hr]
          exact hA
        · intro hτ
          rw [hs d,hπ]
          exact hstable hτ

theorem pdSelectionGambler_time {Q : Type} [Fintype Q]
    (P : PushdownSelector) (initial : Q) (next : Q → Bit → Q)
    (W : Q → Wager) (τ : Timing) (w : Word) (r : ℕ) :
    (pdSelectionGambler P initial next W).toPushdown.control.time τ w r =
      P.toPushdown.control.time τ w r := by
  have H :
      (pdSelectionGambler P initial next W).toPushdown.control.atSnapshot τ w r =
        P.toPushdown.control.atSnapshot τ w r :=
    funext (fun t => propext (pdSelectionGambler_atSnapshot P initial next W τ w r t))
  unfold Control.time
  rw [H]

end
end Agafonov.Algthermo.Pushdown
