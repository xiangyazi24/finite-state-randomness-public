import Agafonov.Algthermo.CounterSelectionClock
import Agafonov.Algthermo.CounterFiniteState

/-!
# Finite betting annotations of counter selectors

The selector counter vector and its transition table are preserved.
The finite annotation consists of the betting state and an optional
decision already evaluated at the beginning of the current read rank.
-/

namespace Agafonov.Algthermo.Storage

open scoped BigOperators Classical
noncomputable section

abbrev SelectionAnnotation {m : ℕ} (P : CounterSelector m) (Q : Type) :=
  Fin P.states × Q × Option Bool

def selectionAnnotationEquiv {m : ℕ} (P : CounterSelector m)
    (Q : Type) [Fintype Q] :
    SelectionAnnotation P Q ≃ Fin (Fintype.card (SelectionAnnotation P Q)) :=
  Fintype.equivFin _

def selectionRememberedDecision {m : ℕ} (P : CounterSelector m)
    (p : Fin P.states) (v : Fin m → Bool) (f : Option Bool) : Bool :=
  if P.timing = .early then f.getD (P.keep p v) else P.keep p v

def selectionAnnotationStep {m : ℕ} {Q : Type} (P : CounterSelector m)
    (next : Q → Bit → Q) (s : SelectionAnnotation P Q)
    (v : Fin m → Bool) (a : Option Bit) (p : Fin P.states) :
    SelectionAnnotation P Q :=
  match a with
  | none => (p,s.2.1,if P.timing = .early then
      some (selectionRememberedDecision P s.1 v s.2.2) else none)
  | some b => (p,if selectionRememberedDecision P s.1 v s.2.2 then
      next s.2.1 b else s.2.1,none)

def selectionCounterTable {m : ℕ} {Q : Type} [Fintype Q]
    (P : CounterSelector m) (next : Q → Bit → Q)
    (s : Fin (Fintype.card (SelectionAnnotation P Q)))
    (v : Fin m → Bool) (a : Option Bit) :
    Option (Fin (Fintype.card (SelectionAnnotation P Q)) × (Fin m → ℤ)) :=
  let e := selectionAnnotationEquiv P Q
  let q := e.symm s
  (P.table q.1 v a).map (fun z =>
    (e (selectionAnnotationStep P next q v a z.1),z.2))

private theorem selectionTable_isSome {m : ℕ} {Q : Type} [Fintype Q]
    (P : CounterSelector m) (next : Q → Bit → Q)
    (s : Fin (Fintype.card (SelectionAnnotation P Q)))
    (v : Fin m → Bool) (a : Option Bit) :
    (selectionCounterTable P next s v a).isSome =
      (P.table ((selectionAnnotationEquiv P Q).symm s).1 v a).isSome := by
  simp only [selectionCounterTable, Option.isSome_map]

def selectionFairWager : Wager where
  weight := fun _ => 1/2
  nonneg := by intro _; norm_num
  total := by norm_num [Fin.sum_univ_two]

/-- Encode the finite annotation into the counter controller's
finite state set. No additional counter or machine step is used. -/
def selectionCounterGambler {m : ℕ} {Q : Type} [Fintype Q]
    (P : CounterSelector m) (initial : Q) (next : Q → Bit → Q)
    (W : Q → Wager) : CounterGambler m where
  states := Fintype.card (SelectionAnnotation P Q)
  start := selectionAnnotationEquiv P Q (P.start,initial,none)
  bound := P.bound
  bound_pos := P.bound_pos
  table := selectionCounterTable P next
  exclusive := by
    intro s v h b
    rw [selectionTable_isSome] at h
    unfold selectionCounterTable
    dsimp only
    simp only [P.exclusive _ _ h b, Option.map_none]
  increments := by
    intro s v a t u h i
    cases ht : P.table ((selectionAnnotationEquiv P Q).symm s).1 v a with
    | none => simp [selectionCounterTable,ht] at h
    | some out =>
        rcases out with ⟨p,y⟩
        have H : y=u := by
          have E : (selectionAnnotationEquiv P Q (selectionAnnotationStep P next
              ((selectionAnnotationEquiv P Q).symm s) v a p),y)=(t,u) := by
            simpa [selectionCounterTable,ht] using h
          exact congrArg Prod.snd E
        rw [← H]
        exact P.increments _ _ _ _ _ ht i
  timing := P.timing
  start_late := by
    intro h
    change (selectionCounterTable P next
      (selectionAnnotationEquiv P Q (P.start,initial,none)) (signs (fun _ => 0)) none).isSome = false
    rw [selectionTable_isSome,Equiv.symm_apply_apply]
    exact P.start_late h
  bet := fun s v =>
    let q := (selectionAnnotationEquiv P Q).symm s
    if P.keep q.1 v then W q.2.1 else selectionFairWager

def selectionLift {m : ℕ} {Q : Type} [Fintype Q]
    (P : CounterSelector m) (c : Fin P.states × (Fin m → ℕ))
    (q : Q) (f : Option Bool) :
    Fin (Fintype.card (SelectionAnnotation P Q)) × (Fin m → ℕ) :=
  (selectionAnnotationEquiv P Q (c.1,q,f),c.2)

def selectionProject {m : ℕ} {Q : Type} [Fintype Q]
    (P : CounterSelector m)
    (c : Fin (Fintype.card (SelectionAnnotation P Q)) × (Fin m → ℕ)) :
    Fin P.states × (Fin m → ℕ) :=
  (((selectionAnnotationEquiv P Q).symm c.1).1,c.2)

theorem selectionProject_lift {m : ℕ} {Q : Type} [Fintype Q]
    (P : CounterSelector m) (c : Fin P.states × (Fin m → ℕ))
    (q : Q) (f : Option Bool) :
    selectionProject (Q:=Q) P (selectionLift P c q f) = c := by
  rcases c with ⟨p,v⟩
  unfold selectionProject selectionLift
  rw [Equiv.symm_apply_apply]

theorem selectionLift_project {m : ℕ} {Q : Type} [Fintype Q]
    (P : CounterSelector m)
    (c : Fin (Fintype.card (SelectionAnnotation P Q)) × (Fin m → ℕ)) :
    ∃ q : Q, ∃ f : Option Bool,
      selectionLift P (selectionProject (Q:=Q) P c) q f = c := by
  rcases c with ⟨s,v⟩
  let e := selectionAnnotationEquiv P Q
  refine ⟨(e.symm s).2.1,(e.symm s).2.2,?_⟩
  change (e ((e.symm s).1,(e.symm s).2.1,(e.symm s).2.2),v)=(s,v)
  exact congrArg (fun t => (t,v)) (e.apply_symm_apply s)

theorem selectionGambler_silent {m : ℕ} {Q : Type} [Fintype Q]
    (P : CounterSelector m) (initial : Q) (next : Q → Bit → Q)
    (W : Q → Wager) (c : Fin P.states × (Fin m → ℕ))
    (q : Q) (f : Option Bool) :
    (selectionCounterGambler P initial next W).toCounterMachine.control.silent
      (selectionLift P c q f) = P.toCounterMachine.control.silent c := by
  change (selectionCounterTable P next (selectionAnnotationEquiv P Q (c.1,q,f))
    (signs c.2) none).isSome = (P.table c.1 (signs c.2) none).isSome
  rw [selectionTable_isSome,Equiv.symm_apply_apply]

/-- Apply the annotation update to an actual successful selector
transition, preserving the updated counter vector exactly. -/
def selectionLiftStep {m : ℕ} {Q : Type} [Fintype Q]
    (P : CounterSelector m) (next : Q → Bit → Q)
    (c d : Fin P.states × (Fin m → ℕ))
    (q : Q) (f : Option Bool) (a : Option Bit) :
    Fin (Fintype.card (SelectionAnnotation P Q)) × (Fin m → ℕ) :=
  (selectionAnnotationEquiv P Q
    (selectionAnnotationStep P next (c.1,q,f) (signs c.2) a d.1),d.2)

theorem selectionGambler_advance {m : ℕ} {Q : Type} [Fintype Q]
    (P : CounterSelector m) (initial : Q) (next : Q → Bit → Q)
    (W : Q → Wager) (c : Fin P.states × (Fin m → ℕ))
    (q : Q) (f : Option Bool) (a : Option Bit) :
    (selectionCounterGambler P initial next W).toCounterMachine.control.advance
      (selectionLift P c q f) a =
      (P.toCounterMachine.control.advance c a).map
        (fun d => selectionLiftStep P next c d q f a) := by
  change (do
    let (p,u) ← selectionCounterTable P next
      (selectionAnnotationEquiv P Q (c.1,q,f)) (signs c.2) a
    return (p,fun i => ((c.2 i : ℤ)+u i).toNat)) =
      (P.toCounterMachine.control.advance c a).map
        (fun d => selectionLiftStep P next c d q f a)
  unfold selectionCounterTable
  dsimp only
  rw [Equiv.symm_apply_apply]
  cases ht : P.table c.1 (signs c.2) a with
  | none => simp [CounterMachine.control,ht]
  | some out =>
      rcases out with ⟨p,u⟩
      simp [CounterMachine.control,ht,selectionLiftStep]

theorem selectionLiftStep_project {m : ℕ} {Q : Type} [Fintype Q]
    (P : CounterSelector m) (next : Q → Bit → Q)
    (c d : Fin P.states × (Fin m → ℕ))
    (q : Q) (f : Option Bool) (a : Option Bit) :
    selectionProject (Q:=Q) P (selectionLiftStep P next c d q f a) = d := by
  rcases d with ⟨p,v⟩
  unfold selectionProject selectionLiftStep
  rw [Equiv.symm_apply_apply]
  cases a <;> rfl

/-- Projecting a compiled trace recovers the selector trace at the
same machine time, including undefined transitions. -/
theorem selectionGambler_trace {m : ℕ} {Q : Type} [Fintype Q]
    (P : CounterSelector m) (initial : Q) (next : Q → Bit → Q)
    (W : Q → Wager) (w : Word) :
    ∀ t, ((selectionCounterGambler P initial next W).toCounterMachine.control.trace w t).map
      (fun cr => (selectionProject (Q:=Q) P cr.1,cr.2)) =
        P.toCounterMachine.control.trace w t := by
  let G := selectionCounterGambler P initial next W
  let M := P.toCounterMachine.control
  let A := G.toCounterMachine.control
  let π := selectionProject (Q:=Q) P
  change ∀ t,(A.trace w t).map (fun cr => (π cr.1,cr.2))=M.trace w t
  have hs (c : Fin G.states × (Fin m → ℕ)) : A.silent c=M.silent (π c) := by
    obtain ⟨q,f,h⟩ := selectionLift_project (Q:=Q) P c
    calc
      _ = A.silent (selectionLift P (π c) q f) := congrArg A.silent h.symm
      _ = _ := selectionGambler_silent P initial next W (π c) q f
  have ha (c : Fin G.states × (Fin m → ℕ)) (a : Option Bit) :
      (A.advance c a).map π=M.advance (π c) a := by
    obtain ⟨q,f,h⟩ := selectionLift_project (Q:=Q) P c
    calc
      _ = (A.advance (selectionLift P (π c) q f) a).map π :=
        congrArg (fun z => (A.advance z a).map π) h.symm
      _ = ((M.advance (π c) a).map
          (fun d => selectionLiftStep P next (π c) d q f a)).map π :=
        congrArg (fun z => z.map π)
          (selectionGambler_advance P initial next W (π c) q f a)
      _ = _ := by
        cases hd : M.advance (π c) a with
        | none => rfl
        | some d =>
            change some (π (selectionLiftStep P next (π c) d q f a))=some d
            exact congrArg some (selectionLiftStep_project P next (π c) d q f a)
  intro t
  induction t with
  | zero =>
      change some (selectionProject (Q:=Q) P
        (selectionLift P M.initial initial none),0)=some (M.initial,0)
      rw [selectionProject_lift]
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
theorem selectionGambler_bounded {m : ℕ} {Q : Type} [Fintype Q]
    (P : CounterSelector m) (initial : Q) (next : Q → Bit → Q)
    (W : Q → Wager) {B : ℕ} (hB : P.toCounterMachine.control.Bounded B) :
    (selectionCounterGambler P initial next W).toCounterMachine.control.Bounded B := by
  intro w t n c d r hc hd
  have h₁ := selectionGambler_trace P initial next W w t
  have h₂ := selectionGambler_trace P initial next W w (t+n)
  rw [hc] at h₁
  rw [hd] at h₂
  exact hB w t n (selectionProject (Q:=Q) P c)
    (selectionProject (Q:=Q) P d) r h₁.symm h₂.symm

/-- The selector and product have identical snapshot candidates
at every read rank and either timing convention. -/
theorem selectionGambler_atSnapshot {m : ℕ} {Q : Type} [Fintype Q]
    (P : CounterSelector m) (initial : Q) (next : Q → Bit → Q)
    (W : Q → Wager) (τ : Timing) (w : Word) (r t : ℕ) :
    (selectionCounterGambler P initial next W).toCounterMachine.control.atSnapshot τ w r t ↔
      P.toCounterMachine.control.atSnapshot τ w r t := by
  let G := selectionCounterGambler P initial next W
  let A := G.toCounterMachine.control
  let M := P.toCounterMachine.control
  let π := selectionProject (Q:=Q) P
  change A.atSnapshot τ w r t ↔ M.atSnapshot τ w r t
  have H := selectionGambler_trace P initial next W w t
  change (A.trace w t).map (fun cr => (π cr.1,cr.2))=M.trace w t at H
  have hs (c : Fin G.states × (Fin m → ℕ)) : A.silent c=M.silent (π c) := by
    obtain ⟨q,f,h⟩ := selectionLift_project (Q:=Q) P c
    calc
      _ = A.silent (selectionLift P (π c) q f) := congrArg A.silent h.symm
      _ = _ := selectionGambler_silent P initial next W (π c) q f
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

theorem selectionGambler_time {m : ℕ} {Q : Type} [Fintype Q]
    (P : CounterSelector m) (initial : Q) (next : Q → Bit → Q)
    (W : Q → Wager) (τ : Timing) (w : Word) (r : ℕ) :
    (selectionCounterGambler P initial next W).toCounterMachine.control.time τ w r =
      P.toCounterMachine.control.time τ w r := by
  have H :
      (selectionCounterGambler P initial next W).toCounterMachine.control.atSnapshot τ w r =
        P.toCounterMachine.control.atSnapshot τ w r :=
    funext (fun t => propext (selectionGambler_atSnapshot P initial next W τ w r t))
  unfold Control.time
  rw [H]

end
end Agafonov.Algthermo.Storage

#print axioms Agafonov.Algthermo.Storage.selectionProject_lift
#print axioms Agafonov.Algthermo.Storage.selectionLift_project
#print axioms Agafonov.Algthermo.Storage.selectionGambler_silent
#print axioms Agafonov.Algthermo.Storage.selectionGambler_advance
#print axioms Agafonov.Algthermo.Storage.selectionLiftStep_project
#print axioms Agafonov.Algthermo.Storage.selectionGambler_trace
#print axioms Agafonov.Algthermo.Storage.selectionGambler_bounded
#print axioms Agafonov.Algthermo.Storage.selectionGambler_atSnapshot
#print axioms Agafonov.Algthermo.Storage.selectionGambler_time
