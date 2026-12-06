module
public import Agafonov.Holzer.UnaryDiagTbarRun
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Logic.Equiv.Fin.Basic
@[expose] public section

/-!
# Tables over an arbitrary finite control type

A table whose control states form a finite type `C` is turned into a `Tab` whose states are
numbers below `card C`, the initial control state being numbered zero.  Runs correspond.
-/

namespace Agafonov.Holzer.Diag

open Agafonov.Holzer.Sim

variable {k : ℕ} {C : Type} [Fintype C]

/-- A table over the control type `C` (views and moves coded in `Fin 3`). -/
structure Ctl (k : ℕ) (C : Type) where
  act : C → (Fin k → Fin 3) → Option (C × (Fin k → Fin 3))
  fin : C → Bool

/-- One step of a control table. -/
def stepC (N : ℕ) (D : Ctl k C) (c : C × (Fin k → ℕ)) : Option (C × (Fin k → ℕ)) :=
  match D.act c.1 (fun i => vw N (c.2 i)) with
  | none => none
  | some (c', m) => if Legal N m c.2 then some (c', fun i => mvp (m i) (c.2 i)) else none

/-- The run of a control table. -/
def runC (N : ℕ) (D : Ctl k C) (c : C × (Fin k → ℕ)) : ℕ → Option (C × (Fin k → ℕ))
  | 0 => some c
  | n + 1 => (runC N D c n).bind (stepC N D)

/-- A numbering of the control states sending `c0` to zero. -/
noncomputable def startEquiv (c0 : C) : C ≃ Fin (Fintype.card C) :=
  (Fintype.equivFin C).trans
    (Equiv.swap ((Fintype.equivFin C) c0) ⟨0, Fintype.card_pos_iff.2 ⟨c0⟩⟩)

theorem startEquiv_start (c0 : C) : (startEquiv c0 c0).val = 0 := by
  unfold startEquiv
  simp

/-- The numbered table of a control table. -/
noncomputable def mkTab (D : Ctl k C) (c0 : C) : Tab k where
  q := Fintype.card C
  act s v :=
    if h : s < Fintype.card C then
      (D.act ((startEquiv c0).symm ⟨s, h⟩) v).map (fun p => ((startEquiv c0 p.1).val, p.2))
    else none
  fin s :=
    if h : s < Fintype.card C then D.fin ((startEquiv c0).symm ⟨s, h⟩) else false

/-- The numerical configuration of a control configuration. -/
noncomputable def encC (c0 : C) (p : C × (Fin k → ℕ)) : Cfg k :=
  ((startEquiv c0 p.1).val, p.2)

theorem encC_start (c0 : C) :
    encC (k := k) c0 (c0, fun _ => (1 : ℕ)) = (0, fun _ => 1) := by
  unfold encC
  simp only [startEquiv_start]

theorem mkTab_act (D : Ctl k C) (c0 c : C) (v : Fin k → Fin 3) :
    (mkTab D c0).act (startEquiv c0 c).val v =
      (D.act c v).map (fun p => ((startEquiv c0 p.1).val, p.2)) := by
  have h := (startEquiv c0 c).isLt
  show (if h : (startEquiv c0 c).val < Fintype.card C then _ else none) = _
  rw [dite_eq_left h]
  have e : (startEquiv c0).symm ⟨(startEquiv c0 c).val, h⟩ = c :=
    Equiv.symm_apply_apply _ _
  rw [e]

theorem mkTab_fin (D : Ctl k C) (c0 c : C) :
    (mkTab D c0).fin (startEquiv c0 c).val = D.fin c := by
  have h := (startEquiv c0 c).isLt
  show (if h : (startEquiv c0 c).val < Fintype.card C then _ else false) = _
  rw [dite_eq_left h]
  have e : (startEquiv c0).symm ⟨(startEquiv c0 c).val, h⟩ = c :=
    Equiv.symm_apply_apply _ _
  rw [e]

/-- The numbered table is admissible. -/
theorem mkTab_ok (D : Ctl k C) (c0 : C) : TabOk (mkTab D c0) := by
  refine ⟨Fintype.card_pos_iff.2 ⟨c0⟩, ?_, ?_⟩
  · intro s v s' m h
    show s' < Fintype.card C
    by_cases hs : s < Fintype.card C
    · have h' : (if h : s < Fintype.card C then
          (D.act ((startEquiv c0).symm ⟨s, h⟩) v).map
            (fun p => ((startEquiv c0 p.1).val, p.2))
          else none) = some (s', m) := h
      rw [dite_eq_left hs] at h'
      cases hd : D.act ((startEquiv c0).symm ⟨s, hs⟩) v with
      | none => rw [hd] at h'; cases h'
      | some p =>
          rw [hd] at h'
          have h'' : ((startEquiv c0 p.1).val, p.2) = (s', m) := Option.some.inj h'
          have h3 : (startEquiv c0 p.1).val = s' := congrArg Prod.fst h''
          rw [← h3]
          exact (startEquiv c0 p.1).isLt
    · have h' : (if h : s < Fintype.card C then
          (D.act ((startEquiv c0).symm ⟨s, h⟩) v).map
            (fun p => ((startEquiv c0 p.1).val, p.2))
          else none) = some (s', m) := h
      rw [dite_eq_right hs] at h'
      cases h'
  · intro s hs v
    have hq : (mkTab D c0).q = Fintype.card C := rfl
    show (if h : s < Fintype.card C then _ else none) = none
    rw [dite_eq_right (by omega)]

theorem stepS_mkTab (D : Ctl k C) (c0 : C) (N : ℕ) (p : C × (Fin k → ℕ)) :
    stepS N (mkTab D c0) (encC c0 p) = (stepC N D p).map (encC c0) := by
  unfold stepS stepC
  show (match (mkTab D c0).act (startEquiv c0 p.1).val (fun i => vw N (p.2 i)) with
      | none => none
      | some (s', m) => if Legal N m p.2 then some (s', fun i => mvp (m i) (p.2 i)) else none) = _
  rw [mkTab_act]
  cases D.act p.1 (fun i => vw N (p.2 i)) with
  | none => rfl
  | some a =>
      obtain ⟨c', m⟩ := a
      by_cases hL : Legal N m p.2
      · simp only [Option.map_some, ite_eq_left hL]
        rfl
      · simp only [Option.map_some, ite_eq_right hL]
        rfl

theorem runS_mkTab (D : Ctl k C) (c0 : C) (N : ℕ) (p : C × (Fin k → ℕ)) (n : ℕ) :
    runS N (mkTab D c0) (encC c0 p) n = (runC N D p n).map (encC c0) := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [runS_last, ih]
      show _ = (Option.bind (runC N D p n) (stepC N D)).map _
      cases runC N D p n with
      | none => rfl
      | some p' =>
          simp only [Option.map_some, Option.bind_some]
          exact stepS_mkTab D c0 N p'

theorem encC_inj (c0 : C) {p p' : C × (Fin k → ℕ)} (h : encC c0 p = encC c0 p') : p = p' := by
  have h1 : (startEquiv c0 p.1).val = (startEquiv c0 p'.1).val := congrArg Prod.fst h
  have h2' := congrArg Prod.snd h
  have h2 : p.2 = p'.2 := h2'
  exact Prod.ext ((startEquiv c0).injective (Fin.ext h1)) h2

theorem mkTab_halts (D : Ctl k C) (c0 : C) (N : ℕ) :
    (∃ n p, runC N D (c0, fun _ => 1) n = some p ∧ stepC N D p = none) ↔
      ∃ n c, runS N (mkTab D c0) (0, fun _ => 1) n = some c ∧
        stepS N (mkTab D c0) c = none := by
  rw [← encC_start c0]
  constructor
  · rintro ⟨n, p, hr, hs⟩
    refine ⟨n, encC c0 p, ?_, ?_⟩
    · rw [runS_mkTab, hr]; rfl
    · rw [stepS_mkTab, hs]; rfl
  · rintro ⟨n, c, hr, hs⟩
    rw [runS_mkTab] at hr
    cases hp : runC N D (c0, fun _ => 1) n with
    | none => rw [hp] at hr; cases hr
    | some p =>
        rw [hp] at hr
        have hc : encC c0 p = c := Option.some.inj hr
        subst hc
        refine ⟨n, p, hp, ?_⟩
        rw [stepS_mkTab] at hs
        cases hq : stepC N D p with
        | none => rfl
        | some p' => rw [hq] at hs; cases hs

theorem mkTab_acc (D : Ctl k C) (c0 : C) (N : ℕ) (b : Bool) :
    (∃ n p, runC N D (c0, fun _ => 1) n = some p ∧ stepC N D p = none ∧ D.fin p.1 = b) ↔
      ∃ n c, runS N (mkTab D c0) (0, fun _ => 1) n = some c ∧
        stepS N (mkTab D c0) c = none ∧ (mkTab D c0).fin c.1 = b := by
  rw [← encC_start c0]
  constructor
  · rintro ⟨n, p, hr, hs, hf⟩
    refine ⟨n, encC c0 p, ?_, ?_, ?_⟩
    · rw [runS_mkTab, hr]; rfl
    · rw [stepS_mkTab, hs]; rfl
    · exact (mkTab_fin D c0 p.1).trans hf
  · rintro ⟨n, c, hr, hs, hf⟩
    rw [runS_mkTab] at hr
    cases hp : runC N D (c0, fun _ => 1) n with
    | none => rw [hp] at hr; cases hr
    | some p =>
        rw [hp] at hr
        have hc : encC c0 p = c := Option.some.inj hr
        subst hc
        refine ⟨n, p, hp, ?_, (mkTab_fin D c0 p.1).symm.trans hf⟩
        rw [stepS_mkTab] at hs
        cases hq : stepC N D p with
        | none => rfl
        | some p' => rw [hq] at hs; cases hs

end Agafonov.Holzer.Diag
