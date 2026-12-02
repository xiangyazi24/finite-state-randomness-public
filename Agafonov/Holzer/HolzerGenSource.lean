import Agafonov.Holzer.HolzerGenSchedule
import Mathlib.Data.Fintype.Sum

/-!
# A source-slot operation over a general alphabet

Holzer (2002), Lemma 12. The controller selects a pending source,
reads its ordinary input letter with an existing head, and records
the letter (or a split choice) in finite control. A bounded walk
then replaces the slot address by the selected successor. Completed
branches remain inert for the rest of the layer.
-/

namespace Agafonov.Holzer

/-- Lemma 12: the query choice stores one letter, while a split
needs only one Boolean choice. -/
abbrev HolzerGenChoice (α : Type) := α ⊕ Bool

/-- Lemma 12: three administrative phases and one phase for each
possible branch choice. The type is finite independently of n. -/
abbrev HolzerGenPhase (α : Type) := Fin 3 ⊕ HolzerGenChoice α

abbrev holzerGenPending {α : Type} : HolzerGenPhase α := .inl 0
abbrev holzerGenSelected {α : Type} : HolzerGenPhase α := .inl 1
abbrev holzerGenDone {α : Type} : HolzerGenPhase α := .inl 2

@[simp] theorem holzerGenDone_ne_pending {α : Type} :
    (holzerGenDone : HolzerGenPhase α) ≠ holzerGenPending := by
  intro h
  exact (by decide : (2 : Fin 3) ≠ 0) (Sum.inl.inj h)

@[simp] theorem holzerGenPending_ne_done {α : Type} :
    (holzerGenPending : HolzerGenPhase α) ≠ holzerGenDone :=
  fun h => holzerGenDone_ne_pending h.symm

@[simp] theorem holzerGenPending_ne_selected {α : Type} :
    (holzerGenPending : HolzerGenPhase α) ≠ holzerGenSelected := by
  intro h
  exact (by decide : (0 : Fin 3) ≠ 1) (Sum.inl.inj h)

@[simp] theorem holzerGenDone_ne_selected {α : Type} :
    (holzerGenDone : HolzerGenPhase α) ≠ holzerGenSelected := by
  intro h
  exact (by decide : (2 : Fin 3) ≠ 1) (Sum.inl.inj h)

abbrev HolzerGenControl (α : Type) (C k : ℕ) :=
  BpProbeState (Fin C × HolzerGenPhase α) k

variable {α : Type} [DecidableEq α]

def holzerGenStatus (k : ℕ) {C : ℕ} (c : Fin C) (ph : HolzerGenPhase α) :
    HolzerGenControl α C k :=
  ((c,ph),bpClear k)

def holzerGenAt {k C n b : ℕ} (e : Fin b ↪ ProgramSlot k C n)
    (ph : HolzerGenPhase α) (s : Fin b) :
    BpConfiguration (HolzerGenControl α C k) k n :=
  (holzerGenStatus k (e s).1 ph,(e s).2)

noncomputable def holzerGenSelect {k C n : ℕ} (u : ProgramSlot k C n)
    (ph : HolzerGenPhase α) : List (HolzerGenTable α (HolzerGenControl α C k) k) :=
  holzerGenProbe u.2 (fun s hit =>
    if s.2 = holzerGenPending ∧ s.1 = u.1 ∧ hit = true then (s.1,ph) else s)

/-- Lemma 12: probe the entire stored source address without
changing any head position. -/
theorem holzerGenSelect_correct {k C b : ℕ} (w : List α)
    (e : Fin b ↪ ProgramSlot k C w.length) (u s : Fin b)
    (ph next : HolzerGenPhase α)
    (d : BpConfiguration (HolzerGenControl α C k) k w.length) :
    HolzerGenExec w (holzerGenSelect (e u) next) (holzerGenAt e ph s) d ↔
      d = holzerGenAt e (if ph = holzerGenPending ∧ s = u then next else ph) s := by
  classical
  unfold holzerGenSelect holzerGenAt holzerGenStatus
  rw [holzerGenProbe_correct]
  by_cases hp : ph = holzerGenPending
  · by_cases he : s = u
    · subst u
      simp [hp]
    · by_cases hb : (e s).1 = (e u).1
      · have hpos : (e s).2 ≠ (e u).2 := by
          intro h
          exact he (e.injective (Prod.ext hb h))
        simp [hp, he, hpos]
      · simp [hp, he, hb]
  · simp [hp]

/-- Lemma 12: a query uses the stored letter. The arbitrary source
fallback is never used by a legal query choice. -/
def holzerGenTarget {n b : ℕ} (u : Fin b) (v : HolzerGenNode α n b)
    (side : HolzerGenChoice α) : Fin b :=
  match v, side with
  | .query _ f, .inl a => f a
  | .query _ _, .inr _ => u
  | .split l r, .inr s => if s then r else l
  | .split l _, .inl _ => l
  | .relay r, _ => r

def holzerGenQueryPosition {k n b : ℕ} (head : Fin k) (p : BpPositions k n)
    (v : HolzerGenNode α n b) : BpPositions k n :=
  match v with
  | .query i _ => fun j =>
      if j = head then ⟨i.val+1, by have hi := i.isLt; omega⟩ else p j
  | _ => p

/-- Lemma 12: a query branches only on an ordinary input letter.
Marker observations offer no query action. Queries are addressed
to real input indices, so these entries cannot block a represented run. -/
def holzerGenSides {n b : ℕ} (v : HolzerGenNode α n b)
    (a : HolzerTapeSym α) : List (HolzerGenChoice α) :=
  match v with
  | .query _ _ => match a with
    | .letter x => [.inl x]
    | _ => []
  | .split _ _ => [.inr false,.inr true]
  | .relay _ => [.inr false]

def HolzerGenNoSplit {n b : ℕ} (v : HolzerGenNode α n b) : Prop :=
  match v with
  | .split _ _ => False
  | _ => True

omit [DecidableEq α] in
/-- Lemma 12: a nonsplit node offers at most one choice on every
local view, including views that cannot occur in a simulation. -/
theorem holzerGenSides_unique {n b : ℕ} (v : HolzerGenNode α n b)
    (h : HolzerGenNoSplit v) (a : HolzerTapeSym α) (s r : HolzerGenChoice α)
    (hs : s ∈ holzerGenSides v a) (hr : r ∈ holzerGenSides v a) : s = r := by
  cases v with
  | query i f =>
      cases a with
      | left => cases hs
      | right => cases hs
      | letter x =>
          exact (List.mem_singleton.mp hs).trans (List.mem_singleton.mp hr).symm
  | split l r => exact False.elim h
  | relay r => exact (List.mem_singleton.mp hs).trans (List.mem_singleton.mp hr).symm

omit [DecidableEq α] in
private theorem holzerGen_query_read {k b : ℕ} (w : List α) (head : Fin k)
    (p : BpPositions k w.length) (i : Fin w.length) (f : α → Fin b) :
    HolzerRead w (holzerGenQueryPosition head p (.query i f) head) =
      .letter (HolzerGenBPInput w i) := by
  have hi := i.isLt
  have hne : i.val ≠ w.length := by omega
  simp [holzerGenQueryPosition, HolzerRead, HolzerGenBPInput, hne]

omit [DecidableEq α] in
/-- Lemma 12: the finite-control choices at a represented source
are exactly its branching-program successors. -/
theorem holzerGenSides_correct {k b : ℕ} (w : List α) (head : Fin k)
    (p : BpPositions k w.length) (u : Fin b)
    (v : HolzerGenNode α w.length b) (r : Fin b) :
    HolzerGenBranchStep (HolzerGenBPInput w) v r ↔
      ∃ side, side ∈ holzerGenSides v
        (HolzerRead w (holzerGenQueryPosition head p v head)) ∧
        r = holzerGenTarget u v side := by
  cases v with
  | query i f =>
      rw [holzerGen_query_read]
      constructor
      · intro h
        exact ⟨.inl (HolzerGenBPInput w i), List.mem_singleton.mpr rfl, h⟩
      · rintro ⟨side, hs, he⟩
        have hside : side = .inl (HolzerGenBPInput w i) := List.mem_singleton.mp hs
        subst side
        exact he
  | split l s =>
      constructor
      · intro h
        rcases h with h | h
        · exact ⟨.inr false, by simp [holzerGenSides], h⟩
        · exact ⟨.inr true, by simp [holzerGenSides], h⟩
      · rintro ⟨side, _, he⟩
        cases side with
        | inl a => exact Or.inl he
        | inr side =>
            cases side
            · exact Or.inl he
            · exact Or.inr he
  | relay s =>
      constructor
      · intro h
        exact ⟨.inr false, List.mem_singleton.mpr rfl, h⟩
      · rintro ⟨side, _, he⟩
        exact he

def holzerGenSidePhase (side : HolzerGenChoice α) : HolzerGenPhase α := .inr side

def holzerGenChoose {k C n b : ℕ} (head : Fin k) (v : HolzerGenNode α n b) :
    HolzerGenTable α (HolzerGenControl α C k) k :=
  holzerGenStationary (fun s obs =>
    if s.1.2 = holzerGenSelected then
      (holzerGenSides v (obs head)).map (fun side => ((s.1.1,holzerGenSidePhase side),s.2))
    else [s])

/-- Lemma 12: a deterministic source gives a functional local
choice instruction. -/
theorem holzerGenChoose_functional {k C n b : ℕ} (head : Fin k)
    (v : HolzerGenNode α n b) (h : HolzerGenNoSplit v) :
    HolzerGenFunctional (holzerGenChoose (C := C) head v) := by
  unfold holzerGenChoose
  apply holzerGenStationary_functional
  intro s obs a z ha hz
  by_cases hp : s.1.2 = holzerGenSelected
  · rw [if_pos hp] at ha hz
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ha
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hz
    rw [holzerGenSides_unique v h (obs head) x y hx hy]
  · rw [if_neg hp] at ha hz
    exact (List.mem_singleton.mp ha).trans (List.mem_singleton.mp hz).symm

theorem holzerGenChoose_inactive {k C b : ℕ} (w : List α) (head : Fin k)
    (v : HolzerGenNode α w.length b)
    (c d : BpConfiguration (HolzerGenControl α C k) k w.length)
    (h : c.1.1.2 ≠ holzerGenSelected) :
    HolzerGenExec w [holzerGenChoose head v] c d ↔ d = c := by
  rw [holzerGenExec_single, holzerGenChoose, holzerGenStationary_step, if_neg h]
  constructor
  · rintro ⟨hs,hp⟩
    exact Prod.ext (List.mem_singleton.mp hs) hp
  · rintro rfl
    exact ⟨List.mem_singleton.mpr rfl,rfl⟩

theorem holzerGenChoose_active {k C b : ℕ} (w : List α) (head : Fin k)
    (v : HolzerGenNode α w.length b) (c : Fin C) (p : BpPositions k w.length)
    (d : BpConfiguration (HolzerGenControl α C k) k w.length) :
    HolzerGenExec w [holzerGenChoose head v] (holzerGenStatus k c holzerGenSelected,p) d ↔
      ∃ side, side ∈ holzerGenSides v (HolzerRead w (p head)) ∧
        d = (holzerGenStatus k c (holzerGenSidePhase side),p) := by
  rw [holzerGenExec_single, holzerGenChoose, holzerGenStationary_step]
  change (d.1 ∈ (holzerGenSides v (HolzerRead w (p head))).map
    (fun side => holzerGenStatus k c (holzerGenSidePhase side)) ∧ d.2 = p) ↔ _
  constructor
  · rintro ⟨hs,hp⟩
    obtain ⟨side,hside,he⟩ := List.mem_map.mp hs
    exact ⟨side,hside,Prod.ext he.symm hp⟩
  · rintro ⟨side,hside,rfl⟩
    exact ⟨List.mem_map.mpr ⟨side,hside,rfl⟩,rfl⟩

def holzerGenQueryWalk {k C n b : ℕ} (head : Fin k) (u : ProgramSlot k C n)
    (v : HolzerGenNode α n b) :
    HolzerGenControl α C k → Option (BpPositions k n × BpPositions k n) :=
  fun s => if s.1.2 = holzerGenSelected then
    some (u.2,holzerGenQueryPosition head u.2 v) else none

def holzerGenTargetWalk {k C n b : ℕ} (head : Fin k) (e : Fin b ↪ ProgramSlot k C n)
    (u : Fin b) (v : HolzerGenNode α n b) :
    HolzerGenControl α C k → Option (BpPositions k n × BpPositions k n) :=
  fun s => match s.1.2 with
    | .inl _ => none
    | .inr side => some (holzerGenQueryPosition head (e u).2 v,(e (holzerGenTarget u v side)).2)

def holzerGenCommitSlot {k C n b : ℕ} (e : Fin b ↪ ProgramSlot k C n)
    (u : Fin b) (v : HolzerGenNode α n b) : HolzerGenControl α C k → HolzerGenControl α C k :=
  fun s => match s.1.2 with
    | .inl _ => s
    | .inr side => holzerGenStatus k (e (holzerGenTarget u v side)).1 holzerGenDone

noncomputable def holzerGenSource {k C n b : ℕ} (head : Fin k) (e : Fin b ↪ ProgramSlot k C n)
    (u : Fin b) (v : HolzerGenNode α n b) : List (HolzerGenTable α (HolzerGenControl α C k) k) :=
  holzerGenSelect (e u) holzerGenSelected ++ (holzerGenWalk (holzerGenQueryWalk head (e u) v) ++
    ([holzerGenChoose head v] ++ (holzerGenWalk (holzerGenTargetWalk head e u v) ++
      [holzerGenUpdate (holzerGenCommitSlot e u v)])))

/-- Lemma 12: each source has the same instruction count, independently
of its query or split type. -/
theorem holzerGenSource_length {k C n b : ℕ} (head : Fin k) (e : Fin b ↪ ProgramSlot k C n)
    (u : Fin b) (v : HolzerGenNode α n b) :
    (holzerGenSource head e u v).length = 4*(n+1)+3 := by
  simp [holzerGenSource, holzerGenSelect, holzerGenProbe_length, holzerGenWalk_length]
  omega

theorem holzerGenSource_functional {k C n b : ℕ} (head : Fin k) (e : Fin b ↪ ProgramSlot k C n)
    (u : Fin b) (v : HolzerGenNode α n b) (h : HolzerGenNoSplit v) :
    ∀ δ ∈ holzerGenSource head e u v, HolzerGenFunctional δ := by
  intro δ hd
  simp only [holzerGenSource, List.mem_append, List.mem_singleton] at hd
  rcases hd with hp | hw | hc | ht | hu
  · exact holzerGenProbe_functional _ _ δ hp
  · exact holzerGenWalk_functional _ δ hw
  · subst δ
    exact holzerGenChoose_functional head v h
  · exact holzerGenWalk_functional _ δ ht
  · subst δ
    exact holzerGenUpdate_functional _

/-- Lemma 12: a nonmatching pending branch or a completed branch
is unchanged by this source operation. -/
theorem holzerGenSource_inactive {k C b : ℕ} (w : List α) (head : Fin k)
    (e : Fin b ↪ ProgramSlot k C w.length) (u s : Fin b)
    (v : HolzerGenNode α w.length b) (ph : HolzerGenPhase α)
    (hp : ph = holzerGenPending ∨ ph = holzerGenDone)
    (hne : ¬ (ph = holzerGenPending ∧ s = u))
    (d : BpConfiguration (HolzerGenControl α C k) k w.length) :
    HolzerGenExec w (holzerGenSource head e u v) (holzerGenAt e ph s) d ↔ d = holzerGenAt e ph s := by
  let c := holzerGenAt e ph s
  have hsel (r : BpConfiguration (HolzerGenControl α C k) k w.length) :
      HolzerGenExec w (holzerGenSelect (e u) holzerGenSelected) c r ↔ r = c := by
    change HolzerGenExec w (holzerGenSelect (e u) holzerGenSelected) (holzerGenAt e ph s) r ↔ _
    rw [holzerGenSelect_correct, if_neg hne]
  have hquery : holzerGenQueryWalk head (e u) v c.1 = none := by
    change holzerGenQueryWalk head (e u) v (holzerGenStatus k (e s).1 ph) = none
    rcases hp with h | h <;> rw [h] <;> rfl
  have hnot : c.1.1.2 ≠ holzerGenSelected := by
    change ph ≠ holzerGenSelected
    rcases hp with h | h
    · rw [h]; exact holzerGenPending_ne_selected
    · rw [h]; exact holzerGenDone_ne_selected
  have htarget : holzerGenTargetWalk head e u v c.1 = none := by
    change holzerGenTargetWalk head e u v (holzerGenStatus k (e s).1 ph) = none
    rcases hp with h | h <;> rw [h] <;> rfl
  have hcommit : holzerGenCommitSlot e u v c.1 = c.1 := by
    change holzerGenCommitSlot e u v (holzerGenStatus k (e s).1 ph) = holzerGenStatus k (e s).1 ph
    rcases hp with h | h <;> rw [h] <;> rfl
  change HolzerGenExec w (holzerGenSource head e u v) c d ↔ d = c
  unfold holzerGenSource
  rw [holzerGenExec_prefix_eq w _ _ _ _ _ hsel]
  rw [holzerGenExec_prefix_eq w _ _ _ _ _ (fun r => holzerGenWalk_none w _ c.1 c.2 hquery r)]
  rw [holzerGenExec_prefix_eq w _ _ _ _ _ (fun r => holzerGenChoose_inactive w head v c r hnot)]
  rw [holzerGenExec_prefix_eq w _ _ _ _ _ (fun r => holzerGenWalk_none w _ c.1 c.2 htarget r)]
  rw [holzerGenUpdate_correct, hcommit]

omit [DecidableEq α] in
private theorem holzerGenSource_tail {k C b : ℕ} (w : List α) (head : Fin k)
    (e : Fin b ↪ ProgramSlot k C w.length) (u : Fin b) (v : HolzerGenNode α w.length b)
    (side : HolzerGenChoice α) (d : BpConfiguration (HolzerGenControl α C k) k w.length) :
    HolzerGenExec w (holzerGenWalk (holzerGenTargetWalk head e u v) ++
      [holzerGenUpdate (holzerGenCommitSlot e u v)])
      (holzerGenStatus k (e u).1 (holzerGenSidePhase side),holzerGenQueryPosition head (e u).2 v) d ↔
      d = holzerGenAt e holzerGenDone (holzerGenTarget u v side) := by
  have hw (r : BpConfiguration (HolzerGenControl α C k) k w.length) :=
    holzerGenWalk_some w (holzerGenTargetWalk head e u v)
      (holzerGenStatus k (e u).1 (holzerGenSidePhase side))
      (holzerGenQueryPosition head (e u).2 v)
      (e (holzerGenTarget u v side)).2 rfl r
  rw [holzerGenExec_prefix_eq w _ _ _ _ _ hw, holzerGenUpdate_correct]
  exact Iff.rfl

/-- Lemma 12: a selected source reaches exactly the successors
of its general-alphabet node and becomes completed. -/
theorem holzerGenSource_active {k C b : ℕ} (w : List α) (head : Fin k)
    (e : Fin b ↪ ProgramSlot k C w.length) (u : Fin b) (v : HolzerGenNode α w.length b)
    (d : BpConfiguration (HolzerGenControl α C k) k w.length) :
    HolzerGenExec w (holzerGenSource head e u v) (holzerGenAt e holzerGenPending u) d ↔
      ∃ r, HolzerGenBranchStep (HolzerGenBPInput w) v r ∧ d = holzerGenAt e holzerGenDone r := by
  have hsel (r : BpConfiguration (HolzerGenControl α C k) k w.length) :
      HolzerGenExec w (holzerGenSelect (e u) holzerGenSelected) (holzerGenAt e holzerGenPending u) r ↔
        r = holzerGenAt e holzerGenSelected u := by
    rw [holzerGenSelect_correct]
    simp
  have hwalk (r : BpConfiguration (HolzerGenControl α C k) k w.length) :=
    holzerGenWalk_some w (holzerGenQueryWalk head (e u) v)
      (holzerGenStatus k (e u).1 holzerGenSelected) (e u).2
      (holzerGenQueryPosition head (e u).2 v) rfl r
  unfold holzerGenSource
  rw [holzerGenExec_prefix_eq w _ _ _ _ _ hsel]
  change HolzerGenExec w (holzerGenWalk (holzerGenQueryWalk head (e u) v) ++ _)
    (holzerGenStatus k (e u).1 holzerGenSelected,(e u).2) d ↔ _
  rw [holzerGenExec_prefix_eq w _ _ _ _ _ hwalk, holzerGenExec_append]
  constructor
  · rintro ⟨c,hc,hd⟩
    obtain ⟨side,hs,rfl⟩ := (holzerGenChoose_active w head v _ _ c).mp hc
    have he := (holzerGenSource_tail w head e u v side d).mp hd
    exact ⟨holzerGenTarget u v side,
      (holzerGenSides_correct w head (e u).2 u v _).mpr ⟨side,hs,rfl⟩,he⟩
  · rintro ⟨r,hr,hd⟩
    obtain ⟨side,hs,he⟩ := (holzerGenSides_correct w head (e u).2 u v r).mp hr
    subst r
    refine ⟨_,(holzerGenChoose_active w head v _ _ _).mpr ⟨side,hs,rfl⟩,?_⟩
    exact (holzerGenSource_tail w head e u v side d).mpr hd

end Agafonov.Holzer

#print axioms Agafonov.Holzer.holzerGenDone_ne_pending
#print axioms Agafonov.Holzer.holzerGenPending_ne_done
#print axioms Agafonov.Holzer.holzerGenSelect_correct
#print axioms Agafonov.Holzer.holzerGenSides_unique
#print axioms Agafonov.Holzer.holzerGenSides_correct
#print axioms Agafonov.Holzer.holzerGenChoose_functional
#print axioms Agafonov.Holzer.holzerGenChoose_inactive
#print axioms Agafonov.Holzer.holzerGenChoose_active
#print axioms Agafonov.Holzer.holzerGenSource_length
#print axioms Agafonov.Holzer.holzerGenSource_functional
#print axioms Agafonov.Holzer.holzerGenSource_inactive
#print axioms Agafonov.Holzer.holzerGenSource_active
