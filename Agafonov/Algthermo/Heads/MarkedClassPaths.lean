module
public import Agafonov.Algthermo.Heads.MarkedMacroPaths
@[expose] public section

/-!
# The marked subgraph of a closed selector class

The paired clock in *Selection-based multi-head Kamae–Weiss* (§3.14.10)
uses walks between pre-read vertices of a designated retained parity.
Closure keeps the macro endpoints in the same physical class.
-/

namespace Agafonov.Algthermo.Heads

open Algthermo

/-- Marked physical vertices in the closed class of the paired selector. -/
abbrev MarkedClassVertex {Q : Type*} (C : Finset Q) (mark : Q → Bool) :=
  {q : C // mark q.val = true}

/-- The macro edges of the paired selector restricted to a closed class. -/
def markedClassEdge {Q A B : Type*} (step : Q → A → Q) (mark : Q → Bool)
    (letter : A → B) (C : Finset Q) (p : MarkedClassVertex C mark) (b : B)
    (q : MarkedClassVertex C mark) (duration : ℤ) : Prop :=
  markedMacroEdge step mark letter p.val.val b q.val.val duration

private theorem foldl_mem_closed {Q A : Type} (step : Q → A → Q) (C : Finset Q)
    (hC : ClosedLetterClass step C) {q : Q} (hq : q ∈ C) (w : List A) :
    w.foldl step q ∈ C := by
  induction w generalizing q with
  | nil => exact hq
  | cons a w ih => exact ih (hC.2.1 q hq a)

private theorem markedMacroPath_restrict {Q A : Type} {B : Type*} (step : Q → A → Q)
    (mark : Q → Bool) (letter : A → B) (C : Finset Q) (hC : ClosedLetterClass step C)
    {p : Q} (hp : p ∈ C) (hpm : mark p = true) {q : Q} (hq : q ∈ C)
    (hqm : mark q = true) {w : List B} {d : ℤ}
    (h : MacroCostPath (markedMacroEdge step mark letter) p w q d) :
    MacroCostPath (markedClassEdge step mark letter C) ⟨⟨p,hp⟩,hpm⟩ w ⟨⟨q,hq⟩,hqm⟩ d := by
  induction w generalizing p d with
  | nil =>
      obtain ⟨rfl,rfl⟩ := h
      exact ⟨rfl,rfl⟩
  | cons b w ih =>
      obtain ⟨r,e,f,hedge,hpath,rfl⟩ := h
      have hphysical := hedge
      obtain ⟨_,hrm,a,v,_,hend,_,_⟩ := hphysical
      have hr : r ∈ C := hend ▸ foldl_mem_closed step C hC (hC.2.1 p hp a) v
      exact ⟨⟨⟨r,hr⟩,hrm⟩,e,f,hedge,ih hr hrm hpath,rfl⟩

/-- Every physical word between two marked vertices factors into a macro
path inside the closed class, with the same elapsed physical time. -/
theorem markedClassPath_factor {Q A : Type} {B : Type*} (step : Q → A → Q)
    (mark : Q → Bool) (letter : A → B) (C : Finset Q) (hC : ClosedLetterClass step C)
    (p q : MarkedClassVertex C mark) (u : List A) (hu : u.foldl step p.val.val = q.val.val) :
    MacroCostPath (markedClassEdge step mark letter C) p
      (markedTagWord step mark letter p.val.val u) q (u.length : ℤ) := by
  have hw := markedMacroPath_factor step mark letter _ _ p.property q.property u hu
  exact markedMacroPath_restrict step mark letter C hC p.val.property p.property
    q.val.property q.property hw

/-- The designated retained stream can supply either leader bit from every
marked entrance in the paired selector's closed class. -/
theorem markedClassEdge_total {Q A : Type} {B : Type*} (step : Q → A → Q)
    (mark : Q → Bool) (letter : A → B) (C : Finset Q) (hC : ClosedLetterClass step C)
    (hl : Function.Surjective letter) (p : MarkedClassVertex C mark) (b : B) :
    ∃ q d, markedClassEdge step mark letter C p b q d := by
  obtain ⟨r,hr,d,hedge⟩ := markedMacroEdge_complete step mark letter C hC hl _
    p.val.property p.property b
  exact ⟨⟨⟨r,hr⟩,hedge.2.1⟩,d,hedge⟩

/-- The marked macro graph of a closed physical class is strongly connected. -/
theorem markedClassPath_connected {Q A : Type} {B : Type*} (step : Q → A → Q)
    (mark : Q → Bool) (letter : A → B) (C : Finset Q) (hC : ClosedLetterClass step C)
    (p q : MarkedClassVertex C mark) :
    ∃ w d, MacroCostPath (markedClassEdge step mark letter C) p w q d := by
  obtain ⟨u,hu⟩ := hC.2.2 p.val.val p.val.property q.val.val q.val.property
  exact ⟨_,_,markedClassPath_factor step mark letter C hC p q u hu⟩

/-- A marked-class macro path is realized by a physical word with
the prescribed tags, endpoint and duration. -/
theorem markedClassPath_realize {Q A : Type} {B : Type*} (step : Q → A → Q)
    (mark : Q → Bool) (letter : A → B) (C : Finset Q)
    (p q : MarkedClassVertex C mark) (w : List B) (d : ℤ)
    (h : MacroCostPath (markedClassEdge step mark letter C) p w q d) :
    ∃ u : List A, u.foldl step p.val.val = q.val.val ∧
      markedTagWord step mark letter p.val.val u = w ∧ (u.length : ℤ) = d := by
  induction w generalizing p d with
  | nil =>
      obtain ⟨rfl,rfl⟩ := h
      exact ⟨[],rfl,rfl,rfl⟩
  | cons b w ih =>
      obtain ⟨r,e,f,hedge,hpath,rfl⟩ := h
      obtain ⟨hp,_,a,trail,ha,hend,rfl,hno⟩ := hedge
      obtain ⟨u,hu,hutag,hlen⟩ := ih r f hpath
      refine ⟨(a::trail)++u,?_,?_,?_⟩
      · rw [List.foldl_append,List.foldl_cons,hend,hu]
      · rw [markedTagWord_append,List.foldl_cons,hend,hutag,markedTagWord,ite_eq_left hp,ha,
          markedTagWord_eq_nil_of_unmarked step mark letter (step p.val.val a) trail hno]
        rfl
      · rw [List.length_append,List.length_cons,Nat.cast_add,Nat.cast_add,Nat.cast_one,hlen]

end Agafonov.Algthermo.Heads
