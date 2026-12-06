module
public import Agafonov.Algthermo.Heads.MacroPathDuration
public import Agafonov.Algthermo.SelectorCycles
@[expose] public section

/-!
# Retained-letter macro paths in a closed selector class

The paired timing argument in *Selection-based multi-head
Kamae–Weiss* (§3.14) takes one macro edge between consecutive
pre-read vertices of the designated retained parity. The edge
label is the chosen leader bit at its first vertex.
-/

namespace Agafonov.Algthermo.Heads

open Algthermo
open scoped Classical

/-- A path between consecutive marked vertices, cut just before
reading the next mark. The first physical label is preserved. -/
def markedMacroEdge {Q A B : Type*} (step : Q → A → Q) (mark : Q → Bool) (letter : A → B)
    (q : Q) (b : B) (r : Q) (duration : ℤ) : Prop :=
  mark q = true ∧ mark r = true ∧ ∃ a : A, ∃ w : List A,
    letter a = b ∧ w.foldl step (step q a) = r ∧ duration = (w.length : ℤ)+1 ∧
    ∀ i < w.length, mark ((w.take i).foldl step (step q a)) = false

/-- The ordered leader tags read at marked pre-read vertices. -/
def markedTagWord {Q A B : Type*} (step : Q → A → Q) (mark : Q → Bool) (letter : A → B) :
    Q → List A → List B
  | _, [] => []
  | q, a::w => if mark q then letter a :: markedTagWord step mark letter (step q a) w
      else markedTagWord step mark letter (step q a) w

/-- The tag word concatenates at the actual reached vertex. -/
theorem markedTagWord_append {Q A B : Type*} (step : Q → A → Q) (mark : Q → Bool)
    (letter : A → B) (q : Q) (u v : List A) :
    markedTagWord step mark letter q (u++v) = markedTagWord step mark letter q u ++
      markedTagWord step mark letter (u.foldl step q) v := by
  induction u generalizing q with
  | nil => rfl
  | cons a u ih =>
      cases h : mark q <;> simp only [List.cons_append,markedTagWord,h,Bool.false_eq_true,
        ite_false,ite_true,ih,List.foldl_cons]

/-- No marked pre-read vertex makes the tag word empty. -/
theorem markedTagWord_eq_nil_of_unmarked {Q A B : Type*} (step : Q → A → Q) (mark : Q → Bool)
    (letter : A → B) (q : Q) (w : List A)
    (h : ∀ i < w.length, mark ((w.take i).foldl step q) = false) :
    markedTagWord step mark letter q w = [] := by
  induction w generalizing q with
  | nil => rfl
  | cons a w ih =>
      have hq : mark q = false := h 0 (by simp)
      have htail (i : ℕ) (hi : i < w.length) : mark ((w.take i).foldl step (step q a)) = false :=
        h (i+1) (by simp; omega)
      simp only [markedTagWord,hq,Bool.false_eq_true,ite_false]
      exact ih (step q a) htail

/-- Every path between two marked vertices factors at its
marked pre-read times, preserving both the elapsed physical time
and the word of marked letters. -/
theorem markedMacroPath_factor {Q A B : Type*} (step : Q → A → Q) (mark : Q → Bool)
    (letter : A → B) (q r : Q) (hq : mark q = true) (hr : mark r = true)
    (w : List A) (hw : w.foldl step q = r) :
    MacroCostPath (markedMacroEdge step mark letter) q
      (markedTagWord step mark letter q w) r (w.length : ℤ) := by
  revert hq hr hw
  induction hlen : w.length using Nat.strong_induction_on generalizing q r w with
  | ind n ih =>
    intro hq hr hw
    cases w with
    | nil =>
      change q = r at hw
      subst r
      have hn : n = 0 := hlen.symm
      subst n
      exact ⟨rfl,rfl⟩
    | cons a u =>
      let s := step q a
      let found (i : ℕ) := i ≤ u.length ∧ mark ((u.take i).foldl step s) = true
      have hex : ∃ i, found i := by
        refine ⟨u.length,le_rfl,?_⟩
        rw [List.take_length]
        change u.foldl step (step q a) = r at hw
        rw [show u.foldl step s = r from hw]
        exact hr
      let i := Nat.find hex
      let v := u.take i
      let z := v.foldl step s
      let rest := u.drop i
      have hi := Nat.find_spec hex
      have hz : mark z = true := hi.2
      have hv : v.length = i := by
        have hl : i ≤ u.length := hi.1
        change (u.take i).length = i
        rw [List.length_take,min_eq_left hl]
      have hlen₀ : rest.length < n := by
        rw [← hlen,List.length_cons]
        change (u.drop i).length < u.length+1
        rw [List.length_drop]
        omega
      have hrest : rest.foldl step z = r := by
        dsimp [rest,z,v,s]
        rw [← List.foldl_append,List.take_append_drop]
        exact hw
      have hpath := ih rest.length hlen₀ z r rest rfl hz hr hrest
      have hno : ∀ b < v.length, mark ((v.take b).foldl step s) = false := by
        intro b hb
        have hbi : b < i := by rwa [hv] at hb
        have hf : ¬ found b := Nat.find_min hex hbi
        have htake : v.take b = u.take b := by rw [show v = u.take i from rfl,List.take_take,min_eq_left hbi.le]
        rw [htake]
        cases h : mark ((u.take b).foldl step s)
        · rfl
        · exact (hf ⟨hbi.le.trans hi.1,h⟩).elim
      have H : markedMacroEdge step mark letter q (letter a) z ((v.length : ℤ)+1) :=
        ⟨hq,hz,a,v,rfl,rfl,rfl,hno⟩
      have htags : markedTagWord step mark letter q (a::u) =
          letter a :: markedTagWord step mark letter z rest := by
        rw [markedTagWord,ite_eq_left hq]
        change letter a :: markedTagWord step mark letter s u = _
        have he : u = v++rest := (List.take_append_drop i u).symm
        conv_lhs => arg 2; rw [he,markedTagWord_append,
          markedTagWord_eq_nil_of_unmarked step mark letter s v hno,List.nil_append]
      have ht : (v.length : ℤ)+1+(rest.length : ℤ) = ((a::u).length : ℤ) := by
        have H : v.length+rest.length = u.length := by
          rw [← List.length_append,List.take_append_drop]
        rw [List.length_cons,← H]
        push_cast
        ring
      rw [hlen] at ht
      rw [htags,← ht]
      exact ⟨z,_,_,H,hpath,rfl⟩

/-- A macro edge can always take the specified leader label,
then reach a next marked vertex in the same closed class. -/
theorem markedMacroEdge_complete {Q A : Type} {B : Type*} (step : Q → A → Q) (mark : Q → Bool)
    (letter : A → B) (C : Finset Q) (hC : ClosedLetterClass step C)
    (hl : Function.Surjective letter) (q : Q) (hq : q ∈ C) (hm : mark q = true) (b : B) :
    ∃ r ∈ C, ∃ d, markedMacroEdge step mark letter q b r d := by
  obtain ⟨a,ha⟩ := hl b
  let s := step q a
  have hs : s ∈ C := hC.2.1 q hq a
  obtain ⟨w,hw⟩ := hC.2.2 s hs q hq
  let P (i : ℕ) := i ≤ w.length ∧ mark ((w.take i).foldl step s) = true
  have hex : ∃ i, P i := ⟨w.length,le_rfl,by rwa [List.take_length,hw]⟩
  let i := Nat.find hex
  let v := w.take i
  let r := v.foldl step s
  have hi := Nat.find_spec hex
  have hkeep : ∀ (u : List A) z, z ∈ C → u.foldl step z ∈ C := by
    intro u
    induction u with
    | nil => exact fun _ h => h
    | cons a u ih => exact fun z hz => ih (step z a) (hC.2.1 z hz a)
  refine ⟨r,hkeep v s hs,(v.length : ℤ)+1,hm,hi.2,a,v,ha,rfl,rfl,?_⟩
  intro j hj
  have hv : v.length = i := by
    have hl : i ≤ w.length := hi.1
    change (w.take i).length = i
    rw [List.length_take,min_eq_left hl]
  have hji : j < i := by rwa [hv] at hj
  have H : ¬ P j := Nat.find_min hex hji
  change mark ((v.take j).foldl step s) = false
  rw [show v.take j = w.take j by rw [show v = w.take i from rfl,List.take_take,min_eq_left hji.le]]
  cases h : mark ((w.take j).foldl step s)
  · rfl
  · exact (H ⟨hji.le.trans hi.1,h⟩).elim

end Agafonov.Algthermo.Heads
