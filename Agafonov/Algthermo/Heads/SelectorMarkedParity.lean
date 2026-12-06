module
public import Agafonov.Algthermo.Heads.SelectorParityClass
public import Agafonov.Algthermo.Heads.MarkedClassRigidity
@[expose] public section

/-!
# A variable-duration retained parity in the lifted selector

For the paired physical clocks in *Selection-based multi-head
Kamae–Weiss* (§3.14.10), a common reached parity class with
unequal retention ratios cannot have rigid macro graphs for
both designated streams. One of the two supplies unequal
physical durations for the same shared label word.
-/

namespace Agafonov.Algthermo.Heads

open Algthermo
open scoped Classical

/-- The lifted selector with only one designated retention parity
marked. Its physical transition is the full retention-parity lift. -/
def selectorMarkedParity {A Q : Type*} (S : Selector A Q) (p : Bool) : Selector A (Q × Bool) where
  start := (S.start,false)
  step := (selectorParityLift S).step
  keep z := S.keep z.1 && (z.2 == p)

/-- The marked physical labels are exactly the appropriate parity
subsequence of the original selected word. -/
theorem selectorMarkedParity_tags {A Q B : Type*} (S : Selector A Q) (f : A → B)
    (p : Bool) (s : Q × Bool) (w : List A) :
    markedTagWord (selectorMarkedParity S p).step (selectorMarkedParity S p).keep f s w =
      if s.2 = p then (selectorParitySplit ((S.select s.1 w).map f)).1
      else (selectorParitySplit ((S.select s.1 w).map f)).2 := by
  induction w generalizing s with
  | nil => simp [markedTagWord,Selector.select,selectorParitySplit]
  | cons a w ih =>
      rw [markedTagWord,ih,Selector.select]
      cases hk : S.keep s.1 <;> cases hs : s.2 <;> cases hp : p <;>
        simp [selectorMarkedParity,selectorParityLift,selectorParitySplit,hk,hs]

/-- One designated shared stream has two closed macro paths spelling
the same tag word and carrying unequal physical duration. Both roles
are taken in the same reached lifted communicating class. -/
theorem selectorMarkedParity_variable {A Q : Type} {B : Type*} (S : Selector A Q) (f : A → B)
    (hf : Function.Surjective f) (C : Finset Q) (hC : ClosedLetterClass S.step C)
    (D : Finset (Q × Bool)) (hD : ClosedLetterClass (selectorParityLift S).step D)
    (hproj : D.image Prod.fst = C) (hret : ∀ p : Bool, ∃ t ∈ D, S.keep t.1 = true ∧ t.2 = p)
    (z : Q) (hz : z ∈ C) (hk : S.keep z = true) (u v : List A)
    (hu : S.run z u = z) (hv : S.run z v = z)
    (hneq : (S.select z u).length*v.length ≠ (S.select z v).length*u.length) :
    ∃ p : Bool, ∃ t : MarkedClassVertex D (selectorMarkedParity S p).keep,
      ∃ w : List B, ∃ b d : ℤ,
        MacroCostPath (markedClassEdge (selectorMarkedParity S p).step (selectorMarkedParity S p).keep f D) t w t b ∧
        MacroCostPath (markedClassEdge (selectorMarkedParity S p).step (selectorMarkedParity S p).keep f D) t w t d ∧ b ≠ d := by
  by_contra h
  have hrigid (p : Bool) (s : MarkedClassVertex D (selectorMarkedParity S p).keep)
      (w : List B) (b d : ℤ)
      (hb : MacroCostPath (markedClassEdge (selectorMarkedParity S p).step (selectorMarkedParity S p).keep f D) s w s b)
      (hd : MacroCostPath (markedClassEdge (selectorMarkedParity S p).step (selectorMarkedParity S p).keep f D) s w s d) : b = d := by
    by_contra hne
    exact h ⟨p,s,w,b,d,hb,hd,hne⟩
  have hbound (p : Bool) : ∃ K : ℕ, ∀ s ∈ D, ∀ a b : List A,
      markedTagWord (selectorMarkedParity S p).step (selectorMarkedParity S p).keep f s a =
        markedTagWord (selectorMarkedParity S p).step (selectorMarkedParity S p).keep f s b →
      a.length ≤ b.length+K := by
    obtain ⟨t,ht,htk,htp⟩ := hret p
    let s : MarkedClassVertex D (selectorMarkedParity S p).keep := ⟨⟨t,ht⟩,by simp [selectorMarkedParity,htk,htp]⟩
    exact markedClass_duration_bound (selectorMarkedParity S p) f D hD hf s (hrigid p)
  have hzD : z ∈ D.image Prod.fst := hproj.symm ▸ hz
  obtain ⟨t,ht,htz⟩ := Finset.mem_image.mp hzD
  obtain ⟨K,hK⟩ := hbound t.2
  obtain ⟨L,hL⟩ := hbound (!t.2)
  have heven : ∀ a b : List A, (S.select z a).length = (S.select z b).length →
      (selectorParitySplit ((S.select z a).map f)).1 = (selectorParitySplit ((S.select z b).map f)).1 →
      a.length ≤ b.length+K := by
    intro a b _ htag
    apply hK t ht a b
    rw [selectorMarkedParity_tags,selectorMarkedParity_tags,htz]
    simpa using htag
  have hodd : ∀ a b : List A, (S.select z a).length = (S.select z b).length →
      (selectorParitySplit ((S.select z a).map f)).2 = (selectorParitySplit ((S.select z b).map f)).2 →
      a.length ≤ b.length+L := by
    intro a b _ htag
    apply hL t ht a b
    rw [selectorMarkedParity_tags,selectorMarkedParity_tags,htz]
    have hpar : ¬ t.2 = !t.2 := by cases t.2 <;> decide
    simpa only [ite_eq_right hpar] using htag
  rcases selectorClass_parity_duration_variation S f C hC z hz hk u v hu hv hneq with hbad|hbad
  · exact hbad ⟨K,heven⟩
  · exact hbad ⟨L,hodd⟩

end Agafonov.Algthermo.Heads
