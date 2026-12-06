module
public import Agafonov.Algthermo.SelectorCycles
@[expose] public section

/-!
# Reached closed classes of a retaining parity lift

The adaptive selector construction in *Selection-based multi-head
Kamae–Weiss* (§3.14.6) uses the lifted component actually reached
by the prescribed prefix. Each reached component projects onto
the base class. Doubling a base return always returns to the
same lifted vertex and preserves the return ratio.
-/

namespace Agafonov.Algthermo.Heads

open Algthermo
open scoped Classical

/-- Track parity of the number of retained letters. -/
def selectorParityLift {A Q : Type*} (S : Selector A Q) : Selector A (Q × Bool) where
  start := (S.start,false)
  keep q := S.keep q.1
  step q a := (S.step q.1 a,if S.keep q.1 then !q.2 else q.2)

private def flipParity {Q : Type*} (q : Q × Bool) : Q × Bool := (q.1,!q.2)

/-- Projection of a lifted finite path is its original path. -/
theorem selectorParityLift_run_fst {A Q : Type*} (S : Selector A Q) (s : Q × Bool)
    (w : List A) : ((selectorParityLift S).run s w).1 = S.run s.1 w := by
  induction w generalizing s with
  | nil => rfl
  | cons a w ih => exact ih ((selectorParityLift S).step s a)

private theorem selectorParityLift_run_flip {A Q : Type*} (S : Selector A Q) (s : Q × Bool)
    (w : List A) : (selectorParityLift S).run (flipParity s) w = flipParity ((selectorParityLift S).run s w) := by
  induction w generalizing s with
  | nil => rfl
  | cons a w ih =>
      have H : (selectorParityLift S).step (flipParity s) a = flipParity ((selectorParityLift S).step s a) := by
        cases h : S.keep s.1 <;> simp [selectorParityLift,flipParity,h]
      change (selectorParityLift S).run ((selectorParityLift S).step (flipParity s) a) w =
        flipParity ((selectorParityLift S).run ((selectorParityLift S).step s a) w)
      rw [H,ih]

/-- The parity lift retains the same letters. -/
theorem selectorParityLift_select {A Q : Type*} (S : Selector A Q) (s : Q × Bool)
    (w : List A) : (selectorParityLift S).select s w = S.select s.1 w := by
  induction w generalizing s with
  | nil => rfl
  | cons a w ih =>
      rw [Selector.select,Selector.select,ih]
      rfl

private theorem parity_mem_of_run {A Q : Type} (S : Selector A Q) (C : Finset Q)
    (hC : ClosedLetterClass S.step C) (s : Q) (hs : s ∈ C) (w : List A) : S.run s w ∈ C := by
  induction w generalizing s with
  | nil => exact hs
  | cons a w ih => exact ih (S.step s a) (hC.2.1 s hs a)

/-- Doubling a closed walk closes the parity lift at either
initial parity. -/
theorem selectorParityLift_double_return {A Q : Type*} (S : Selector A Q) (s : Q × Bool)
    (w : List A) (hw : S.run s.1 w = s.1) : (selectorParityLift S).run s (w++w) = s := by
  let M := selectorParityLift S
  let t := M.run s w
  have ht : t.1 = s.1 := (selectorParityLift_run_fst S s w).trans hw
  have ht₂ (a b : Bool) : a = b ∨ a = !b := by cases a <;> cases b <;> decide
  rw [Selector.run_append]
  rcases ht₂ t.2 s.2 with h|h
  · have he : t = s := Prod.ext ht h
    change M.run t w = s
    rw [he]
    exact he
  · have he : t = flipParity s := Prod.ext ht h
    change M.run t w = s
    rw [he,selectorParityLift_run_flip,← show t = M.run s w from rfl,he]
    simp [flipParity]

/-- The component reached by one lift of a base vertex is
closed and projects onto the whole closed base class. -/
theorem selectorParityLift_reached_class {A Q : Type} [Fintype Q] (S : Selector A Q)
    (C : Finset Q) (hC : ClosedLetterClass S.step C) (s : Q × Bool) (hs : s.1 ∈ C) :
    ∃ D : Finset (Q × Bool), ClosedLetterClass (selectorParityLift S).step D ∧ s ∈ D ∧
      (∀ v, v ∈ D ↔ ∃ w, (selectorParityLift S).run s w = v) ∧ D.image Prod.fst = C := by
  classical
  let M := selectorParityLift S
  let D := Finset.univ.filter (fun v => ∃ w, M.run s w = v)
  have hmem (v : Q × Bool) : v ∈ D ↔ ∃ w, M.run s w = v := by simp [D]
  have hsD : s ∈ D := (hmem s).mpr ⟨[],rfl⟩
  have hproject (v : Q × Bool) (hv : v ∈ D) : v.1 ∈ C := by
    obtain ⟨w,rfl⟩ := (hmem v).mp hv
    exact (selectorParityLift_run_fst S s w).symm ▸ parity_mem_of_run S C hC s.1 hs w
  have hfold (T : Selector A (Q × Bool)) (v : Q × Bool) (w : List A) : T.run v w = w.foldl T.step v := by
    induction w generalizing v with
    | nil => rfl
    | cons a w ih => exact ih (T.step v a)
  have hbase (v : Q) (w : List A) : S.run v w = w.foldl S.step v := by
    induction w generalizing v with
    | nil => rfl
    | cons a w ih => exact ih (S.step v a)
  have hreturn (v : Q × Bool) (hv : v ∈ D) : ∃ w, M.run v w = s := by
    obtain ⟨a,ha⟩ := (hmem v).mp hv
    obtain ⟨b,hb⟩ := hC.2.2 v.1 (hproject v hv) s.1 hs
    have hg : S.run s.1 (a++b) = s.1 := by
      rw [Selector.run_append,← selectorParityLift_run_fst S s a,ha,hbase,hb]
    refine ⟨b++a++b,?_⟩
    rw [List.append_assoc,Selector.run_append]
    have H := selectorParityLift_double_return S s (a++b) hg
    rw [Selector.run_append M s (a++b),Selector.run_append M s a b,ha] at H
    exact H
  refine ⟨D,⟨⟨s,hsD⟩,?_,?_⟩,hsD,hmem,?_⟩
  · intro v hv a
    obtain ⟨w,hw⟩ := (hmem v).mp hv
    exact (hmem _).mpr ⟨w++[a],by rw [Selector.run_append,hw]; rfl⟩
  · intro v hv z hz
    obtain ⟨a,ha⟩ := hreturn v hv
    obtain ⟨b,hb⟩ := (hmem z).mp hz
    exact ⟨a++b,by rw [← hfold,Selector.run_append,ha,hb]⟩
  · ext v
    constructor
    · rintro h
      obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp h
      exact hproject z hz
    · intro hv
      obtain ⟨a,ha⟩ := hC.2.2 s.1 hs v hv
      exact Finset.mem_image.mpr ⟨M.run s a,(hmem _).mpr ⟨a,rfl⟩,
        (selectorParityLift_run_fst S s a).trans ((hbase s.1 a).trans ha)⟩

end Agafonov.Algthermo.Heads
