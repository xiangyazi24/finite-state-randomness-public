module
public import Agafonov.Algthermo.Heads.SelectorParityLift
public import Agafonov.Algthermo.Heads.SelectorCrossTiming
@[expose] public section

/-!
# Parity and both retained roles in a reached selector class

The divergent adaptive selector of *Selection-based multi-head
Kamae–Weiss* (§3.14.6–10) uses a single reached lifted class.
The source-even and front-odd macro graphs have vertices in
that same class, and it inherits the unequal return ratios.
-/

namespace Agafonov.Algthermo.Heads

open Algthermo
open scoped Classical

/-- The retained parity is the entrance parity toggled once for every
selected letter in the physical word. -/
theorem selectorParityLift_run_snd {A Q : Type*} (S : Selector A Q) (s : Q × Bool) (w : List A) :
    ((selectorParityLift S).run s w).2 =
      if (S.select s.1 w).length%2 = 0 then s.2 else !s.2 := by
  induction w generalizing s with
  | nil => rfl
  | cons a w ih =>
      rw [Selector.run,ih]
      cases hk : S.keep s.1
      · simp only [selectorParityLift,Selector.select,hk,Bool.false_eq_true,ite_false]
      · simp only [selectorParityLift,Selector.select,hk,ite_true,List.length_cons]
        by_cases h : (S.select (S.step s.1 a) w).length%2 = 0
        · have h' : ¬ ((S.select (S.step s.1 a) w).length+1)%2 = 0 := by omega
          rw [ite_eq_left h,ite_eq_right h']
        · have h' : ((S.select (S.step s.1 a) w).length+1)%2 = 0 := by omega
          rw [ite_eq_right h,ite_eq_left h',Bool.not_not]

private theorem selector_run_fold_eq {A Q : Type*} (S : Selector A Q) (s : Q) (w : List A) :
    S.run s w = w.foldl S.step s := by
  induction w generalizing s with
  | nil => rfl
  | cons a w ih => exact ih (S.step s a)

private theorem liftClass_run_mem {A Q : Type} (S : Selector A Q) (D : Finset (Q × Bool))
    (hD : ClosedLetterClass (selectorParityLift S).step D) (s : Q × Bool) (hs : s ∈ D) (w : List A) :
    (selectorParityLift S).run s w ∈ D := by
  induction w generalizing s with
  | nil => exact hs
  | cons a w ih => exact ih _ (hD.2.1 s hs a)

/-- From a retained vertex, the reached closed lifted class contains
another retained vertex of the opposite parity. -/
theorem selectorParityLift_opposite_retained {A Q : Type} [Nonempty A] (S : Selector A Q)
    (D : Finset (Q × Bool)) (hD : ClosedLetterClass (selectorParityLift S).step D)
    (s : Q × Bool) (hs : s ∈ D) (hk : S.keep s.1 = true) :
    ∃ t ∈ D, S.keep t.1 = true ∧ t.2 = !s.2 := by
  let M := selectorParityLift S
  let a : A := Classical.choice inferInstance
  let p := M.step s a
  have hp : p ∈ D := hD.2.1 s hs a
  obtain ⟨w,hw⟩ := hD.2.2 p hp s hs
  have he : M.run p w = s := (selector_run_fold_eq M p w).trans hw
  have H : M.keep (M.run p w) = true := by rw [he]; exact hk
  obtain ⟨v,hv,hkeep⟩ := selector_first_keep_word M p w H
  let t := M.run p v
  have ht : t ∈ D := liftClass_run_mem S D hD p hp v
  have hsel : S.select p.1 v = [] := (selectorParityLift_select S p v).symm.trans hv
  refine ⟨t,ht,hkeep,?_⟩
  change (M.run p v).2 = !s.2
  rw [selectorParityLift_run_snd,hsel]
  simp only [List.length_nil,Nat.zero_mod,ite_true]
  change (if S.keep s.1 then !s.2 else s.2) = !s.2
  rw [ite_eq_left hk]

/-- The class reached from the initial lifted vertex contains both
retained parities and inherits the two unequal positive return ratios. -/
theorem selectorParityLift_bad_class {A Q : Type} [Fintype Q] [Nonempty A]
    (S : Selector A Q) (C : Finset Q) (hC : ClosedLetterClass S.step C)
    (s : Q × Bool) (hs : s.1 ∈ C) (z : Q) (hz : z ∈ C) (hk : S.keep z = true)
    (u v : List A) (hu : S.run z u = z) (hv : S.run z v = z)
    (hpu : 0 < (S.select z u).length) (hpv : 0 < (S.select z v).length)
    (hneq : (S.select z u).length*v.length ≠ (S.select z v).length*u.length) :
    ∃ D : Finset (Q × Bool), ClosedLetterClass (selectorParityLift S).step D ∧ s ∈ D ∧
      D.image Prod.fst = C ∧
      (∀ p : Bool, ∃ t ∈ D, S.keep t.1 = true ∧ t.2 = p) ∧
      ∃ t ∈ D, ∃ a b : List A,
        (selectorParityLift S).run t a = t ∧ (selectorParityLift S).run t b = t ∧
        0 < ((selectorParityLift S).select t a).length ∧ 0 < ((selectorParityLift S).select t b).length ∧
        ((selectorParityLift S).select t a).length*b.length ≠ ((selectorParityLift S).select t b).length*a.length := by
  obtain ⟨D,hD,hsD,_,hproj⟩ := selectorParityLift_reached_class S C hC s hs
  have hzD : z ∈ D.image Prod.fst := hproj.symm ▸ hz
  obtain ⟨t,ht,htz⟩ := Finset.mem_image.mp hzD
  have hkeep : S.keep t.1 = true := htz.symm ▸ hk
  obtain ⟨r,hr,hrk,hrp⟩ := selectorParityLift_opposite_retained S D hD t ht hkeep
  refine ⟨D,hD,hsD,hproj,?_,t,ht,u++u,v++v,?_,?_,?_,?_,?_⟩
  · intro p
    by_cases h : t.2 = p
    · exact ⟨t,ht,hkeep,h⟩
    · have he : (!t.2) = p := by cases h₁ : t.2 <;> cases p <;> simp_all
      exact ⟨r,hr,hrk,hrp.trans he⟩
  · exact selectorParityLift_double_return S t u (by rwa [htz])
  · exact selectorParityLift_double_return S t v (by rwa [htz])
  · rw [selectorParityLift_select,htz,Selector.select_append,hu,List.length_append]
    omega
  · rw [selectorParityLift_select,htz,Selector.select_append,hv,List.length_append]
    omega
  · rw [selectorParityLift_select,selectorParityLift_select,htz,Selector.select_append,hu,
      Selector.select_append,hv,List.length_append,List.length_append,List.length_append,List.length_append]
    intro he
    apply hneq
    have he' : 4*((S.select z u).length*v.length) = 4*((S.select z v).length*u.length) := by
      calc
        4*((S.select z u).length*v.length) = _ := by ring
        _ = _ := he
        _ = 4*((S.select z v).length*u.length) := by ring
    omega

end Agafonov.Algthermo.Heads
