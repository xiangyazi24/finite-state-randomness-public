module
public import Agafonov.Algthermo.Heads.MarkedClassPaths
public import Agafonov.Algthermo.Heads.SelectorCrossTiming
@[expose] public section

/-!
# From marked macro rigidity to physical duration bounds

The paired timing argument in *Selection-based multi-head
Kamae–Weiss* (§3.14.10) needs same-word duration comparisons
whose physical endpoints need not themselves be marked. A
common access word and uniformly bounded mark-free suffixes
complete the two paths before applying the macro merger.
-/

namespace Agafonov.Algthermo.Heads

open Algthermo
open scoped BigOperators Classical

noncomputable section

/-- The ordered marked labels agree with the corresponding selected
letters of the physical selector. -/
theorem markedTagWord_eq_select {A Q B : Type*} (S : Selector A Q) (letter : A → B)
    (s : Q) (w : List A) :
    markedTagWord S.step S.keep letter s w = (S.select s w).map letter := by
  induction w generalizing s with
  | nil => rfl
  | cons a w ih =>
      cases hk : S.keep s <;>
        simp [markedTagWord,Selector.select,hk,ih]

private theorem markedRun_eq_fold {A Q : Type*} (S : Selector A Q) (s : Q) (w : List A) :
    S.run s w = w.foldl S.step s := by
  induction w generalizing s with
  | nil => rfl
  | cons a w ih => exact ih (S.step s a)

private theorem markedFold_mem {A Q : Type} (S : Selector A Q) (C : Finset Q)
    (hC : ClosedLetterClass S.step C) (s : Q) (hs : s ∈ C) (w : List A) : w.foldl S.step s ∈ C := by
  induction w generalizing s with
  | nil => exact hs
  | cons a w ih => exact ih _ (hC.2.1 s hs a)

/-- If every pair of same-tag closed macro walks has the same duration,
there is a uniform physical duration difference bound for every pair of
same-tag words read from any common entrance in the closed class. -/
theorem markedClass_duration_bound {A Q : Type} {B : Type*} (S : Selector A Q) (letter : A → B)
    (C : Finset Q) (hC : ClosedLetterClass S.step C) (hl : Function.Surjective letter)
    (p : MarkedClassVertex C S.keep)
    (hrigid : ∀ s w b d,
      MacroCostPath (markedClassEdge S.step S.keep letter C) s w s b →
      MacroCostPath (markedClassEdge S.step S.keep letter C) s w s d → b = d) :
    ∃ K : ℕ, ∀ s ∈ C, ∀ u v : List A,
      markedTagWord S.step S.keep letter s u = markedTagWord S.step S.keep letter s v →
      u.length ≤ v.length+K := by
  obtain ⟨K,hK⟩ := macroCostPath_duration_bound (markedClassEdge S.step S.keep letter C)
    (markedClassEdge_total S.step S.keep letter C hC hl)
    (markedClassPath_connected S.step S.keep letter C hC) hrigid
  have hex (s : C) : ∃ w : List A,
      markedTagWord S.step S.keep letter s.val w = [] ∧ S.keep (w.foldl S.step s.val) = true := by
    obtain ⟨u,hu⟩ := hC.2.2 s.val s.property p.val.val p.val.property
    have h := selector_first_keep_word S s.val u (by rw [markedRun_eq_fold,hu]; exact p.property)
    obtain ⟨w,hw,hend⟩ := h
    exact ⟨w,by rw [markedTagWord_eq_select,hw]; rfl,by simpa only [markedRun_eq_fold] using hend⟩
  choose trail htrail using hex
  let L : ℕ := ∑ s : C, (trail s).length
  have hL (s : C) : (trail s).length ≤ L := Finset.single_le_sum
    (fun t _ => Nat.zero_le (trail t).length) (Finset.mem_univ s)
  refine ⟨K+L,?_⟩
  intro s hs u v he
  obtain ⟨a,ha⟩ := hC.2.2 p.val.val p.val.property s hs
  let pu : C := ⟨u.foldl S.step s,markedFold_mem S C hC s hs u⟩
  let pv : C := ⟨v.foldl S.step s,markedFold_mem S C hC s hs v⟩
  let U := (a++u)++trail pu
  let V := (a++v)++trail pv
  let q : MarkedClassVertex C S.keep := ⟨⟨(trail pu).foldl S.step pu.val,
      markedFold_mem S C hC pu.val pu.property (trail pu)⟩,(htrail pu).2⟩
  let r : MarkedClassVertex C S.keep := ⟨⟨(trail pv).foldl S.step pv.val,
      markedFold_mem S C hC pv.val pv.property (trail pv)⟩,(htrail pv).2⟩
  have hU : U.foldl S.step p.val.val = q.val.val := by
    dsimp [U,q,pu]
    rw [List.foldl_append,List.foldl_append,ha]
  have hV : V.foldl S.step p.val.val = r.val.val := by
    dsimp [V,r,pv]
    rw [List.foldl_append,List.foldl_append,ha]
  let w := markedTagWord S.step S.keep letter p.val.val a ++ markedTagWord S.step S.keep letter s u
  have htagsU : markedTagWord S.step S.keep letter p.val.val U = w := by
    dsimp [U,w]
    rw [markedTagWord_append,markedTagWord_append,List.foldl_append,ha]
    change (_ ++ _) ++ markedTagWord S.step S.keep letter pu.val (trail pu) = _
    rw [(htrail pu).1,List.append_nil]
  have htagsV : markedTagWord S.step S.keep letter p.val.val V = w := by
    dsimp [V,w]
    rw [markedTagWord_append,markedTagWord_append,List.foldl_append,ha]
    change (_ ++ _) ++ markedTagWord S.step S.keep letter pv.val (trail pv) = _
    rw [(htrail pv).1,List.append_nil,he]
  have hpathU := markedClassPath_factor S.step S.keep letter C hC p q U hU
  have hpathV := markedClassPath_factor S.step S.keep letter C hC p r V hV
  rw [htagsU] at hpathU
  rw [htagsV] at hpathV
  have h := hK p q r w (U.length : ℤ) (V.length : ℤ) hpathU hpathV
  have hlenU : U.length = a.length+u.length+(trail pu).length := by simp [U,Nat.add_assoc]
  have hlenV : V.length = a.length+v.length+(trail pv).length := by simp [V,Nat.add_assoc]
  have htrailV := hL pv
  omega

end
end Agafonov.Algthermo.Heads
