module
public import Agafonov.Algthermo.Heads.SelectorRestartLaw
public import Agafonov.Algthermo.Heads.FairRootCylinderProduct
@[expose] public section

/-!
# Exact product of marked physical history masses at a common rank

The free paired process in *Selection-based multi-head
Kamae–Weiss* (§3.14.10) is a succession of synchronized
pre-read cuts. Joint stopped history cylinders can restart
with independent arrays for the next block under the same law.
-/

namespace Agafonov.Algthermo.Heads

open Algthermo MeasureTheory
open scoped ENNReal Classical

/-- Joining two prescribed physical histories at a synchronized
rank multiplies their joint cylinder masses. The second pair is
read from the two reached controls and cached trailer letters. -/
theorem selectorPairedHistory_append_mass {q : ℕ} (R : SelectionRule 2 1 (Fin q))
    (s t : Fin q × Fin 2) (u v a b : List (Fin 2 × Fin 2)) (B : ℕ)
    (hu : selectorClockBoundary R s false B u) (hv : selectorClockBoundary R t true B v) :
    let s' := (selectorFreeReadState R s false u).vertex
    let t' := (selectorFreeReadState R t true v).vertex
    fairRootLaw SelectorPairedRoots {x | selectorPairedWord R s false x (u++a).length = u++a ∧
        selectorPairedWord R t true x (v++b).length = v++b} =
      fairRootLaw SelectorPairedRoots {x | selectorPairedWord R s false x u.length = u ∧
        selectorPairedWord R t true x v.length = v} *
      fairRootLaw SelectorPairedRoots {x | selectorPairedWord R s' false x a.length = a ∧
        selectorPairedWord R t' true x b.length = b} := by
  intro s' t'
  let offset := selectorPairedHistoryOffset R s t u v
  let shift := selectorPairedOffset B offset
  let P : Set (SelectorPairedRoots → Fin 2) := {x | selectorPairedWord R s false x u.length = u ∧
    selectorPairedWord R t true x v.length = v}
  let E : Set (SelectorPairedRoots → Fin 2) := {x | selectorPairedWord R s' false x a.length = a ∧
    selectorPairedWord R t' true x b.length = b}
  let Q := Sum.elim (selectorPairedHistoryQueries R s false u) (selectorPairedHistoryQueries R t true v)
  let W := Sum.elim (causalPairQueryValues u) (causalPairQueryValues v)
  let Q' := Sum.elim (selectorPairedHistoryQueries R s' false a) (selectorPairedHistoryQueries R t' true b)
  let W' := Sum.elim (causalPairQueryValues a) (causalPairQueryValues b)
  have hku := ((selectorSharedStop_iff R s false B u).mp hu).2
  have hkv := ((selectorSharedStop_iff R t true B v).mp hv).2
  have htagsU : (selectorSharedWord R s false u).length = B := hu.2
  have htagsV : (selectorSharedWord R t true v).length = B := hv.2
  have hfresh : ∀ i j, Q i ≠ shift (Q' j) := by
    rintro (i|i) (j|j)
    · exact selectorPairedRestart_sameSide_fresh R s false u a B hku offset rfl i j
    · exact selectorPairedRestart_crossSide_fresh R s false true (by decide) u B htagsU offset i
        (causalPairQueries (selectorFreeLeaderRoot R t' true) (selectorFreeTrailerRoot R t' true) b j)
    · exact selectorPairedRestart_crossSide_fresh R t true false (by decide) v B htagsV offset i
        (causalPairQueries (selectorFreeLeaderRoot R s' false) (selectorFreeTrailerRoot R s' false) a j)
    · exact selectorPairedRestart_sameSide_fresh R t true v b B hkv offset rfl i j
  have hP : P = {x | ∀ i, x (Q i) = W i} := by
    ext x
    change (selectorPairedWord R s false x u.length = u ∧ selectorPairedWord R t true x v.length = v) ↔ _
    rw [selectorPairedHistory_iff,selectorPairedHistory_iff]
    constructor
    · rintro ⟨h₀,h₁⟩ (i|i)
      · exact h₀ i
      · exact h₁ i
    · exact fun h => ⟨fun i => h (.inl i),fun i => h (.inr i)⟩
  have hE : E = {x | ∀ i, x (Q' i) = W' i} := by
    ext x
    change (selectorPairedWord R s' false x a.length = a ∧ selectorPairedWord R t' true x b.length = b) ↔ _
    rw [selectorPairedHistory_iff,selectorPairedHistory_iff]
    constructor
    · rintro ⟨h₀,h₁⟩ (i|i)
      · exact h₀ i
      · exact h₁ i
    · exact fun h => ⟨fun i => h (.inl i),fun i => h (.inr i)⟩
  have hprefix (s : Fin q × Fin 2) (p : Bool) (x : SelectorPairedRoots → Fin 2)
      (w w' : List (Fin 2 × Fin 2)) (h : selectorPairedWord R s p x (w++w').length = w++w') :
      selectorPairedWord R s p x w.length = w := by
    have H := causalPairWord_take (selectorPairedRoot p ∘ selectorFreeLeaderRoot R s p)
      (fun w a => selectorPairedRoot p (selectorFreeTrailerRoot R s p w a)) x (w++w').length w.length
      (by simp only [List.length_append]; omega)
    change (selectorPairedWord R s p x (w++w').length).take w.length = selectorPairedWord R s p x w.length at H
    rw [h,List.take_append_of_le_length le_rfl,List.take_length] at H
    exact H.symm
  have he : {x : SelectorPairedRoots → Fin 2 | selectorPairedWord R s false x (u++a).length = u++a ∧
      selectorPairedWord R t true x (v++b).length = v++b} =
      {x | x ∈ P ∧ x ∘ shift ∈ E} := by
    ext x
    change (_ ∧ _) ↔ (x ∈ P ∧ x ∘ shift ∈ E)
    constructor
    · rintro ⟨h₀,h₁⟩
      have hp₀ := hprefix s false x u a h₀
      have hp₁ := hprefix t true x v b h₁
      have hr₀ := selectorPairedWord_restart R s false x u B a.length hp₀ hku offset rfl
      have hr₁ := selectorPairedWord_restart R t true x v B b.length hp₁ hkv offset rfl
      rw [List.length_append,hr₀] at h₀
      rw [List.length_append,hr₁] at h₁
      exact ⟨⟨hp₀,hp₁⟩,⟨List.append_cancel_left h₀,List.append_cancel_left h₁⟩⟩
    · rintro ⟨⟨hp₀,hp₁⟩,⟨hr₀,hr₁⟩⟩
      rw [List.length_append,selectorPairedWord_restart R s false x u B a.length hp₀ hku offset rfl,hr₀]
      rw [List.length_append,selectorPairedWord_restart R t true x v B b.length hp₁ hkv offset rfl,hr₁]
      exact ⟨rfl,rfl⟩
  rw [he]
  change fairRootLaw SelectorPairedRoots {x | x ∈ P ∧ x ∘ shift ∈ E} =
    fairRootLaw SelectorPairedRoots P * fairRootLaw SelectorPairedRoots E
  rw [hP,hE]
  exact fairRoot_cylinderProduct Q Q' W W' shift (selectorPairedOffset_injective B offset) hfresh

end Agafonov.Algthermo.Heads
