module
public import Agafonov.Algthermo.Heads.BlockReplay
public import Agafonov.Algthermo.Heads.SelectorExitRoots
public import Agafonov.Algthermo.Heads.SelectorMiddleReplay
@[expose] public section

/-!
# Replaying an old view without the source zone

In the noncontact argument for *Selection-based multi-head
Kamae–Weiss* (§3.9.2), past reads miss the source zone. Its letters
can be replaced by a fixed word of the same length. The middle
then comes from the disjoint fresh vector and the earlier prefix.
-/

namespace Agafonov.Algthermo.Heads

open Algthermo Multihead
open scoped Classical

noncomputable section

/-- Replace a finite vector of root coordinates while retaining
every value outside its image. -/
def selectorPatchRoots {I : Type*} {h : ℕ} (a : Fin h → I) (v : Fin h → Fin 2)
    (x : I → Fin 2) (i : I) : Fin 2 :=
  if hi : ∃ j, a j = i then v (Classical.choose hi) else x i

/-- At each fresh address, the patched tape gives the prescribed
coordinate of the vector. -/
theorem selectorPatchRoots_fresh {I : Type*} {h : ℕ} (a : Fin h → I) (v : Fin h → Fin 2)
    (x : I → Fin 2) (ha : Function.Injective a) (j : Fin h) :
    selectorPatchRoots a v x (a j) = v j := by
  have hj : ∃ j', a j' = a j := ⟨j,rfl⟩
  rw [selectorPatchRoots,dite_eq_left hj,ha (Classical.choose_spec hj)]

/-- Outside the fresh address range the patched tape is unchanged. -/
theorem selectorPatchRoots_base {I : Type*} {h : ℕ} (a : Fin h → I) (v : Fin h → Fin 2)
    (x : I → Fin 2) (i : I) (hi : ∀ j, a j ≠ i) :
    selectorPatchRoots a v x i = x i := by
  rw [selectorPatchRoots,dite_eq_right (fun ⟨j,hj⟩ => hi j hj)]

/-- Replacing an old interval by an equal-length word leaves the
capital factors unchanged when no old read window meets it. -/
theorem blockTrace_replace_hole {q k : ℕ} (G : AdaptiveMultiheadGambler (Fin 2) (Fin q) k)
    (s : Fin q) (p : Fin k → ℕ) (u v v' w target : List (Fin 2)) (he : v.length = v'.length)
    (hmiss : ∀ i t, p i ≤ t → t ≤ p i+target.length →
      t < u.length ∨ u.length+v.length ≤ t) :
    (blockTrace G ((u++v)++w) s p target).factors =
      (blockTrace G ((u++v')++w) s p target).factors := by
  have hlen : ((u++v)++w).length = ((u++v')++w).length := by simp only [List.length_append,he]
  apply (blockTrace_local G ((u++v)++w) ((u++v')++w) hlen s p target ?_).2.2
  intro i t _ hlo hhi
  rcases hmiss i t hlo hhi with h | h
  · have h₁ : t < (u++v).length := by simp only [List.length_append]; omega
    have h₂ : t < (u++v').length := by simp only [List.length_append]; omega
    rw [List.getElem_append_left h₁,List.getElem_append_left h₂,
      List.getElem_append_left h,List.getElem_append_left h]
  · have h₁ : (u++v).length ≤ t := by simpa only [List.length_append] using h
    have h₂ : (u++v').length ≤ t := by simpa only [List.length_append,← he] using h
    rw [List.getElem_append_right h₁,List.getElem_append_right h₂]
    have hi : t-(u++v).length = t-(u++v').length := by simp only [List.length_append,he]
    apply Option.some.inj
    simp only [← List.getElem?_eq_getElem]
    rw [hi]

end
end Agafonov.Algthermo.Heads
