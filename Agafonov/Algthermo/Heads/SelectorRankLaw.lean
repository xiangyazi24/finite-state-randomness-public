module
public import Agafonov.Algthermo.Heads.SelectorRankBlocks
public import Agafonov.Algthermo.Heads.FairRootCylinders
@[expose] public section

/-!
# Fair word cylinders of a fixed selected count

To bound selection-time atoms in the unbalanced case of
*Selection-based multi-head Kamae–Weiss* (§3.9.3), stop at a
retained state after a prescribed number of selections. Valid
stop words form a prefix code, so a fair physical word assigns
each one exactly its individual cylinder mass.
-/

namespace Agafonov.Algthermo.Heads

open Algthermo MeasureTheory Multihead
open scoped ENNReal Classical

/-- A word stops at a retained state with the specified number
of selected letters already consumed. -/
def selectorRankStop {q : ℕ} (S : Selector (Fin 2) (Fin q)) (s : Fin q)
    (k : ℕ) (w : List (Fin 2)) : Prop :=
  (S.select s w).length = k ∧ S.keep (S.run s w) = true

/-- Different words at the same retained rank have disjoint
cylinders on the physical word. -/
theorem selectorRankStop_cylinders_disjoint {q : ℕ}
    (S : Selector (Fin 2) (Fin q)) (s : Fin q) (k : ℕ)
    (u v : List (Fin 2)) (hu : selectorRankStop S s k u) (hv : selectorRankStop S s k v)
    (hne : u ≠ v) :
    Disjoint {f : ℕ → Fin 2 | prefixList f u.length = u}
      {f : ℕ → Fin 2 | prefixList f v.length = v} := by
  apply Set.disjoint_left.mpr
  intro f huf hvf
  change prefixList f u.length = u at huf
  change prefixList f v.length = v at hvf
  have hordered (a b : List (Fin 2)) (ha : selectorRankStop S s k a)
      (hb : selectorRankStop S s k b) (haf : prefixList f a.length = a)
      (hbf : prefixList f b.length = b) (hlen : a.length ≤ b.length) : a = b := by
    let rest := prefixList (fun i => f (a.length+i)) (b.length-a.length)
    have he := prefix_add f a.length (b.length-a.length)
    rw [Nat.add_sub_of_le hlen,haf,hbf] at he
    have hrest : rest = [] :=
      selectorRankBlock_no_extension S s a b rest ha.2 (ha.1.trans hb.1.symm) he.symm
    simpa only [rest,hrest,List.append_nil] using he.symm
  rcases le_total u.length v.length with h | h
  · exact hne (hordered u v hu hv huf hvf h)
  · exact hne (hordered v u hv hu hvf huf h).symm

/-- A stop cylinder of any admissible length has its ordinary
fair-word mass. -/
theorem selectorRankStop_cylinder_mass (w : List (Fin 2)) :
    fairRootLaw ℕ {f | prefixList f w.length = w} = ((2 : ℝ≥0∞)⁻¹)^w.length := by
  let v : Fin w.length → Fin 2 := fun i => w[i.val]
  have he : {f : ℕ → Fin 2 | prefixList f w.length = w} =
      {f : ℕ → Fin 2 | ∀ i : Fin w.length, f i.val = v i} := by
    ext f
    constructor
    · intro h i
      change prefixList f w.length = w at h
      change f i.val = w[i.val]
      have H : List.ofFn (fun j : Fin w.length => f j.val) = List.ofFn v := by
        rw [List.ofFn_getElem]
        exact h
      exact congrFun (List.ofFn_inj.mp H) i
    · intro h
      apply List.ext_getElem (prefix_length _ _)
      intro i _ hi
      simpa only [prefixList,List.getElem_ofFn,v] using h ⟨i,hi⟩
  rw [he]
  simpa only [Fintype.card_fin] using fairRoot_injective_mass
    (fun i : Fin w.length => i.val) v (fun _ _ h => Fin.ext h)

/-- Two distinguished stop cylinders of different lengths can
each carry the same fixed submass. In the shorter branch one
pads by fixed unread root letters to obtain that submass. -/
theorem selectorRankStop_equal_submass {q : ℕ}
    (S : Selector (Fin 2) (Fin q)) (s : Fin q) (k L : ℕ) (u v : List (Fin 2))
    (hu : selectorRankStop S s k u) (hv : selectorRankStop S s k v)
    (hne : u ≠ v) (huL : u.length ≤ L) (hvL : v.length ≤ L) :
    ∃ U V : Set (ℕ → Fin 2),
      U ⊆ {f | prefixList f u.length = u} ∧
      V ⊆ {f | prefixList f v.length = v} ∧ Disjoint U V ∧
      fairRootLaw ℕ U = ((2 : ℝ≥0∞)⁻¹)^L ∧
      fairRootLaw ℕ V = ((2 : ℝ≥0∞)⁻¹)^L := by
  let pad (w : List (Fin 2)) := w++List.replicate (L-w.length) 0
  let U : Set (ℕ → Fin 2) := {f | prefixList f (pad u).length = pad u}
  let V : Set (ℕ → Fin 2) := {f | prefixList f (pad v).length = pad v}
  have hlen (w : List (Fin 2)) (hw : w.length ≤ L) : (pad w).length = L := by
    simp [pad,Nat.add_sub_of_le hw]
  have hsub (w : List (Fin 2)) (hw : w.length ≤ L) :
      {f : ℕ → Fin 2 | prefixList f (pad w).length = pad w} ⊆
        {f : ℕ → Fin 2 | prefixList f w.length = w} := by
    intro f hf
    have h := congrArg (List.take w.length) hf
    rw [hlen w hw] at h
    have hh := prefix_add f w.length (L-w.length)
    rw [Nat.add_sub_of_le hw] at hh
    rw [hh] at h
    simpa [pad,List.take_left,List.take_left' (prefix_length f w.length)] using h
  have hu' := hsub u huL
  have hv' := hsub v hvL
  refine ⟨U,V,hu',hv',(selectorRankStop_cylinders_disjoint S s k u v hu hv hne).mono hu' hv',?_,?_⟩
  · unfold U
    rw [selectorRankStop_cylinder_mass,hlen u huL]
  · unfold V
    rw [selectorRankStop_cylinder_mass,hlen v hvL]

end Agafonov.Algthermo.Heads
