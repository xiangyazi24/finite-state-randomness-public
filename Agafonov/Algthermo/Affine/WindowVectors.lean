module
public import Agafonov.Algthermo.Affine.WindowEntropy
public import Agafonov.Algthermo.NormalOutput
@[expose] public section

/-!
# Finite affine-window traces

The padded lists in truncated entropy and their finite coordinate
vectors give the same sample partitions (note 35, §§3.2–3.3 and KR §6.2).
-/

namespace Agafonov.Algthermo.Affine
open Agafonov.Algthermo
noncomputable section

/-- A coordinate is specified by its dilation and offset in that row. -/
abbrev WindowSlot (D : Finset ℕ) (R : ℕ) := Σ a : D, Fin (a.val * R)

/-- The padded mask vector with one slot per dilation, offset and form. -/
def affineWindowVector {A : Type*} (z : ℕ → A) (F : List AffineForm)
    (D : Finset ℕ) (R N t : ℕ) :
    (WindowSlot D R × Fin F.length) → Option A :=
  fun ⟨⟨a, c⟩, j⟩ => if a.val * t ≤ N then
    some (z ((F.get j).cell (a.val * t + c.val))) else none

/-- The padded row list used in the definition of truncated entropy. -/
def affineWindowRows {A : Type*} (z : ℕ → A) (F : List AffineForm)
    (D : Finset ℕ) (R N t : ℕ) : List (List (List (Option A))) :=
  D.toList.map (fun a => (List.range (a*R)).map (fun c =>
    F.map (fun f => if a*t ≤ N then some (z (f.cell (a*t+c))) else none)))

/-- The set of dilations still active at one parameter. -/
def affineWindowActivity (D : Finset ℕ) (N t : ℕ) : Finset ℕ :=
  D.filter (fun a => a * t ≤ N)

private theorem map_eq_iff_of_mem {I Y : Type*} (f g : I → Y) (L : List I) :
    L.map f = L.map g ↔ ∀ i ∈ L, f i = g i := by
  induction L with
  | nil => simp
  | cons a L ih => simp only [List.map_cons, List.cons.injEq, ih, List.forall_mem_cons]

/-- Equal vectors and equal row lists define the same equivalence relation. -/
theorem affineWindowRows_eq_iff_vector {A : Type*} (z : ℕ → A) (F : List AffineForm)
    (D : Finset ℕ) (R N s t : ℕ) :
    affineWindowRows z F D R N s = affineWindowRows z F D R N t ↔
      affineWindowVector z F D R N s = affineWindowVector z F D R N t := by
  classical
  unfold affineWindowRows
  simp only [map_eq_iff_of_mem, Finset.mem_toList, List.mem_range]
  constructor
  · intro H
    funext p
    rcases p with ⟨⟨a, c⟩, j⟩
    exact H a.val a.2 c.val c.2 (F.get j) (List.get_mem _ _)
  · intro H a ha c hc f hf
    obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hf
    exact congrFun H (⟨⟨a, ha⟩, ⟨c, hc⟩⟩, j)

/-- Empirical block entropy is unchanged by passing from lists to
their finite coordinate vectors. -/
theorem conditionalBits_affineWindowRows_eq_vector {A : Type*}
    (z : ℕ → A) (F : List AffineForm) (D : Finset ℕ) (R N : ℕ) :
    conditionalBits (affineWindowRows z F D R N) (affineWindowActivity D N) N =
      conditionalBits (affineWindowVector z F D R N) (affineWindowActivity D N) N := by
  exact conditionalBits_congr_observations _ _ _ N
    (affineWindowRows_eq_iff_vector z F D R N)

end

end Agafonov.Algthermo.Affine
