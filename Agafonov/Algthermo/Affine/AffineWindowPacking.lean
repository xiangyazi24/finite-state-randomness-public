module
public import Agafonov.Algthermo.Affine.PastCoordinates
@[expose] public section

/-!
# Affine window overlap

The affine addresses of a dilated window can be merged into a common
set of coordinates. Each master coordinate is used by at most one
window for any fixed source role (KR, §6.2).
-/

namespace Agafonov.Algthermo.Affine
open Agafonov.Algthermo
noncomputable section

/-- Express the source form at the shifted, dilated time. -/
def affineAtWindow (f : AffineForm) (a c : ℕ) (ha : 0 < a) : AffineForm where
  slope := f.slope * a
  positive := Nat.mul_pos f.positive ha
  offset := (f.slope : ℤ) * (c : ℤ) + f.offset

/-- Dilated addresses agree even when the source form clips a negative address. -/
theorem affineAtWindow_cell (f : AffineForm) {a : ℕ} (ha : 0 < a) (c n : ℕ) :
    (affineAtWindow f a c ha).cell n = f.cell (a * n + c) := by
  unfold AffineForm.cell
  congr 1
  dsimp only [affineAtWindow]
  push_cast
  ring

/-- For a fixed source role the transformed form recovers both the
dilation and the offset of the window. -/
theorem affineAtWindow_window_injective (f : AffineForm) :
    Function.Injective (fun ac : {a : ℕ // 0 < a} × ℕ =>
      affineAtWindow f ac.1 ac.2 ac.1.2) := by
  intro a b he
  have hs := congrArg AffineForm.slope he
  have ho := congrArg AffineForm.offset he
  change f.slope * a.1.val = f.slope * b.1.val at hs
  change (f.slope : ℤ) * (a.2 : ℤ) + f.offset =
    (f.slope : ℤ) * (b.2 : ℤ) + f.offset at ho
  have hne : (f.slope : ℤ) ≠ 0 := by exact_mod_cast f.positive.ne'
  apply Prod.ext
  · apply Subtype.ext
    have h : (f.slope : ℤ) * (a.1.val : ℤ) = (f.slope : ℤ) * (b.1.val : ℤ) := by
      exact_mod_cast hs
    exact_mod_cast (Int.mul_eq_mul_left_iff hne).mp h
  · exact_mod_cast (Int.mul_eq_mul_left_iff hne).mp (add_right_cancel ho)

/-- In a fixed positive dilation and offset, distinct source forms
remain distinct. -/
theorem affineAtWindow_source_injective {a c : ℕ} (ha : 0 < a) :
    Function.Injective (fun f => affineAtWindow f a c ha) := by
  intro f g he
  have hs := congrArg AffineForm.slope he
  have ho := congrArg AffineForm.offset he
  change f.slope * a = g.slope * a at hs
  have ha' : (a : ℤ) ≠ 0 := by exact_mod_cast ha.ne'
  have hsZ : (a : ℤ) * (f.slope : ℤ) = (a : ℤ) * (g.slope : ℤ) := by
    have h : a * f.slope = a * g.slope := by simpa only [mul_comm a] using hs
    exact_mod_cast h
  have hs' : f.slope = g.slope := by exact_mod_cast (Int.mul_eq_mul_left_iff ha').mp hsZ
  change (f.slope : ℤ) * (c : ℤ) + f.offset =
    (g.slope : ℤ) * (c : ℤ) + g.offset at ho
  rw [hs'] at ho
  exact affineForm_pair_injective (Prod.ext hs' (add_left_cancel ho))

/-- A given master coordinate is used by at most as many windows as
there are source roles. -/
theorem card_windows_using_form_le {I : Type*} [Fintype I] (f : I → AffineForm)
    (W : Finset ({a : ℕ // 0 < a} × ℕ)) (g : AffineForm) :
    (W.filter fun w => ∃ i, affineAtWindow (f i) w.1 w.2 w.1.2 = g).card ≤
      Fintype.card I := by
  classical
  let U := W.filter fun w => ∃ i, affineAtWindow (f i) w.1 w.2 w.1.2 = g
  let role (w : U) : I := Classical.choose ((Finset.mem_filter.mp w.2).2)
  have hr (w : U) : affineAtWindow (f (role w)) w.1.1 w.1.2 w.1.1.2 = g :=
    Classical.choose_spec (Finset.mem_filter.mp w.2).2
  have hinj : Function.Injective role := by
    intro w w' h
    apply Subtype.ext
    apply affineAtWindow_window_injective (f (role w'))
    simpa only [h] using (hr w).trans (hr w').symm
  exact (Fintype.card_coe U) ▸ Fintype.card_le_of_injective role hinj

end

end Agafonov.Algthermo.Affine
