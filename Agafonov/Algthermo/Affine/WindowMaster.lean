module
public import Agafonov.Algthermo.Affine.AffineWindowPacking
public import Agafonov.Algthermo.Affine.WindowVectors
public import Agafonov.Algthermo.AffineTupleUniform
@[expose] public section

/-!
# A common source alphabet for affine windows

Distinct transformed forms are merged into a single tuple. Each
source window embeds into the master tuple and each master coordinate
is used at most once per source role (KR, §6.2).
-/

namespace Agafonov.Algthermo.Affine
open Agafonov.Algthermo Filter Topology
noncomputable section

/-- Every affected source form in the finite window family. -/
def windowMasterForms {r : ℕ} (f : Fin r → AffineForm)
    (D : Finset ℕ) (R : ℕ) (hD : ∀ a ∈ D, 0 < a) : Finset AffineForm := by
  classical
  exact Finset.univ.image fun t : WindowSlot D R × Fin r =>
    affineAtWindow (f t.2) t.1.1 t.1.2 (hD _ t.1.1.2)

/-- Number the distinct master affine forms. -/
def windowMasterEquiv {r : ℕ} (f : Fin r → AffineForm) (D : Finset ℕ)
    (R : ℕ) (hD : ∀ a ∈ D, 0 < a) :
    Fin (windowMasterForms f D R hD).card ≃ (windowMasterForms f D R hD : Type) :=
  (Fintype.equivFinOfCardEq (by simp)).symm

/-- The embedding of a source window's roles into the master tuple. -/
def windowMasterEmbed {r : ℕ} (f : Fin r → AffineForm) (D : Finset ℕ)
    (R : ℕ) (hD : ∀ a ∈ D, 0 < a) (s : WindowSlot D R) (i : Fin r) :
    Fin (windowMasterForms f D R hD).card := by
  classical
  exact (windowMasterEquiv f D R hD).symm
    ⟨affineAtWindow (f i) s.1 s.2 (hD _ s.1.2),
      Finset.mem_image.mpr ⟨(s,i), Finset.mem_univ _, rfl⟩⟩

/-- Reading a slot through the master tuple gives the original source
coordinate at the dilated, shifted parameter. -/
theorem windowMasterEmbed_cell {r : ℕ} (f : Fin r → AffineForm) (D : Finset ℕ)
    (R : ℕ) (hD : ∀ a ∈ D, 0 < a) (s : WindowSlot D R) (i : Fin r) (n : ℕ) :
    ((windowMasterEquiv f D R hD) (windowMasterEmbed f D R hD s i)).val.cell n =
      (f i).cell (s.1.val * n + s.2.val) := by
  unfold windowMasterEmbed
  rw [Equiv.apply_symm_apply]
  exact affineAtWindow_cell (f i) (hD _ s.1.2) s.2 n

/-- A source test with distinct forms has an injective master embedding. -/
theorem windowMasterEmbed_injective {r : ℕ} (f : Fin r → AffineForm)
    (hf : Function.Injective f) (D : Finset ℕ) (R : ℕ)
    (hD : ∀ a ∈ D, 0 < a) (s : WindowSlot D R) :
    Function.Injective (windowMasterEmbed f D R hD s) := by
  intro i j h
  unfold windowMasterEmbed at h
  have e := congrArg Subtype.val ((windowMasterEquiv f D R hD).symm.injective h)
  exact hf (affineAtWindow_source_injective (hD _ s.1.2) e)

/-- Each master coordinate has at most r distinct supporting windows. -/
theorem windowMasterEmbed_overlap {r : ℕ} (f : Fin r → AffineForm)
    (D : Finset ℕ) (R : ℕ) (hD : ∀ a ∈ D, 0 < a)
    (j : Fin (windowMasterForms f D R hD).card) :
    (Finset.univ.filter fun s : WindowSlot D R =>
      j ∈ Finset.univ.image (windowMasterEmbed f D R hD s)).card ≤ r := by
  classical
  let encode (s : WindowSlot D R) : {a : ℕ // 0 < a} × ℕ :=
    (⟨s.1.val, hD _ s.1.2⟩, s.2.val)
  let W := Finset.univ.image encode
  let g := ((windowMasterEquiv f D R hD) j).val
  let V := W.filter fun s => ∃ i, affineAtWindow (f i) s.1 s.2 s.1.2 = g
  refine (Finset.card_le_card_of_injOn (t := V) encode ?_ ?_).trans ?_
  · intro s hs
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hs).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _), i, ?_⟩
    unfold windowMasterEmbed at hi
    have he := ((windowMasterEquiv f D R hD).symm_apply_eq).mp hi
    exact congrArg Subtype.val he
  · intro s _ t _ he
    have hn := congrArg (fun v : {a : ℕ // 0 < a} × ℕ => v.1.val) he
    have hc := congrArg Prod.snd he
    obtain ⟨a, c⟩ := s
    obtain ⟨b, d⟩ := t
    have hab : a = b := Subtype.ext hn
    subst b
    have hcd : c = d := Fin.ext hc
    subst d
    rfl
  · change V.card ≤ r
    refine (le_trans ?_ (card_windows_using_form_le f W g)).trans_eq (Fintype.card_fin r)
    apply le_of_eq
    apply congrArg Finset.card
    ext s
    simp only [V, Finset.mem_filter]

/-- The master affine coordinates are independent uniform in the limiting
empirical law of a jointly affine-normal input. -/
theorem windowMaster_uniform {r b : ℕ} {x : ℕ → Fin b} (hx : JointAll x)
    (hb : 0 < b) (f : Fin r → AffineForm) (D : Finset ℕ) (R : ℕ)
    (hD : ∀ a ∈ D, 0 < a) (hm : 0 < (windowMasterForms f D R hD).card)
    (a : Fin (windowMasterForms f D R hD).card → Fin b) :
    Tendsto (frequency fun n =>
      (fun j => x (((windowMasterEquiv f D R hD) j).val.cell n)) = a)
      atTop (𝓝 (1 / (b : ℝ) ^ (windowMasterForms f D R hD).card)) := by
  classical
  let m := (windowMasterForms f D R hD).card
  let A (i : Fin m) : AffineForm := ((windowMasterEquiv f D R hD) i).val
  let : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  have hi : Function.Injective (fun i : Fin m => ((A i).slope, (A i).offset)) :=
    affineForm_pair_injective.comp (Subtype.val_injective.comp (windowMasterEquiv f D R hD).injective)
  have hs : ((Finset.univ : Finset (Fin m)).image (fun i => (A i).slope)).card ≤ m :=
    Finset.card_image_le.trans_eq (by simp)
  simpa only [A, AffineForm.cell, one_div, Fintype.card_fin] using
    affine_tuple_uniform_of_grouped_words hb x (hx m hm) (fun i => (A i).slope)
      (fun i => (A i).offset) (fun i => (A i).positive) hi hs a

end

end Agafonov.Algthermo.Affine
