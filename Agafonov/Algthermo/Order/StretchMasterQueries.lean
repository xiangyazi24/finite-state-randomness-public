module
public import Agafonov.Algthermo.Order.StretchWindowPacking
public import Agafonov.Algthermo.AffineTupleUniform
@[expose] public section

/-!
# The common source tuple of stretched windows

In item 7, Theorem 4, all dilated residue windows use one finite
master tuple of distinct affine forms. On every time phase, the
limiting source law of this tuple is uniform.
-/

namespace Agafonov.Algthermo.Order

open Agafonov.Algthermo Filter Topology
open scoped BigOperators Classical

noncomputable section

/-- Positive stretch and residue pairs whose stretch belongs to D. -/
def stretchWindows (D : Finset ℕ) (hD : ∀ a ∈ D, 0 < a) : Finset ({a : ℕ // 0 < a} × ℕ) :=
  D.attach.biUnion (fun a => (Finset.range a.val).image (fun c => (⟨a.val, hD _ a.property⟩, c)))

/-- Membership in the finite stretch family is dilation membership
and the usual strict bound on its residue. -/
theorem mem_stretchWindows {D : Finset ℕ} {hD : ∀ a ∈ D, 0 < a} {w : {a : ℕ // 0 < a} × ℕ} :
    w ∈ stretchWindows D hD ↔ w.1.val ∈ D ∧ w.2 < w.1.val := by
  constructor
  · intro h
    obtain ⟨a, _, ha⟩ := Finset.mem_biUnion.mp h
    obtain ⟨c, hc, he⟩ := Finset.mem_image.mp ha
    cases he
    exact ⟨a.property, Finset.mem_range.mp hc⟩
  · rintro ⟨ha, hc⟩
    exact Finset.mem_biUnion.mpr ⟨⟨w.1.val,ha⟩, Finset.mem_attach _ _,
      Finset.mem_image.mpr ⟨w.2, Finset.mem_range.mpr hc, Prod.ext (Subtype.ext rfl) rfl⟩⟩

/-- Merge the transformed query forms into one master tuple, with
injective window maps and the original number of roles as overlap bound. -/
theorem exists_stretchMaster {r : ℕ} (f : Fin r → AffineForm) (hf : Function.Injective f)
    (W : Finset ({a : ℕ // 0 < a} × ℕ)) :
    ∃ (m : ℕ) (master : Fin m → AffineForm) (embed : W → Fin r → Fin m),
      Function.Injective master ∧
      (∀ w i, master (embed w i) = affineAtWindow (f i) w.val.1.val w.val.2 w.val.1.property) ∧
      (∀ w, Function.Injective (embed w)) ∧
      ∀ a, (Finset.univ.filter (fun w : W => a ∈ Finset.univ.image (embed w))).card ≤ r := by
  let view (w : {a : ℕ // 0 < a} × ℕ) (i : Fin r) := affineAtWindow (f i) w.1.val w.2 w.1.property
  let S := W.biUnion (fun w => Finset.univ.image (view w))
  let m := Fintype.card S
  let E : Fin m ≃ S := (Fintype.equivFin S).symm
  let source (i : Fin m) := (E i).val
  let embed (w : W) (i : Fin r) : Fin m :=
    E.symm ⟨view w.val i, Finset.mem_biUnion.mpr ⟨w.val, w.property,
      Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩⟩
  have H (w : W) (i : Fin r) : source (embed w i) = view w.val i := by
    simp [source, embed]
  refine ⟨m, source, embed, Subtype.val_injective.comp E.injective, H, ?_, ?_⟩
  · intro w i j h
    apply hf
    apply affineAtWindow_source_injective w.val.1.property
    change view w.val i = view w.val j
    rw [← H w i, ← H w j, h]
  · intro a
    let B := W.filter (fun w => ∃ i, view w i = source a)
    calc
      _ ≤ B.card := by
        apply Finset.card_le_card_of_injOn (fun w : W => w.val)
        · intro w hw
          obtain ⟨i, _, he⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hw).2
          exact Finset.mem_filter.mpr ⟨w.property, ⟨i, (H w i).symm.trans (congrArg source he)⟩⟩
        · exact Subtype.val_injective.injOn
      _ ≤ r := by
        have Hcard := card_windows_using_form_le f W (source a)
        rw [Fintype.card_fin] at Hcard
        refine le_trans ?_ Hcard
        apply le_of_eq
        apply congrArg Finset.card
        ext w
        simp only [B, view, Finset.mem_filter]

/-- An infinite-order normal tape has the uniform distribution on a
finite tuple of distinct affine forms. -/
theorem jointAll_stretch_master_uniform {b m : ℕ} (hb : 0 < b) {x : ℕ → Fin b} (hx : JointAll x)
    (f : Fin m → AffineForm) (hf : Function.Injective f) (w : Fin m → Fin b) :
    Tendsto (frequency (fun t => (fun i => x ((f i).cell t)) = w)) atTop (𝓝 (((b : ℝ)^m)⁻¹)) := by
  by_cases hm : m = 0
  · subst m
    have Hw (t : ℕ) : (fun i => x ((f i).cell t)) = w := funext fun i => i.elim0
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN
    have hn : (N : ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
    simp [frequency, Hw, hn]
  · let : Nonempty (Fin m) := ⟨⟨0, Nat.pos_of_ne_zero hm⟩⟩
    have j := hx m (Nat.pos_of_ne_zero hm)
    have hfs : (Finset.univ.image (fun i => (f i).slope)).card ≤ m := Finset.card_image_le.trans (by simp)
    have hpair : Function.Injective (fun i => ((f i).slope, (f i).offset)) := fun i j e =>
      hf (forms_eq_of_coordinates _ _ (congrArg Prod.fst e) (congrArg Prod.snd e))
    simpa only [AffineForm.cell, Fintype.card_fin] using
      affine_tuple_uniform_of_grouped_words hb x (by simpa only [JointNormal, prefixList] using j)
        (fun i => (f i).slope) (fun i => (f i).offset) (fun i => (f i).positive) hpair hfs w

end

end Agafonov.Algthermo.Order
