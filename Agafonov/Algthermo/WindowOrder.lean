import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Card

/-!
# Finite empirical profile projections

Finite observations and stationary profile marginals used in Kamae–Weiss, Lemma O.
-/

namespace Agafonov.Algthermo

/-- Number the image of an injected vector, and give the exact permutation
between its original and sorted enumeration. -/
theorem injected_window_order {m r : ℕ} (f : Fin r → Fin m) (hf : Function.Injective f) :
    ∃ h : ((Finset.univ : Finset (Fin r)).image f).card = r,
      ∃ e : Fin r ≃ Fin r, ∀ i, ((Finset.univ : Finset (Fin r)).image f).orderEmbOfFin h i = f (e i) := by
  let S := (Finset.univ : Finset (Fin r)).image f
  have hS : S.card = r := by
    rw [Finset.card_image_of_injective _ hf]
    simp
  let fe : Fin r ≃ S := Equiv.ofBijective
    (fun i => ⟨f i, Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩⟩) (by
      constructor
      · intro i j E
        exact hf (congrArg Subtype.val E)
      · intro u
        obtain ⟨i, _, H⟩ := Finset.mem_image.mp u.2
        exact ⟨i, Subtype.ext H⟩)
  let e := (S.orderIsoOfFin hS).toEquiv.trans fe.symm
  refine ⟨hS, e, fun i => ?_⟩
  have E := congrArg Subtype.val (fe.apply_symm_apply ((S.orderIsoOfFin hS) i))
  exact E.symm

end Agafonov.Algthermo

#print axioms Agafonov.Algthermo.injected_window_order
