module
public import Agafonov.Algthermo.Order.ActiveQueryMoments
@[expose] public section

/-!
# Reindexing the moments of disjoint group queries

The group samplers of item 7, Lemma X and Theorem P index the same
finite cylinder by affine forms on each parameter phase.
-/

namespace Agafonov.Algthermo.Order

open MeasureTheory
open scoped BigOperators Classical

noncomputable section

private theorem queryFiber_reindex {J I H : Type*} [Fintype J] [DecidableEq I] [DecidableEq H]
    (L : J → I) (φ : I → H) (hφ : Set.InjOn φ (Finset.univ.image L))
    {i : I} (hi : i ∈ Finset.univ.image L) :
    queryFiber (φ ∘ L) (φ i) = queryFiber L i := by
  ext j
  simp only [queryFiber, Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply]
  exact ⟨hφ (Finset.mem_image_of_mem _ (Finset.mem_univ _)) hi, congrArg φ⟩

/-- Relabeling the coordinates injectively on their finite support
preserves the slots visited at each label. -/
theorem queriedSlots_reindex {J I H K : Type*} [Fintype J] [DecidableEq I] [DecidableEq H]
    [DecidableEq K] (L : J → I) (slot : J → K) (φ : I → H)
    (hφ : Set.InjOn φ (Finset.univ.image L)) {i : I} (hi : i ∈ Finset.univ.image L) :
    queriedSlots (φ ∘ L) slot (φ i) = queriedSlots L slot i := by
  unfold queriedSlots
  rw [queryFiber_reindex L φ hφ hi]

private theorem queriedWord_reindex {J I H K A : Type*} [Fintype J] [DecidableEq I] [DecidableEq H]
    [DecidableEq K] [Nonempty A] (L : J → I) (slot : J → K) (w : J → A) (φ : I → H)
    (hφ : Set.InjOn φ (Finset.univ.image L))
    (h : Function.Injective (fun j => (φ (L j), slot j))) {i : I}
    (hi : i ∈ Finset.univ.image L) :
    queriedWord (φ ∘ L) slot w (φ i) = queriedWord L slot w i := by
  have hL : Function.Injective (fun j => (L j, slot j)) := by
    intro j k h'
    apply h
    have hS : slot j = slot k := congrArg (fun a : I × K => a.2) h'
    exact Prod.ext (congrArg (fun a : I × K => φ a.1) h') hS
  funext k
  by_cases Hk : k ∈ queriedSlots L slot i
  · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp Hk
    rw [queriedWord_apply hL w i j hj]
    apply queriedWord_apply h w (φ i) j
    change j ∈ queryFiber (φ ∘ L) (φ i)
    rwa [queryFiber_reindex L φ hφ hi]
  · have Hk' : k ∉ queriedSlots (φ ∘ L) slot (φ i) := by
      rwa [queriedSlots_reindex L slot φ hφ hi]
    rw [queriedWord, dite_eq_right Hk', queriedWord, dite_eq_right Hk]

/-- The cylinder moment can be written on a symbolic label set whenever
its evaluation is injective on the queried labels. -/
theorem activeQuery_cylinder_reindex {J I H K A : Type*} [Fintype J] [DecidableEq I] [DecidableEq H]
    [Fintype K] [DecidableEq K] [Fintype A] [Nonempty A] [DecidableEq A]
    [MeasurableSpace A] [MeasurableSingletonClass A]
    (S : Finset K) (hS : S.Nonempty) (d : A → ℝ) (hd : ∑ a, d a = 0) (hD : ∀ a, |d a| ≤ 1)
    (v : H → ℝ) (hV : ∀ i, |v i| ≤ 1)
    (L : J → I) (slot : J → K) (w : J → A) (φ : I → H)
    (hφ : Set.InjOn φ (Finset.univ.image L))
    (h : Function.Injective (fun j => (φ (L j), slot j))) :
    let p (i : H) := (activeGroupPMF S hS d hd hD (v i) (hV i)).toMeasure
    (∫ z, (if ∀ j, z (φ (L j)) (slot j) = w j then (1 : ℝ) else 0) ∂Measure.infinitePi p) =
    ((Fintype.card A : ℝ)^Fintype.card J)⁻¹ * ∏ i ∈ Finset.univ.image L,
      (1 + if S ⊆ queriedSlots L slot i then v (φ i) * ∏ k ∈ S, d (queriedWord L slot w i k) else 0) := by
  classical
  dsimp only
  have H := activeQuery_cylinder S hS d hd hD v hV (φ ∘ L) slot w h
  have hU : Finset.univ.image (φ ∘ L) = (Finset.univ.image L).image φ := Finset.image_image.symm
  have HH := H
  dsimp only [Function.comp_apply] at HH
  refine HH.trans ?_
  rw [hU, Finset.prod_image hφ]
  congr 1
  apply Finset.prod_congr rfl
  intro i hi
  simp only [queriedSlots_reindex L slot φ hφ hi, queriedWord_reindex L slot w φ hφ h hi]

end

end Agafonov.Algthermo.Order
