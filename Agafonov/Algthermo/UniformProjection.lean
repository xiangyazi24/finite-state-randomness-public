import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic

/-!
# Uniform coordinate projections

An injective coordinate selection preserves the uniform finite law.
-/

namespace Agafonov.Algthermo

open scoped BigOperators

/-- The unselected coordinates are freely assignable in every projection fiber. -/
noncomputable def projectionFiberEquiv {I J C : Type*}
    (f : I → J) (hf : Function.Injective f) (a : I → C) :
    {w : J → C // w ∘ f = a} ≃ ({j : J // j ∉ Set.range f} → C) := by
  classical
  let extend (v : {j : J // j ∉ Set.range f} → C) (j : J) : C :=
    if h : j ∈ Set.range f then a (Classical.choose h) else v ⟨j,h⟩
  have eval (v) (i : I) : extend v (f i) = a i := by
    unfold extend
    rw [dif_pos (show f i ∈ Set.range f from ⟨i,rfl⟩)]
    congr 1
    exact hf (Classical.choose_spec (show f i ∈ Set.range f from ⟨i,rfl⟩))
  refine ⟨fun w j => w.1 j, fun v => ⟨extend v, funext (eval v)⟩, ?_, ?_⟩
  · intro w
    apply Subtype.ext
    funext j
    change extend (fun k => w.1 k) j = w.1 j
    unfold extend
    split
    · rename_i h
      exact (congrFun w.2 (Classical.choose h)).symm.trans
        (congrArg w.1 (Classical.choose_spec h))
    · rfl
  · intro v
    funext j
    change extend v j = v j
    exact dif_neg j.2

/-- Any injection-selected word has exactly the stated number of full extensions. -/
theorem projection_fiber_card {I J C : Type*} [Fintype I] [Fintype J] [Fintype C]
    (f : I → J) (hf : Function.Injective f) (a : I → C) :
    Nat.card {w : J → C // w ∘ f = a} =
      Fintype.card C ^ (Fintype.card J - Fintype.card I) := by
  classical
  rw [Nat.card_congr (projectionFiberEquiv f hf a), Nat.card_eq_fintype_card, Fintype.card_fun]
  rw [Fintype.card_subtype_compl (· ∈ Set.range f)]
  rw [← Fintype.card_congr (Equiv.ofInjective f hf)]

/-- Projecting a uniform full word onto any injection-selected coordinates
gives the uniform word law, even with gaps or reordered selected coordinates. -/
theorem uniform_projection {I J C : Type*} [Fintype I] [Fintype J] [Fintype C] [Nonempty C]
    [DecidableEq I] [DecidableEq J] [DecidableEq C]
    (f : I → J) (hf : Function.Injective f) (a : I → C) :
    (∑ w : J → C, if w ∘ f = a then (1 : ℝ) / (Fintype.card C : ℝ) ^ Fintype.card J
      else 0) = 1 / (Fintype.card C : ℝ) ^ Fintype.card I := by
  classical
  rw [← Finset.sum_filter]
  have count := projection_fiber_card f hf a
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at count
  rw [Finset.sum_const, nsmul_eq_mul, count, Nat.cast_pow, mul_one_div]
  have hC : (Fintype.card C : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  apply (div_eq_div_iff (pow_ne_zero _ hC) (pow_ne_zero _ hC)).2
  rw [one_mul, ← pow_add, Nat.sub_add_cancel (Fintype.card_le_of_injective f hf)]

/-- Slots in a group of contiguous offset intervals, one interval per slope. -/
def offsetRectangle {r : ℕ} (s : Fin r → ℕ) (c : Fin r → ℤ) (L : Fin r → ℕ)
    (j : Σ i, Fin (L i)) : ℕ × ℤ :=
  (s j.1, c j.1 + (j.2.val : ℤ))

/-- Distinct slopes, together with distinct offsets inside each group,
make the rectangle an injective indexing of affine forms. -/
theorem offsetRectangle_injective {r : ℕ}
    (s : Fin r → ℕ) (c : Fin r → ℤ) (L : Fin r → ℕ)
    (hs : Function.Injective s) : Function.Injective (offsetRectangle s c L) := by
  rintro ⟨i, j⟩ ⟨k, m⟩ E
  have I : i = k := hs (congrArg Prod.fst E)
  subst k
  have H : c i + (j.val : ℤ) = c i + (m.val : ℤ) := congrArg Prod.snd E
  have J : j = m := Fin.ext (by omega)
  cases J
  rfl

/-- Any covered injective list of affine forms is the projection of the
rectangle onto an injective selection of slots. -/
theorem exists_offsetRectangle_projection {A : Type*} {r : ℕ}
    (s : Fin r → ℕ) (c : Fin r → ℤ) (L : Fin r → ℕ)
    (form : A → ℕ × ℤ) (hf : Function.Injective form)
    (cover : ∀ a, form a ∈ Set.range (offsetRectangle s c L)) :
    ∃ slot : A → (Σ i, Fin (L i)), Function.Injective slot ∧
      ∀ a, offsetRectangle s c L (slot a) = form a := by
  classical
  let slot := fun a => Classical.choose (cover a)
  have H (a) : offsetRectangle s c L (slot a) = form a :=
    Classical.choose_spec (cover a)
  refine ⟨slot, ?_, H⟩
  intro a b E
  exact hf ((H a).symm.trans ((congrArg (offsetRectangle s c L) E).trans (H b)))

/-- Once the initial address of an interval is nonnegative, naturalizing
the affine address commutes with adding an offset inside that interval. -/
theorem rectangle_cell_add (s : ℕ) (c : ℤ) (t j : ℕ)
    (h : 0 ≤ (s : ℤ) * (t : ℤ) + c) :
    ((s : ℤ) * (t : ℤ) + (c + (j : ℤ))).toNat =
      ((s : ℤ) * (t : ℤ) + c).toNat + j := by
  have E : (s : ℤ) * (t : ℤ) + (c + (j : ℤ)) =
      ((s : ℤ) * (t : ℤ) + c) + (j : ℤ) := (add_assoc _ _ _).symm
  rw [E]
  omega

open Filter Topology

/-- Uniform convergence of full-word frequencies passes to the projected
word frequencies by summing over each finite fiber. -/
theorem tendsto_uniform_projection {I J C X : Type*} [Fintype I] [Fintype J]
    [Fintype C] [Nonempty C] [DecidableEq I] [DecidableEq J] [DecidableEq C]
    (f : I → J) (hf : Function.Injective f) (a : I → C)
    (p : X → (J → C) → ℝ) (l : Filter X)
    (converges : ∀ w : J → C,
      Tendsto (fun x => p x w) l (𝓝 ((1 : ℝ) / (Fintype.card C : ℝ) ^ Fintype.card J))) :
    Tendsto (fun x => ∑ w : J → C, if w ∘ f = a then p x w else 0) l
      (𝓝 ((1 : ℝ) / (Fintype.card C : ℝ) ^ Fintype.card I)) := by
  rw [← uniform_projection f hf a]
  apply tendsto_finsetSum
  intro w _
  by_cases H : w ∘ f = a
  · simpa only [if_pos H] using converges w
  · simp only [if_neg H]
    exact tendsto_const_nhds

/-- Projection of a finite observed word sample is exactly the sum of the
frequencies of all consistent full words, with no limiting approximation. -/
theorem projected_sample_frequency {I J C : Type*} [Fintype J] [Fintype C]
    [DecidableEq I] [Fintype I] [DecidableEq J] [DecidableEq C]
    (f : I → J) (a : I → C) (y : ℕ → J → C) (N : ℕ) :
    ((Finset.range N).filter (fun t => y t ∘ f = a)).card / (N : ℝ) =
      ∑ w : J → C, if w ∘ f = a then
        ((Finset.range N).filter (fun t => y t = w)).card / (N : ℝ) else 0 := by
  classical
  have count (p : ℕ → Prop) [DecidablePred p] :
      (((Finset.range N).filter p).card : ℝ) = ∑ t ∈ Finset.range N, if p t then (1 : ℝ) else 0 := by
    rw [← Finset.sum_filter]
    simp
  simp only [count]
  simp only [div_eq_mul_inv]
  have H :
      (∑ x : J → C, if x ∘ f = a then
        (∑ t ∈ Finset.range N, if y t = x then (1 : ℝ) else 0) * (N : ℝ)⁻¹ else 0) =
      (∑ x : J → C, if x ∘ f = a then
        (∑ t ∈ Finset.range N, if y t = x then (1 : ℝ) else 0) else 0) * (N : ℝ)⁻¹ := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro w _
    by_cases H : w ∘ f = a
    · simp only [if_pos H]
    · simp only [if_neg H, zero_mul]
  rw [H]
  congr 1
  calc
    _ = ∑ w : J → C,
        ∑ t ∈ Finset.range N, if w ∘ f = a then (if y t = w then (1 : ℝ) else 0) else 0 := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro t _
      rw [Finset.sum_eq_single (y t)]
      · simp
      · intro w _ H
        simp [Ne.symm H]
      · simp
    _ = _ := by
      apply Finset.sum_congr rfl
      intro w _
      by_cases H : w ∘ f = a
      · simp only [if_pos H]
      · simp only [if_neg H, Finset.sum_const_zero]

end Agafonov.Algthermo

#print axioms Agafonov.Algthermo.projection_fiber_card

#print axioms Agafonov.Algthermo.uniform_projection

#print axioms Agafonov.Algthermo.offsetRectangle_injective

#print axioms Agafonov.Algthermo.exists_offsetRectangle_projection

#print axioms Agafonov.Algthermo.rectangle_cell_add

#print axioms Agafonov.Algthermo.tendsto_uniform_projection

#print axioms Agafonov.Algthermo.projected_sample_frequency
