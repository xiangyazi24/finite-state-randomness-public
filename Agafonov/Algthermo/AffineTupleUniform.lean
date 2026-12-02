import Agafonov.Algthermo.SortedSlopeGroups
import Agafonov.Algthermo.UniformProjection
import Mathlib.Data.Fintype.Sigma

/-!
# Uniform finite affine samples

The contiguous grouped-word law implies uniformity on injectively selected positions.
-/

namespace Agafonov.Algthermo
open Filter Topology
open scoped BigOperators

private theorem transfer_sample_laws {I J C : Type*}
    [Fintype I] [Fintype J] [Fintype C] [Nonempty C]
    (slot : I → J) (hs : Function.Injective slot) (a : I → C) (y : ℕ → J → C)
    (laws : ∀ w : J → C,
      Tendsto (frequency fun t => y t = w)
        atTop (𝓝 ((1 : ℝ) / (Fintype.card C : ℝ) ^ Fintype.card J))) :
    Tendsto (frequency fun t => y t ∘ slot = a)
      atTop (𝓝 ((1 : ℝ) / (Fintype.card C : ℝ) ^ Fintype.card I)) := by
  classical
  have projected := tendsto_uniform_projection slot hs a
      (fun N w => frequency (fun t => y t = w) N) atTop laws
  have freq_eq (P : ℕ → Prop) [DecidablePred P] (N : ℕ) :
      frequency P N = ((Finset.range N).filter P).card / (N : ℝ) := by
    unfold frequency
    have E : @Finset.filter ℕ P (Classical.decPred P) (Finset.range N) =
        (Finset.range N).filter P := by
      ext t
      simp only [Finset.mem_filter]
    rw [E]
  have sums (N : ℕ) :
      (∑ w : J → C, if w ∘ slot = a then frequency (fun t => y t = w) N else 0) =
        frequency (fun t => y t ∘ slot = a) N := by
    conv_lhs =>
      enter [2, w, 2]
      rw [freq_eq]
    rw [freq_eq]
    exact (projected_sample_frequency slot a y N).symm
  simp only [sums] at projected
  exact projected

/-- For a finite injective family of positive affine forms, joint normality
on at most h slopes gives the uniform tuple law. The joint normality
premise is stated in its contiguous list form. -/
theorem affine_tuple_uniform_of_grouped_words {A : Type*} [Fintype A] [Nonempty A]
    {b h : ℕ} (hb : 0 < b) (x : ℕ → Fin b)
    (joint : ∀ r, 0 < r → r ≤ h → ∀ s : Fin r → ℕ, (∀ i, 0 < s i) → StrictMono s →
      ∀ (c : Fin r → ℤ) (w : Fin r → List (Fin b)), (∀ i, w i ≠ []) →
      Tendsto (frequency fun t => ∀ i, ∃ n : ℕ,
        (n : ℤ) = (s i : ℤ) * (t : ℤ) + c i ∧
          List.ofFn (fun j : Fin (w i).length => x (n + j.val)) = w i)
        atTop (𝓝 (((b : ℝ) ^ (∑ i, (w i).length))⁻¹)))
    (slope : A → ℕ) (offset : A → ℤ) (positive : ∀ a, 0 < slope a)
    (injective : Function.Injective fun a => (slope a, offset a))
    (sizes : ((Finset.univ : Finset A).image slope).card ≤ h) (a : A → Fin b) :
    Tendsto (frequency fun t =>
      (fun i => x (((slope i : ℤ) * (t : ℤ) + offset i).toNat)) = a)
      atTop (𝓝 (((b : ℝ) ^ Fintype.card A)⁻¹)) := by
  classical
  letI : Nonempty (Fin b) := ⟨⟨0,hb⟩⟩
  let r := ((Finset.univ : Finset A).image slope).card
  obtain ⟨s, hs, hp, hr, c, L, hL, _, coverage⟩ := exists_sorted_slope_groups slope offset positive
  have cover (i : A) : (slope i, offset i) ∈ Set.range (offsetRectangle s c L) := by
    obtain ⟨k,j,S,C⟩ := coverage i
    exact ⟨⟨k,j⟩, Prod.ext S C⟩
  obtain ⟨slot, hslot, address⟩ :=
    exists_offsetRectangle_projection s c L (fun i => (slope i, offset i)) injective cover
  let J := Σ i : Fin r, Fin (L i)
  let y (t : ℕ) (j : J) : Fin b :=
    x (((s j.1 : ℤ) * (t : ℤ) + c j.1).toNat + j.2.val)
  have hbase := eventually_nonnegative_slope_bases s c hp
  have laws (w : J → Fin b) :
      Tendsto (frequency fun t => y t = w)
        atTop (𝓝 ((1 : ℝ) / (Fintype.card (Fin b) : ℝ) ^ Fintype.card J)) := by
    let word (i : Fin r) := List.ofFn (fun k : Fin (L i) => w ⟨i,k⟩)
    have hword (i : Fin r) : word i ≠ [] := by
      apply List.ne_nil_iff_length_pos.mpr
      simpa only [word, List.length_ofFn] using hL i
    have next := joint r hr sizes s hp hs c word hword
    have full := event_frequency_limit_of_eventually_iff _ (fun t => y t = w) (by
      filter_upwards [hbase] with t ht
      exact grouped_word_event s c L x t w ht) next
    simpa only [J, Fintype.card_sigma, Fintype.card_fin, one_div, word, List.length_ofFn] using full
  have projected := transfer_sample_laws slot hslot a y laws
  simp only [Fintype.card_fin, one_div] at projected
  apply event_frequency_limit_of_eventually_iff _ _ _ projected
  filter_upwards [hbase] with t ht
  have eval (i : A) : y t (slot i) = x (((slope i : ℤ) * (t : ℤ) + offset i).toNat) := by
    have S : s (slot i).1 = slope i := congrArg Prod.fst (address i)
    have C : c (slot i).1 + ((slot i).2.val : ℤ) = offset i := congrArg Prod.snd (address i)
    unfold y
    rw [← rectangle_cell_add (s (slot i).1) (c (slot i).1) t (slot i).2.val (ht (slot i).1), S, C]
  have E : y t ∘ slot = fun i => x (((slope i : ℤ) * (t : ℤ) + offset i).toNat) := funext eval
  rw [E]

end Agafonov.Algthermo

#print axioms Agafonov.Algthermo.affine_tuple_uniform_of_grouped_words
