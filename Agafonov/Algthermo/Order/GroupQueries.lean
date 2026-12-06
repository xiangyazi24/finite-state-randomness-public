module
public import Agafonov.Algthermo.Order.GroupConcentration
@[expose] public section

/-!
# Finite queries of a tape sampled in independent groups

A query statistic factors by the label of the physical cell it reads.
In item 7, Lemma X each label controls a finite group of cells and has a
prescribed word probability law.
-/

namespace Agafonov.Algthermo.Order

open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Topology

noncomputable section

/-- A product of observations of independent labels factors by label.
Several observations of the same label remain in its single integrand. -/
theorem integral_label_product {I A J : Type*} [DecidableEq I]
    [MeasurableSpace A] [MeasurableSingletonClass A] [Finite A] [Fintype J]
    (p : I → Measure A) [∀ i, IsProbabilityMeasure (p i)]
    (label : J → I) (g : J → A → ℝ) :
    (∫ z, (∏ j, g j (z (label j))) ∂Measure.infinitePi p) =
      ∏ i ∈ Finset.univ.image label,
        ∫ a, ∏ j ∈ Finset.univ.filter (fun j => label j = i), g j a ∂p i := by
  classical
  let S := (Finset.univ : Finset J).image label
  let H (i : I) (a : A) :=
    ∏ j ∈ Finset.univ.filter (fun j => label j = i), g j a
  let μ := Measure.infinitePi p
  have hcoord : iIndepFun (fun i (z : I → A) => z i) μ :=
    iIndepFun_infinitePi (P := p) (X := fun _ (a : A) => a) (fun _ => measurable_id)
  have hs := hcoord.precomp (g := fun i : S => (i : I)) Subtype.val_injective
  have hprod (z : I → A) :
      (∏ j, g j (z (label j))) = ∏ i : S, H i (z i) := by
    rw [Finset.prod_coe_sort S (fun i => H i (z i))]
    symm
    rw [show (∏ i ∈ S, H i (z i)) =
        ∏ i ∈ S, ∏ j ∈ Finset.univ.filter (fun j => label j = i), g j (z (label j)) by
      apply Finset.prod_congr rfl
      intro i _
      apply Finset.prod_congr rfl
      intro j hj
      rw [(Finset.mem_filter.mp hj).2]]
    exact Finset.prod_fiberwise_of_maps_to (g := label)
      (fun j hj => Finset.mem_image_of_mem _ hj) _
  simp_rw [hprod]
  rw [hs.integral_fun_prod_comp (fun i => (measurable_pi_apply (i : I)).aemeasurable)
    (fun i => (measurable_of_finite (H i)).aestronglyMeasurable)]
  change (∏ i : S, ∫ z, H (i : I) (z i) ∂μ) =
    ∏ i ∈ S, ∫ a, H i a ∂p i
  rw [← Finset.prod_coe_sort S (fun i => ∫ a, H i a ∂p i)]
  apply Finset.prod_congr rfl
  intro i _
  have hmap := integral_map (μ := μ) (φ := fun z : I → A => z i)
    (measurable_pi_apply i.val).aemeasurable (f := H i)
    (measurable_of_finite (H i)).aestronglyMeasurable
  rw [Measure.infinitePi_map_eval] at hmap
  exact hmap.symm

/-- Querying at most a fixed number of cells, each with bounded visits per
query coordinate, inherits concentration from bounded label usage. -/
theorem ae_centered_tape_query_average {I A B J : Type*} [DecidableEq I]
    [MeasurableSpace A] [MeasurableSingletonClass A] [Finite A] [Fintype J]
    (p : I → Measure A) [∀ i, IsProbabilityMeasure (p i)]
    (label : ℕ → I) (read : ℕ → A → B) (q : ℕ → J → ℕ)
    (ψ : (J → B) → ℝ) (D : ℝ) (hD : 0 ≤ D) (hψ : ∀ w, |ψ w| ≤ D)
    (cells : I → Finset ℕ) (M B₀ : ℕ) (hc : ∀ t, t ∈ cells (label t))
    (hM : ∀ i, (cells i).card ≤ M)
    (hvisit : ∀ N t j, ((Finset.range N).filter (fun n => q n j = t)).card ≤ B₀) :
    ∀ᵐ z ∂Measure.infinitePi p,
      Tendsto (fun N : ℕ =>
        (∑ n ∈ Finset.range N,
          (ψ (fun j => read (q n j) (z (label (q n j)))) -
            ∫ u, ψ (fun j => read (q n j) (u (label (q n j)))) ∂Measure.infinitePi p)) /
          (N : ℝ)) atTop (𝓝 0) := by
  classical
  let s (n : ℕ) := (Finset.univ : Finset J).image (fun j => label (q n j))
  let F (n : ℕ) (w : s n → A) := ψ (fun j =>
    read (q n j) (w ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ j)⟩))
  have hsize (n : ℕ) : (s n).card ≤ Fintype.card J := by
    simpa [s] using (Finset.card_image_le (s := (Finset.univ : Finset J))
      (f := fun j => label (q n j)))
  have huse (N : ℕ) (i : I) :
      ((Finset.range N).filter (fun n => i ∈ s n)).card ≤ M * (Fintype.card J * B₀) := by
    let visits (t : ℕ) (j : J) := (Finset.range N).filter (fun n => q n j = t)
    let hits (t : ℕ) := (Finset.univ : Finset J).biUnion (visits t)
    have hsub : (Finset.range N).filter (fun n => i ∈ s n) ⊆ (cells i).biUnion hits := by
      intro n hn
      obtain ⟨hnN, hnS⟩ := Finset.mem_filter.mp hn
      obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hnS
      exact Finset.mem_biUnion.mpr ⟨q n j, hj ▸ hc _, Finset.mem_biUnion.mpr
        ⟨j, Finset.mem_univ _, Finset.mem_filter.mpr ⟨hnN, rfl⟩⟩⟩
    have hhit (t : ℕ) : (hits t).card ≤ Fintype.card J * B₀ := by
      calc
        _ ≤ ∑ j : J, (visits t j).card := Finset.card_biUnion_le
        _ ≤ ∑ _j : J, B₀ := Finset.sum_le_sum fun j _ => hvisit N t j
        _ = _ := by simp
    calc
      _ ≤ ((cells i).biUnion hits).card := Finset.card_le_card hsub
      _ ≤ ∑ t ∈ cells i, (hits t).card := Finset.card_biUnion_le
      _ ≤ ∑ _t ∈ cells i, Fintype.card J * B₀ := Finset.sum_le_sum fun t _ => hhit t
      _ = (cells i).card * (Fintype.card J * B₀) := by simp
      _ ≤ _ := Nat.mul_le_mul_right _ (hM i)
  exact ae_centered_group_average p s F D hD (fun _ _ => hψ _) _ _ hsize huse

end

end Agafonov.Algthermo.Order
