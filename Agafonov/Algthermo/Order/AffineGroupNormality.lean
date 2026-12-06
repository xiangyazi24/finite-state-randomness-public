module
public import Agafonov.Algthermo.Order.AffineQueries
public import Agafonov.Algthermo.Order.GroupQueries
public import Agafonov.Algthermo.KernelGroupProcess
@[expose] public section

/-!
# Affine normality from cylinder means

For the independent group constructions of item 7, the uniform Cesàro
limit of every admissible cylinder probability implies almost-sure
joint normality of the sampled tape.
-/

namespace Agafonov.Algthermo.Order

open Agafonov.Algthermo MeasureTheory Filter Topology
open scoped BigOperators Classical

noncomputable section

private theorem affineForm_countable : Countable AffineForm :=
  Function.Injective.countable (f := fun f : AffineForm => (f.slope, f.offset))
    (fun a b h => forms_eq_of_coordinates a b (congrArg Prod.fst h) (congrArg Prod.snd h))

/-- A finite-query grouped tape is jointly normal almost surely if the
admissible affine cylinders have the uniform limiting probabilities. -/
theorem ae_groupedTape_atOrder {I A : Type*} [DecidableEq I]
    [MeasurableSpace A] [MeasurableSingletonClass A] [Finite A]
    (p : I → Measure A) [∀ i, IsProbabilityMeasure (p i)]
    (label : ℕ → I) {b : ℕ} (read : ℕ → A → Fin b)
    (F : I → Finset ℕ) (M : ℕ) (hF : ∀ t, t ∈ F (label t))
    (hFcard : ∀ i, (F i).card ≤ M) (h : Option ℕ)
    (Hmean : ∀ k, 0 < k → ∀ (f : Fin k → AffineForm), Function.Injective f →
      (∀ j ∈ h, (Finset.univ.image (fun i => (f i).slope)).card ≤ j) →
      ∀ w : Fin k → Fin b,
      Tendsto (scalarCesaro (fun t =>
        ∫ z, (if affineCylinder (groupedTape label read z) f w t then (1 : ℝ) else 0)
          ∂Measure.infinitePi p)) atTop (𝓝 (((b : ℝ)^k)⁻¹))) :
    ∀ᵐ z ∂Measure.infinitePi p, AtOrder h (groupedTape label read z) := by
  classical
  let := affineForm_countable
  let μ := Measure.infinitePi p
  have Hall : ∀ᵐ z ∂μ, ∀ k (f : Fin k → AffineForm) (w : Fin k → Fin b),
      0 < k → Function.Injective f →
      (∀ j ∈ h, (Finset.univ.image (fun i => (f i).slope)).card ≤ j) →
      Tendsto (frequency (affineCylinder (groupedTape label read z) f w))
        atTop (𝓝 (((b : ℝ)^k)⁻¹)) := by
    apply ae_all_iff.mpr
    intro k
    apply ae_all_iff.mpr
    intro f
    apply ae_all_iff.mpr
    intro w
    by_cases H : 0 < k ∧ Function.Injective f ∧
        (∀ j ∈ h, (Finset.univ.image (fun i => (f i).slope)).card ≤ j)
    · obtain ⟨B, hB⟩ := affine_query_fiber_bound f
      let ψ (u : Fin k → Fin b) : ℝ := if u = w then 1 else 0
      have hψ (u : Fin k → Fin b) : |ψ u| ≤ 1 := by
        unfold ψ
        split_ifs <;> simp
      have SH := ae_centered_tape_query_average p label read
        (fun n i => (f i).cell n) ψ 1 zero_le_one hψ F M B hF hFcard hB
      filter_upwards [SH] with z hz
      intro _ _ _
      have hmean := Hmean k H.1 f H.2.1 H.2.2 w
      have heq (n : ℕ) (u : I → A) :
          ψ (fun j => read ((f j).cell n) (u (label ((f j).cell n)))) =
            if affineCylinder (groupedTape label read u) f w n then 1 else 0 := by
        unfold ψ
        have Hiff : ((fun j => read ((f j).cell n) (u (label ((f j).cell n)))) = w) ↔
            affineCylinder (groupedTape label read u) f w n := funext_iff
        exact if_congr Hiff rfl rfl
      simp only [heq] at hz
      have hlim := hz.add hmean
      rw [zero_add] at hlim
      apply hlim.congr
      intro N
      simp only [scalarCesaro, Finset.sum_sub_distrib, sub_div, sub_add_cancel]
      unfold frequency
      rw [← Finset.sum_filter]
      simp
    · exact Eventually.of_forall fun _ hk hf hs => (H ⟨hk, hf, hs⟩).elim
  filter_upwards [Hall] with z hz
  exact atOrder_of_affine_cylinders (fun k hk f hf hs w => hz k f w hk hf hs)

end

end Agafonov.Algthermo.Order
