module
public import Mathlib.Probability.Distributions.Uniform
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
@[expose] public section

/-!
# Counting events under finite uniform laws

The local atom estimate for the erased chain in the restricted
blind separator (§2.3) resamples a uniformly chosen word with an
auxiliary fair word. Its exact counting identity gives equality
of the corresponding finite and product probabilities.
-/

namespace Agafonov.Algthermo.Heads

open MeasureTheory
open scoped BigOperators ENNReal Classical

noncomputable section

/-- Uniform probability on a nonempty finite measurable type. -/
def finiteUniformLaw (A : Type*) [Fintype A] [Nonempty A] [MeasurableSpace A] : Measure A :=
  Measure.uniformOfFinset (Finset.univ : Finset A)

/-- The uniform finite measure has total mass one. -/
instance (A : Type*) [Fintype A] [Nonempty A] [MeasurableSpace A] :
    IsProbabilityMeasure (finiteUniformLaw A) := by
  constructor
  rw [finiteUniformLaw, Measure.uniformOfFinset, sum_apply]
  simp only [smul_apply, Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul,
    mul_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
    (ENNReal.natCast_ne_top _)

/-- An event's uniform probability is its cardinality divided by the
cardinality of the finite sample space. -/
theorem finiteUniform_event {A : Type*} [Fintype A] [Nonempty A]
    [MeasurableSpace A] [MeasurableSingletonClass A] (P : A → Prop) :
    finiteUniformLaw A {a | P a} =
      ((Finset.univ.filter P).card : ℝ≥0∞)*(Fintype.card A : ℝ≥0∞)⁻¹ := by
  simp only [finiteUniformLaw, Measure.uniformOfFinset_apply, Set.mem_ofPred_eq,
    Finset.card_univ, div_eq_mul_inv]

/-- The common singleton masses determine the finite uniform law. -/
theorem finiteUniform_eq_of_singletons {A : Type*} [Fintype A] [Nonempty A]
    [MeasurableSpace A] [MeasurableSingletonClass A] (μ : Measure A) [IsProbabilityMeasure μ]
    (h : ∀ a : A, μ {a} = (Fintype.card A : ℝ≥0∞)⁻¹) : μ = finiteUniformLaw A := by
  apply Measure.ext_of_singleton
  intro a
  rw [h a]
  simp [finiteUniformLaw]

/-- An exact double counting identity transports an event between
one uniform space and a pair of uniform spaces. -/
theorem finiteUniform_prod_transfer {A B : Type*} [Fintype A] [Nonempty A]
    [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype B] [Nonempty B]
    [MeasurableSpace B] [MeasurableSingletonClass B] (P : A → B → Prop) (T : A → Prop)
    (h : (∑ a : A, ((Finset.univ.filter (P a)).card : ℝ≥0∞)) =
      (Fintype.card B : ℝ≥0∞)*((Finset.univ.filter T).card : ℝ≥0∞)) :
    (finiteUniformLaw A).prod (finiteUniformLaw B) {z | P z.1 z.2} =
      finiteUniformLaw A {a | T a} := by
  have hE : MeasurableSet {z : A × B | P z.1 z.2} := (Set.toFinite _).measurableSet
  have hμ (a : A) : finiteUniformLaw A {a} = (Fintype.card A : ℝ≥0∞)⁻¹ := by
    simp [finiteUniformLaw]
  have h₀ : (Fintype.card B : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [Measure.prod_apply hE,lintegral_fintype,finiteUniform_event]
  calc
    _ = ∑ a : A, ((Finset.univ.filter (P a)).card : ℝ≥0∞)*
        (Fintype.card B : ℝ≥0∞)⁻¹*(Fintype.card A : ℝ≥0∞)⁻¹ := by
      apply Finset.sum_congr rfl
      intro a _
      rw [hμ,show Prod.mk a ⁻¹' {z : A × B | P z.1 z.2} = {b : B | P a b} from rfl,
        finiteUniform_event]
    _ = ((Fintype.card B : ℝ≥0∞)*(Fintype.card B : ℝ≥0∞)⁻¹)*
        ((Finset.univ.filter T).card : ℝ≥0∞)*(Fintype.card A : ℝ≥0∞)⁻¹ := by
      rw [← Finset.sum_mul,← Finset.sum_mul,h]
      ac_rfl
    _ = _ := by rw [ENNReal.mul_inv_cancel h₀ (ENNReal.natCast_ne_top _),one_mul]

/-- Replacing the second component by a measurable projection of its
root space preserves the finite event probability. -/
theorem finiteUniform_root_product {A B Ω : Type*} [Fintype A] [Nonempty A]
    [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype B] [Nonempty B]
    [MeasurableSpace B] [MeasurableSingletonClass B] [MeasurableSpace Ω]
    (ν : Measure Ω) [IsProbabilityMeasure ν] (read : Ω → B)
    (hm : Measurable read) (hν : ν.map read = finiteUniformLaw B) (P : A → B → Prop) :
    (finiteUniformLaw A).prod ν {z | P z.1 (read z.2)} =
      (finiteUniformLaw A).prod (finiteUniformLaw B) {z | P z.1 z.2} := by
  have hE : MeasurableSet {z : A × B | P z.1 z.2} := (Set.toFinite _).measurableSet
  have hroot : MeasurableSet {z : A × Ω | P z.1 (read z.2)} :=
    hE.preimage (measurable_fst.prodMk (hm.comp measurable_snd))
  rw [Measure.prod_apply hroot,Measure.prod_apply hE]
  apply lintegral_congr
  intro a
  have hs : MeasurableSet {b : B | P a b} := (Set.toFinite _).measurableSet
  change ν (read ⁻¹' {b : B | P a b}) = finiteUniformLaw B {b : B | P a b}
  rw [← Measure.map_apply hm hs,hν]

end
end Agafonov.Algthermo.Heads
