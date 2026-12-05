import Agafonov.Closing.Heads.RejoiningAtomMeasure
import Agafonov.Closing.Heads.BlindUniformDraws
import Agafonov.MatrixNormality.UniformWordConcentration
import Mathlib.Probability.Independence.InfinitePi

/-!
# Finite uniform experiments for the blind writer

All of the same-stage tests in the restricted blind separator
(§§2.2–2.5) can be evaluated on finite independent vectors.
A uniform primitive is a fair bit together with an independent
uniform integer whose threshold determines the copy coin.
-/

namespace Agafonov.Closing.Heads

open MeasureTheory
open scoped Classical ENNReal BigOperators

noncomputable section

private theorem finiteUniform_singleton {A : Type*} [Fintype A] [Nonempty A]
    [MeasurableSpace A] [MeasurableSingletonClass A] (a : A) :
    finiteUniformLaw A {a} = (Fintype.card A : ℝ≥0∞)⁻¹ := by
  unfold finiteUniformLaw
  rw [PMF.toMeasure_apply_singleton _ a (measurableSet_singleton a), PMF.uniformOfFintype_apply]

/-- Uniform probability on a finite product is the product
of the two finite uniform probabilities. -/
theorem finiteUniform_prod_eq {A B : Type*} [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]
    [MeasurableSpace A] [MeasurableSpace B] [MeasurableSingletonClass A] [MeasurableSingletonClass B] :
    (finiteUniformLaw A).prod (finiteUniformLaw B) = finiteUniformLaw (A × B) := by
  apply finiteUniform_eq_of_singletons
  intro p
  rw [show ({p} : Set (A × B)) = ({p.1} : Set A) ×ˢ ({p.2} : Set B) by ext z; simp [Prod.ext_iff],
    Measure.prod_prod,finiteUniform_singleton,finiteUniform_singleton]
  simp [Fintype.card_prod,Nat.cast_mul,ENNReal.mul_inv]

/-- A bijective encoding preserves the finite uniform law. -/
theorem finiteUniform_equiv_preserving {A B : Type*} [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]
    [MeasurableSpace A] [MeasurableSpace B] [MeasurableSingletonClass A] [MeasurableSingletonClass B]
    (e : A ≃ B) : MeasurePreserving e (finiteUniformLaw A) (finiteUniformLaw B) := by
  have hm : Measurable e := measurable_of_countable _
  refine ⟨hm,?_⟩
  letI : IsProbabilityMeasure ((finiteUniformLaw A).map e) := Measure.isProbabilityMeasure_map hm.aemeasurable
  apply finiteUniform_eq_of_singletons
  intro b
  rw [Measure.map_apply hm (measurableSet_singleton _)]
  have he : e ⁻¹' {b} = {e.symm b} := by ext a; simp [Equiv.apply_eq_iff_eq_symm_apply]
  rw [he,finiteUniform_singleton]
  simp [Fintype.card_congr e]

/-- Independent finite projections of two probability spaces
give the uniform law on the finite product. -/
theorem uniformProduct_projection {Ω Ξ A B : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ξ]
    [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]
    [MeasurableSpace A] [MeasurableSpace B] [MeasurableSingletonClass A] [MeasurableSingletonClass B]
    (μ : Measure Ω) (ν : Measure Ξ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (f : Ω → A) (g : Ξ → B)
    (hf : MeasurePreserving f μ (finiteUniformLaw A))
    (hg : MeasurePreserving g ν (finiteUniformLaw B)) :
    MeasurePreserving (fun p : Ω × Ξ => (f p.1,g p.2)) (μ.prod ν) (finiteUniformLaw (A × B)) := by
  let h (p : Ω × Ξ) := (f p.1,g p.2)
  have hm : Measurable h := (hf.measurable.comp measurable_fst).prodMk (hg.measurable.comp measurable_snd)
  refine ⟨hm,?_⟩
  letI : IsProbabilityMeasure ((μ.prod ν).map h) := Measure.isProbabilityMeasure_map hm.aemeasurable
  apply finiteUniform_eq_of_singletons
  intro z
  have he : h ⁻¹' {z} = (f ⁻¹' {z.1}) ×ˢ (g ⁻¹' {z.2}) := by
    ext p
    simp [h,Prod.ext_iff]
  rw [Measure.map_apply hm (measurableSet_singleton _),he,Measure.prod_prod,
    ← Measure.map_apply hf.measurable (measurableSet_singleton _),hf.map_eq,
    ← Measure.map_apply hg.measurable (measurableSet_singleton _),hg.map_eq,
    finiteUniform_singleton,finiteUniform_singleton]
  simp [Fintype.card_prod,Nat.cast_mul,ENNReal.mul_inv]

/-- A uniformly bounded family of finite conditional event
probabilities remains bounded after averaging the other vector. -/
theorem finiteUniform_product_event_le {A B : Type*} [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]
    [MeasurableSpace A] [MeasurableSpace B] [MeasurableSingletonClass A] [MeasurableSingletonClass B]
    (P : A → B → Prop) (c : ℝ≥0∞)
    (h : ∀ a, finiteUniformLaw B {b | P a b} ≤ c) :
    finiteUniformLaw (A × B) {z | P z.1 z.2} ≤ c := by
  rw [← finiteUniform_prod_eq,Measure.prod_apply (Set.toFinite _).measurableSet]
  exact (lintegral_mono fun a => h a).trans_eq (by rw [lintegral_const,measure_univ,mul_one])

/-- Initial fair coordinates can be tested on their finite
uniform vector. -/
theorem fairRoot_finiteVector_event (n : ℕ) (P : (Fin n → Fin 2) → Prop) :
    fairRootLaw ℕ {x | P (fun i => x i.val)} = finiteUniformLaw (Fin n → Fin 2) {v | P v} := by
  let f (x : ℕ → Fin 2) (i : Fin n) := x i.val
  have hm : Measurable f := measurable_pi_lambda _ (fun i => measurable_pi_apply i.val)
  change fairRootLaw ℕ (f ⁻¹' {v | P v}) = _
  rw [← Measure.map_apply hm (Set.toFinite _).measurableSet,fairRoot_map_initialVector]

/-- Uniform event mass as a real finite sum of normalized
indicators, convenient for the explicit copied-word formulas. -/
theorem finiteUniform_event_sum {A : Type*} [Fintype A] [Nonempty A]
    [MeasurableSpace A] [MeasurableSingletonClass A] (P : A → Prop) :
    finiteUniformLaw A {a | P a} =
      ENNReal.ofReal (∑ a : A, if P a then (Fintype.card A : ℝ)⁻¹ else 0) := by
  rw [finiteUniform_event,← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,
    ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_natCast,ENNReal.ofReal_inv_of_pos (by positivity),
    ENNReal.ofReal_natCast]

/-- The finite uniform event is the ordinary uniform word
probability used in finite-word concentration. -/
theorem finiteUniform_wordProb {q : ℕ} (hq : 0 < q) (n : ℕ) (P : (Fin n → Fin q) → Prop) :
    letI : Nonempty (Fin q) := ⟨⟨0,hq⟩⟩
    finiteUniformLaw (Fin n → Fin q) {v | P v} = ENNReal.ofReal (Agafonov.wordProb n P) := by
  letI : Nonempty (Fin q) := ⟨⟨0,hq⟩⟩
  rw [finiteUniform_event,Agafonov.wordProb,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow,
    ENNReal.ofReal_div_of_pos (by positivity),ENNReal.ofReal_natCast,ENNReal.ofReal_pow (by positivity),
    ENNReal.ofReal_natCast,div_eq_mul_inv,Fintype.card_fin]

/-- Restricting a vector of uniform finite letters to injectively
specified coordinates preserves the uniform vector law. -/
theorem finiteUniform_vector_projection {A : Type*} [Fintype A] [Nonempty A]
    [MeasurableSpace A] [MeasurableSingletonClass A] {n m : ℕ}
    (addr : Fin n → Fin m) (ha : Function.Injective addr) :
    MeasurePreserving (fun (v : Fin m → A) (i : Fin n) => v (addr i))
      (finiteUniformLaw (Fin m → A)) (finiteUniformLaw (Fin n → A)) := by
  let μ := finiteUniformLaw A
  have hproduct (d : ℕ) :
      Measure.infinitePi (fun _ : Fin d => μ) = finiteUniformLaw (Fin d → A) := by
    apply finiteUniform_eq_of_singletons
    intro u
    have he : ({u} : Set (Fin d → A)) = Set.pi ((Finset.univ : Finset (Fin d)) : Set (Fin d)) (fun i => {u i}) := by
      ext x
      simp only [Set.mem_singleton_iff,Set.mem_pi,Finset.mem_coe,Finset.mem_univ,true_implies]
      exact ⟨congrFun,funext⟩
    rw [he,Measure.infinitePi_pi _ (fun i _ => measurableSet_singleton _)]
    have hmass (a : A) : μ {a} = (Fintype.card A : ℝ≥0∞)⁻¹ := finiteUniform_singleton a
    simp only [hmass,Finset.prod_const,Finset.card_univ,Fintype.card_fin,Fintype.card_fun,Nat.cast_pow,ENNReal.inv_pow]
  refine ⟨measurable_pi_lambda _ (fun i => measurable_pi_apply (addr i)),?_⟩
  rw [← hproduct m,← hproduct n]
  exact Measure.map_infinitePi_infinitePi_of_inj ha

/-- The raw bit projection of a uniformly sampled primitive
vector is a uniform binary vector. -/
theorem blindUniformDraw_raw_preserving (d b n : ℕ) (hd : 0 < d) :
    letI : Nonempty (Fin d) := ⟨⟨0,hd⟩⟩
    letI : Nonempty (Fin (2*d)) := ⟨⟨0,by omega⟩⟩
    MeasurePreserving (fun (v : Fin n → Fin (2*d)) i => (blindUniformDraw b (v i)).2)
      (finiteUniformLaw (Fin n → Fin (2*d))) (finiteUniformLaw (Fin n → Fin 2)) := by
  letI : Nonempty (Fin d) := ⟨⟨0,hd⟩⟩
  letI : Nonempty (Fin (2*d)) := ⟨⟨0,by omega⟩⟩
  let e : (Fin n → Fin (2*d)) ≃ (Fin n → Fin 2) × (Fin n → Fin d) :=
    { toFun := fun v => (fun i => ((finProdFinEquiv : Fin 2 × Fin d ≃ Fin (2*d)).symm (v i)).1,
        fun i => ((finProdFinEquiv : Fin 2 × Fin d ≃ Fin (2*d)).symm (v i)).2)
      invFun := fun v i => finProdFinEquiv (v.1 i,v.2 i)
      left_inv := by intro v; funext i; exact Equiv.apply_symm_apply _ _
      right_inv := by intro v; apply Prod.ext <;> funext i <;> simp }
  have h := finiteUniform_equiv_preserving e
  rw [← finiteUniform_prod_eq] at h
  exact measurePreserving_fst.comp h

end
end Agafonov.Closing.Heads
