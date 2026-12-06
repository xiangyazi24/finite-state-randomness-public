module
public import Agafonov.Algthermo.Order.ActiveQueryReindex
public import Agafonov.Algthermo.Order.PeriodicTape
public import Agafonov.Algthermo.Order.ScalarMeanLimits
@[expose] public section

/-!
# Affine cylinder limits for periodic group sampling

In item 7, Lemma X, a null kernel supplies the biases of groups on a
single periodic grid. Selecting a parameter residue fixes the slot
of each affine source query.
-/

namespace Agafonov.Algthermo.Order

open Agafonov.Algthermo MeasureTheory Filter Topology
open scoped BigOperators

noncomputable section

/-- Cylinder probability for the tape read from the perturbed period laws. -/
def periodicCylinderMean {b P k : ℕ} (hP : 0 < P) (o : ℕ)
    (μ : Measure (ℕ → Fin P → Fin b)) (f : Fin k → AffineForm) (w : Fin k → Fin b)
    (t : ℕ) : ℝ := by
  classical
  exact ∫ z, (if affineCylinder (periodicTape hP o z) f w t then (1 : ℝ) else 0) ∂μ

private theorem cylinderMean_bounds {b P k : ℕ} (hP : 0 < P) (o : ℕ)
    (μ : Measure (ℕ → Fin P → Fin b)) [IsProbabilityMeasure μ]
    (f : Fin k → AffineForm) (w : Fin k → Fin b) (t : ℕ) :
    0 ≤ periodicCylinderMean hP o μ f w t ∧ periodicCylinderMean hP o μ f w t ≤ 1 := by
  classical
  have hnonneg (z : ℕ → Fin P → Fin b) :
      0 ≤ (if affineCylinder (periodicTape hP o z) f w t then (1 : ℝ) else 0) := by
    split_ifs <;> positivity
  have hle (z : ℕ → Fin P → Fin b) :
      (if affineCylinder (periodicTape hP o z) f w t then (1 : ℝ) else 0) ≤ 1 := by
    split_ifs <;> norm_num
  refine ⟨integral_nonneg hnonneg, ?_⟩
  calc
    _ ≤ ∫ _ : ℕ → Fin P → Fin b, (1 : ℝ) ∂μ :=
      integral_mono_of_nonneg (Eventually.of_forall hnonneg) (integrable_const _)
        (Eventually.of_forall hle)
    _ = 1 := by simp

/-- On one phase, the group-index forms have the original slopes, so the
null-kernel condition removes all nonconstant terms of the cylinder mean. -/
private theorem periodic_phase_cylinder_mean {b P k : ℕ} [Nonempty (Fin b)]
    (hP : 0 < P) (o θ : ℕ) (S : Finset (Fin P)) (hS : S.Nonempty)
    (d : Fin b → ℝ) (hd : ∑ a, d a = 0) (hb : ∀ a, |d a| ≤ 1)
    {h : Option ℕ} (v : ℕ → ℝ) (hv : NullKernel h v) (hV : ∀ t, |v t| ≤ 1)
    (f : Fin k → AffineForm) (hf : Function.Injective f)
    (hs : ∀ j ∈ h, (Finset.univ.image (fun i => (f i).slope)).card ≤ j)
    (w : Fin k → Fin b) :
    let p (m : ℕ) := (activeGroupPMF S hS d hd hb (v m) (hV m)).toMeasure
    Tendsto (scalarCesaro (fun t =>
      periodicCylinderMean hP o (Measure.infinitePi p) f w (t * P + θ)))
      atTop (𝓝 (((b : ℝ)^k)⁻¹)) := by
  classical
  dsimp only
  let p (m : ℕ) := (activeGroupPMF S hS d hd hb (v m) (hV m)).toMeasure
  choose g slot hg using fun i : Fin k => affineCell_group_phase (f i) P o θ hP
  let T := (Finset.univ : Finset (Fin k)).image g
  let R := T.filter fun j => S ⊆ queriedSlots g slot j
  let c (j : AffineForm) := ∏ i ∈ S, d (queriedWord g slot w j i)
  have hsR : ∀ j ∈ h,
      (Finset.univ.image (fun i : R => i.val.slope)).card ≤ j := by
    intro j hj
    apply (Finset.card_le_card ?_).trans (hs j hj)
    intro l hl
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hl
    obtain ⟨i', _, hform⟩ := Finset.mem_image.mp (Finset.mem_filter.mp i.property).1
    exact Finset.mem_image.mpr ⟨i', Finset.mem_univ _, (hg i').1.symm.trans
      ((congrArg AffineForm.slope hform).trans hi)⟩
  have H := nullKernel_mean_affine_bias_product hv (fun i : R => i.val)
    Subtype.val_injective hsR (fun i => c i)
  have H' := scalarCesaro_mul_const H (((b : ℝ)^k)⁻¹)
  rw [one_mul] at H'
  apply scalarCesaro_eventually_congr H'
  have htend : Tendsto (fun t : ℕ => t * P + θ) atTop atTop :=
    tendsto_atTop.mpr fun a => (eventually_ge_atTop a).mono (fun t ht =>
      ht.trans ((Nat.le_mul_of_pos_right _ hP).trans (Nat.le_add_right _ _)))
  have hfE := htend.eventually (eventually_injective_cells f hf)
  have hgE := eventually_injective_cells (fun i : T => i.val) Subtype.val_injective
  have hcE := eventually_all.mpr fun i => (hg i).2
  filter_upwards [hfE, hgE, hcE] with t htF htG ht
  let L (i : Fin k) := (g i).cell t
  have hL (i : Fin k) : periodicLabel P o ((f i).cell (t * P + θ)) = L i := by
    rw [ht i, periodicLabel_block hP]
  have hS' (i : Fin k) : periodicSlot hP o ((f i).cell (t * P + θ)) = slot i := by
    rw [ht i, periodicSlot_block hP]
  have hInjective : Function.Injective (fun i => (L i, slot i)) := by
    intro i j hij
    apply htF
    change (f i).cell (t*P+θ) = (f j).cell (t*P+θ)
    have h₁ : (g i).cell t = (g j).cell t := congrArg Prod.fst hij
    have h₂ : slot i = slot j := congrArg Prod.snd hij
    rw [ht i, ht j, h₁, h₂]
  let φ (a : AffineForm) := a.cell t
  have hT : Set.InjOn φ T := by
    intro u hu u' hu' he
    have hsub : (⟨u, hu⟩ : T) = ⟨u', hu'⟩ := htG he
    exact congrArg Subtype.val hsub
  have hphase :
      periodicCylinderMean hP o (Measure.infinitePi p) f w (t * P + θ) =
        ((b : ℝ)^k)⁻¹ * ∏ i ∈ T,
          (1 + if S ⊆ queriedSlots g slot i then v (i.cell t) * c i else 0) := by
    unfold periodicCylinderMean affineCylinder periodicTape
    simp only [hL, hS']
    have H := activeQuery_cylinder_reindex S hS d hd hb v hV g slot w φ hT hInjective
    simp only [Fintype.card_fin, φ] at H
    refine Eq.trans ?_ H
    apply integral_congr_ae
    exact Eventually.of_forall fun z => by
      by_cases he : ∀ j : Fin k, z ((g j).cell t) (slot j) = w j
      · simp [L, he]
      · simp [L, he]
  have hprod : (∏ i : R, (1 + c (i : AffineForm) * v ((i : AffineForm).cell t))) =
      ∏ i ∈ T, (1 + if S ⊆ queriedSlots g slot i then v (i.cell t) * c i else 0) := by
    calc
      _ = ∏ i ∈ R, (1+c i * v (i.cell t)) := Finset.prod_coe_sort R _
      _ = _ := by
        change (∏ i ∈ T.filter (fun i => S ⊆ queriedSlots g slot i), (1+c i * v (i.cell t))) = _
        rw [Finset.prod_filter]
        apply Finset.prod_congr rfl
        intro i _
        by_cases hi : S ⊆ queriedSlots g slot i <;> simp [hi, mul_comm]
  rw [hphase, hprod]
  exact mul_comm _ _

/-- The cylinder probabilities of the periodic sampler have the uniform
Cesàro limit for every admissible affine test. -/
theorem periodic_cylinder_mean {b P k : ℕ} [Nonempty (Fin b)]
    (hP : 0 < P) (o : ℕ) (S : Finset (Fin P)) (hS : S.Nonempty)
    (d : Fin b → ℝ) (hd : ∑ a, d a = 0) (hb : ∀ a, |d a| ≤ 1)
    {h : Option ℕ} (v : ℕ → ℝ) (hv : NullKernel h v) (hV : ∀ t, |v t| ≤ 1)
    (f : Fin k → AffineForm) (hf : Function.Injective f)
    (hs : ∀ j ∈ h, (Finset.univ.image (fun i => (f i).slope)).card ≤ j)
    (w : Fin k → Fin b) :
    let p (m : ℕ) := (activeGroupPMF S hS d hd hb (v m) (hV m)).toMeasure
    Tendsto (scalarCesaro (periodicCylinderMean hP o (Measure.infinitePi p) f w))
      atTop (𝓝 (((b : ℝ)^k)⁻¹)) := by
  dsimp only
  let p (m : ℕ) := (activeGroupPMF S hS d hd hb (v m) (hV m)).toMeasure
  let U := periodicCylinderMean hP o (Measure.infinitePi p) f w
  let c : ℝ := ((b : ℝ)^k)⁻¹
  have hc : 0 ≤ c := by positivity
  have H := scalarCesaro_of_phases (fun t => U t - c) (1 + c)
    (fun t => by
      obtain ⟨h₁, h₂⟩ := cylinderMean_bounds hP o (Measure.infinitePi p) f w t
      apply abs_le.mpr
      change 0 ≤ U t at h₁
      change U t ≤ 1 at h₂
      constructor <;> linarith)
    P hP (fun θ _ => by
      simpa only [c, U, p, sub_self] using
        scalarCesaro_sub_const (periodic_phase_cylinder_mean hP o θ S hS d hd hb
          v hv hV f hf hs w) c)
  exact scalarCesaro_of_sub_const H

end

end Agafonov.Algthermo.Order
