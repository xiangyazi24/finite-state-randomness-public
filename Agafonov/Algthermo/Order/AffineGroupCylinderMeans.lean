module
public import Agafonov.Algthermo.Order.AffineGroupPhaseLabels
public import Agafonov.Algthermo.Order.AffineGroupSlopeBudget
public import Agafonov.Algthermo.Order.ActiveQueryReindex
public import Agafonov.Algthermo.Order.ScalarMeanLimits
@[expose] public section

/-!
# Cylinder means of the disjoint affine group sampler

For item 7, Theorems 1 and 5, a full group uses one source slope per
slot. The source order budget forces all full group-index forms to
have the same slope. Their perturbations vanish by the one-slope kernel.
-/

namespace Agafonov.Algthermo.Order

open Agafonov.Algthermo MeasureTheory Filter Topology
open scoped BigOperators Classical

noncomputable section

private def completeGroup {r k : ℕ} (L : Fin k → AffineForm ⊕ AffineForm)
    (slot : Fin k → Fin r) : AffineForm ⊕ AffineForm → Prop
  | Sum.inl a => Finset.univ ⊆ queriedSlots L slot (Sum.inl a)
  | Sum.inr _ => False

private theorem completeGroup_left {r k : ℕ} {L : Fin k → AffineForm ⊕ AffineForm}
    {slot : Fin k → Fin r} {a : AffineForm ⊕ AffineForm} (h : completeGroup L slot a) :
    ∃ f : AffineForm, a = Sum.inl f ∧ Finset.univ ⊆ queriedSlots L slot a := by
  cases a with
  | inl f => exact ⟨f, rfl, h⟩
  | inr _ => exact False.elim h

/-- The cylinder probability of the affine group sampler. -/
def affineGroupCylinderMean {b r k : ℕ} (hr : 0 < r) (g : Fin r → AffineForm)
    (μ : Measure ((ℕ ⊕ ℕ) → Fin r → Fin b)) (f : Fin k → AffineForm)
    (w : Fin k → Fin b) (t : ℕ) : ℝ :=
  ∫ z, (if affineCylinder (affineGroupTape hr g z) f w t then (1 : ℝ) else 0) ∂μ

private theorem affineGroupCylinders_onPhase {b r k h : ℕ} [Nonempty (Fin b)]
    (hr : 0 < r) (g : Fin r → AffineForm)
    (hg : Function.Injective (fun a : ℕ × Fin r => (g a.2).cell a.1))
    (hbudget : AffineGroupSlopeBudget g h)
    (d : Fin b → ℝ) (hd : ∑ a, d a = 0) (hD : ∀ a, |d a| ≤ 1)
    (v : ℕ → ℝ) (hv : NullKernel (some 1) v) (hV : ∀ n, |v n| ≤ 1)
    (f : Fin k → AffineForm) (hf : Function.Injective f)
    (hs : (Finset.univ.image (fun i => (f i).slope)).card ≤ h) (w : Fin k → Fin b)
    (P : ℕ) (hP : 0 < P) (hdiv : ∀ i, (g i).slope ∣ P) (θ : ℕ) :
    let μ := Measure.infinitePi (affineGroupLaw hr d hd hD v hV)
    Tendsto (scalarCesaro (fun t => affineGroupCylinderMean hr g μ f w (t*P+θ)))
      atTop (𝓝 (((b : ℝ)^k)⁻¹)) := by
  dsimp only
  obtain ⟨L, slot, hsl, hphase⟩ := affineGroup_phase_labels hr g hg f P hP hdiv θ
  let T := Finset.univ.image L
  let R := T.filter (completeGroup L slot)
  let read (i : R) : AffineForm := i.val.elim id id
  have hleft (i : R) : i.val = Sum.inl (read i) ∧ Finset.univ ⊆ queriedSlots L slot i.val := by
    obtain ⟨a, ha, hslot⟩ := completeGroup_left (Finset.mem_filter.mp i.property).2
    exact ⟨by change i.val = Sum.inl (Sum.elim id id i.val); rw [ha]; rfl, hslot⟩
  have hread : Function.Injective read := by
    intro i j hij
    apply Subtype.ext
    rw [(hleft i).1, (hleft j).1, hij]
  let A := (Finset.univ.image (fun i => (f i).slope)).image (fun x => P*x)
  have hAc : A.card ≤ h := Finset.card_image_le.trans hs
  have hcont (i : R) (j : Fin r) : (read i).slope * (g j).slope ∈ A := by
    obtain ⟨k, hk, hkj⟩ := Finset.mem_image.mp ((hleft i).2 (Finset.mem_univ j))
    have hL := (Finset.mem_filter.mp hk).2
    rw [(hleft i).1] at hL
    have H := hsl k (read i) hL
    rw [hkj] at H
    rw [mul_comm, H]
    exact Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ (Finset.mem_univ k))
  have hcount : ∀ j ∈ (some 1 : Option ℕ),
      (Finset.univ.image (fun i : R => (read i).slope)).card ≤ j := by
    intro j hj
    have hj' : 1 = j := by simpa using hj
    subst j
    apply Finset.card_le_one.mpr
    intro a ha b hb
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hb
    exact hbudget A hAc _ _ (read i).positive (read j).positive (hcont i) (hcont j)
  let c (a : AffineForm ⊕ AffineForm) := ∏ i : Fin r, d (queriedWord L slot w a i)
  have H := scalarCesaro_mul_const (nullKernel_mean_affine_bias_product hv read hread hcount
    (fun i => c i.val)) (((b : ℝ)^k)⁻¹)
  rw [one_mul] at H
  apply scalarCesaro_eventually_congr H
  have htend : Tendsto (fun t : ℕ => t*P+θ) atTop atTop := by
    apply tendsto_atTop.mpr
    intro a
    filter_upwards [eventually_ge_atTop a] with t ht
    exact ht.trans ((Nat.le_mul_of_pos_right _ hP).trans (Nat.le_add_right _ _))
  filter_upwards [hphase, eventually_evaluateGroupLabel_injOn T,
    htend.eventually (eventually_injective_cells f hf)] with t ht hEval hCells
  let φ := evaluateGroupLabel t
  have hInjective : Function.Injective (fun j => (φ (L j), slot j)) := by
    intro i j hij
    apply hCells
    apply affineGroupAddress_injective hr g
    rw [ht i, ht j]
    exact hij
  have hw : affineGroupCylinderMean hr g (Measure.infinitePi (affineGroupLaw hr d hd hD v hV))
      f w (t*P+θ) = ((b : ℝ)^k)⁻¹ * ∏ a ∈ T,
      (1 + if Finset.univ ⊆ queriedSlots L slot a then affineGroupBias v (φ a) * c a else 0) := by
    unfold affineGroupCylinderMean affineCylinder affineGroupTape affineGroupLaw
    simp only [ht]
    have Hq := activeQuery_cylinder_reindex Finset.univ
      ⟨⟨0, hr⟩, Finset.mem_univ _⟩ d hd hD (affineGroupBias v)
      (fun a => by cases a with | inl n => exact hV n | inr _ => simp [affineGroupBias])
      L slot w φ hEval hInjective
    simp only [Fintype.card_fin] at Hq
    refine Eq.trans ?_ Hq
    apply integral_congr_ae
    exact Eventually.of_forall fun z => by
      by_cases he : ∀ j : Fin k, z (evaluateGroupLabel t (L j)) (slot j) = w j
      · simp [φ, he]
      · simp [φ, he]
  have hprod : (∏ a : R, (1 + c a.val * v ((read a).cell t))) = ∏ a ∈ T,
      (1 + if Finset.univ ⊆ queriedSlots L slot a then affineGroupBias v (φ a) * c a else 0) := by
    calc
      _ = ∏ a ∈ R, (1 + c a * v ((a.elim id id).cell t)) := Finset.prod_coe_sort R _
      _ = _ := by
        change (∏ a ∈ T.filter (completeGroup L slot),
          (1 + c a * v ((a.elim id id).cell t))) = _
        rw [Finset.prod_filter]
        apply Finset.prod_congr rfl
        intro a _
        cases a with
        | inl A =>
          by_cases he : Finset.univ ⊆ queriedSlots L slot (Sum.inl A)
          · simp [completeGroup, affineGroupBias, φ, evaluateGroupLabel, he, mul_comm]
          · simp [completeGroup, he]
        | inr A => simp [completeGroup, affineGroupBias, φ, evaluateGroupLabel]
  rw [hw, hprod]
  exact mul_comm _ _

/-- All affine cylinder means at the prescribed finite order are uniform. -/
theorem affineGroupCylinderMean_uniform {b r k h : ℕ} [Nonempty (Fin b)]
    (hr : 0 < r) (g : Fin r → AffineForm)
    (hg : Function.Injective (fun a : ℕ × Fin r => (g a.2).cell a.1))
    (hbudget : AffineGroupSlopeBudget g h)
    (d : Fin b → ℝ) (hd : ∑ a, d a = 0) (hD : ∀ a, |d a| ≤ 1)
    (v : ℕ → ℝ) (hv : NullKernel (some 1) v) (hV : ∀ n, |v n| ≤ 1)
    (f : Fin k → AffineForm) (hf : Function.Injective f)
    (hs : (Finset.univ.image (fun i => (f i).slope)).card ≤ h) (w : Fin k → Fin b) :
    let μ := Measure.infinitePi (affineGroupLaw hr d hd hD v hV)
    Tendsto (scalarCesaro (affineGroupCylinderMean hr g μ f w)) atTop (𝓝 (((b : ℝ)^k)⁻¹)) := by
  dsimp only
  let P : ℕ := ∏ i : Fin r, (g i).slope
  have hP : 0 < P := Finset.prod_pos (fun i _ => (g i).positive)
  have hdiv (i : Fin r) : (g i).slope ∣ P := Finset.dvd_prod_of_mem _ (Finset.mem_univ _)
  let μ := Measure.infinitePi (affineGroupLaw hr d hd hD v hV)
  let U := affineGroupCylinderMean hr g μ f w
  let c : ℝ := ((b : ℝ)^k)⁻¹
  have hc : 0 ≤ c := by positivity
  have hm (t : ℕ) : 0 ≤ U t ∧ U t ≤ 1 := by
    unfold U affineGroupCylinderMean
    have hl (z : (ℕ ⊕ ℕ) → Fin r → Fin b) :
        0 ≤ (if affineCylinder (affineGroupTape hr g z) f w t then (1 : ℝ) else 0) := by
      split_ifs <;> positivity
    have hu (z : (ℕ ⊕ ℕ) → Fin r → Fin b) :
        (if affineCylinder (affineGroupTape hr g z) f w t then (1 : ℝ) else 0) ≤ 1 := by
      split_ifs <;> norm_num
    refine ⟨integral_nonneg hl, ?_⟩
    calc
      _ ≤ ∫ _ : (ℕ ⊕ ℕ) → Fin r → Fin b, (1 : ℝ) ∂μ :=
        integral_mono_of_nonneg (Eventually.of_forall hl) (integrable_const _) (Eventually.of_forall hu)
      _ = _ := by simp [μ]
  have H := scalarCesaro_of_phases (fun t => U t - c) (1+c)
    (fun t => abs_le.mpr ⟨by linarith [(hm t).1], by linarith [(hm t).2]⟩) P hP
    (fun θ _ => by
      have Hθ := affineGroupCylinders_onPhase hr g hg hbudget d hd hD v hv hV f hf hs w P hP hdiv θ
      simpa only [c, sub_self] using scalarCesaro_sub_const Hθ c)
  exact scalarCesaro_of_sub_const H

end

end Agafonov.Algthermo.Order
