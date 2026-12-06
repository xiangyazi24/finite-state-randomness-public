module
public import Agafonov.Algthermo.Order.RankPatchSums
@[expose] public section

/-!
# Finite-order preservation by deterministic comparable selectors

The sufficient direction of item 7, Theorem S, averages each chosen
rank patch by finite-order orthogonality. Its weighted cylinder has
zero mean, and the uncovered ranks contribute at most their density.
-/

namespace Agafonov.Algthermo.Order

open Agafonov.Algthermo Agafonov.Kamae1973 Filter Topology
open scoped BigOperators Classical

noncomputable section

private theorem chart_slope_count {r : ℕ} {f g : Fin r → AffineForm}
    (h : ∀ i j, (f i).slope = (f j).slope → (g i).slope = (g j).slope) :
    (Finset.univ.image (fun i => (g i).slope)).card ≤
      (Finset.univ.image (fun i => (f i).slope)).card := by
  let F := Finset.univ.image (fun i => (f i).slope)
  let a (s : F) : Fin r := (Finset.mem_image.mp s.property).choose
  have ha (s : F) : (f (a s)).slope = s.val :=
    (Finset.mem_image.mp s.property).choose_spec.2
  calc
    _ ≤ (Finset.univ.image (fun s : F => (g (a s)).slope)).card := by
      apply Finset.card_le_card
      intro n hn
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hn
      let s : F := ⟨(f i).slope, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
      exact Finset.mem_image.mpr ⟨s, Finset.mem_univ _, h (a s) i (ha s)⟩
    _ ≤ (Finset.univ : Finset F).card := Finset.card_image_le
    _ = _ := by simp [F]

private theorem mean_full_cylinder {r b : ℕ} (hb : 2 ≤ b) (w : Fin r → Fin b) :
    (∑ v : Fin r → Fin b, ((if v = w then (1 : ℝ) else 0) - ((b : ℝ) ^ r)⁻¹)) = 0 := by
  have hpos : (b : ℝ) ≠ 0 := by exact_mod_cast (show b ≠ 0 by omega)
  simp only [Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_fun, Fintype.card_fin,
    Nat.cast_pow, mul_inv_cancel₀ (pow_ne_zero _ hpos), sub_self]

private theorem abs_centered_cylinder_le {b r : ℕ} (hb : 2 ≤ b) (v w : Fin r → Fin b) :
    |(if v = w then (1 : ℝ) else 0) - ((b : ℝ) ^ r)⁻¹| ≤ 1 := by
  have h1 : (1 : ℝ) ≤ b := by exact_mod_cast (show 1 ≤ b by omega)
  have hle : ((b : ℝ) ^ r)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ h1)
  have hnonneg : 0 ≤ ((b : ℝ) ^ r)⁻¹ := by positivity
  split_ifs <;> apply abs_le.mpr <;> constructor <;> linarith

/-- A completely deterministic selector with comparable ranks preserves
joint normality at each fixed positive order. -/
theorem preserves_finite_of_cd_and_comparable {e : ℕ → ℕ} (he : StrictMono e)
    (hg : HasLinearGrowth e) (hc : ComparableRanks e) (hcd : ConditionFour e)
    {h b : ℕ} (hh : 0 < h) (hb : 2 ≤ b) {x : ℕ → Fin b} (hx : JointNormal h x) :
    JointNormal h (x ∘ e) := by
  apply atOrder_of_affine_cylinders (h := some h)
  intro r _ f hf hn w
  have hn' := hn h (by simp)
  let c : ℝ := ((b : ℝ) ^ r)⁻¹
  let U (v : Fin r → Fin b) : ℝ := (if v = w then 1 else 0) - c
  let a (t : ℕ) : ℝ := U (fun j => x (e ((f j).cell t)))
  have hmean : Tendsto (scalarCesaro a) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨D, P, hD, hp, hgood⟩ := finite_rank_patch_cover he hg hc f (half_pos hε)
    let V := P.filter (fun p => Function.Injective p.queries)
    let k := Fintype.card V
    let E : Fin k ≃ V := (Fintype.equivFin V).symm
    let p (i : Fin k) : RankPatch r := (E i).val
    have hpP (i : Fin k) : p i ∈ P := (Finset.mem_filter.mp (E i).property).1
    have hpD (i : Fin k) : (p i).residue < D := (hp _ (hpP i)).1
    let g (i : Fin k) (n : ℕ) := D * n + (p i).residue
    let Q (i : Fin k) (T : ℕ) := rangeOneCount (g i) (e T)
    let covered := fun t => ∃ (i : Fin k) (n : ℕ), e t = g i n ∧
      firstEffectivePatch (D := D) p e f i n
    have hcov : ∀ᶠ t : ℕ in atTop, (∃ v ∈ P, v.describes D e f t) → covered t := by
      filter_upwards [eventually_injective_cells f hf,
        eventually_nonnegative_slope_bases (fun i => (f i).slope)
          (fun i => (f i).offset) (fun i => (f i).positive)] with t ht hnon htest
      obtain ⟨v, hv, n, hanchor, hcells⟩ := htest
      have hvInj : Function.Injective v.queries := by
        intro i j hij
        apply ht (he.injective _)
        rw [hcells i, hcells j, hij]
      obtain ⟨i, hi⟩ := E.surjective (⟨v, Finset.mem_filter.mpr ⟨hv, hvInj⟩⟩ : V)
      have hpi : p i = v := congrArg Subtype.val hi
      have hactive : (p i).effective D e f n := by
        rw [hpi]
        exact rankPatch_effective_of_describes he hnon hanchor hcells
      obtain ⟨j, hj, hfirst⟩ := exists_firstEffectivePatch_of_effective p e f hactive
      exact ⟨j, n, by simpa only [g, hj, hpi] using hanchor, hfirst⟩
    have hsum (i : Fin k) : Tendsto (fun T =>
      (∑ n ∈ (Finset.range (Q i T)).filter (firstEffectivePatch (D := D) p e f i),
        U (fun j => x (((p i).queries j).cell n))) / (T : ℝ)) atTop (𝓝 0) := by
      let E' : Bool ≃ Fin 2 := Fintype.equivFin Bool
      let z n := E' (decide (firstEffectivePatch (D := D) p e f i n))
      let weight (v : Fin 2) : ℝ := if E'.symm v then 1 else 0
      have hz : VanishingBlockEntropy z :=
        (firstEffectivePatch_vanishing hcd hD p f i).map E'
      have hslope := (chart_slope_count ((hp _ (hpP i)).2)).trans hn'
      have hlim := finiteOrthogonality hb hh x hx 2 z
        (fun _ _ hν => hz.profile_zero hν) r (p i).queries
        (Finset.mem_filter.mp (E i).property).2 hslope U weight (mean_full_cylinder hb w)
      apply (rankPatch_average_at_cutoff he hg (s := (p i).residue) hD hlim).congr
      intro T
      dsimp only [g, Q, weight, z]
      rw [Finset.sum_filter]
      congr 1
      apply Finset.sum_congr rfl
      intro n _
      simp only [Equiv.symm_apply_apply]
      by_cases H : firstEffectivePatch (D := D) p e f i n <;> simp [H]
    have hall := tendsto_finsetSum (Finset.univ : Finset (Fin k)) (fun i _ => hsum i)
    rw [Finset.sum_const_zero] at hall
    have hcut : Tendsto (fun T => (∑ t ∈ (Finset.range T).filter covered, a t) / (T : ℝ))
        atTop (𝓝 0) := by
      apply hall.congr
      intro T
      rw [← Finset.sum_div]
      congr 1
      exact (rankPatch_sum_cover he hD p hpD f x U T).symm
    obtain ⟨M, hM⟩ := eventually_atTop.mp hcov
    have hbd : ∀ᶠ T : ℕ in atTop, (M : ℝ) / T < ε / 4 :=
      (tendsto_const_div_atTop_nhds_zero_nat (M : ℝ)).eventually_lt_const (by linarith)
    filter_upwards [hgood, hbd, Metric.tendsto_nhds.mp hcut (ε/4) (by linarith)]
      with T hgoodT hbdT hsmall
    let bad t := ¬ ∃ v ∈ P, v.describes D e f t
    let : DecidablePred bad := fun t => Classical.propDecidable (bad t)
    let R := (Finset.range T).filter (fun t => ¬ covered t)
    have hR : R.card ≤ ((Finset.range T).filter bad).card + M := by
      calc
        _ ≤ (((Finset.range T).filter bad) ∪ Finset.range M).card := by
          apply Finset.card_le_card
          intro t ht
          obtain ⟨htT, hn⟩ : t ∈ Finset.range T ∧ ¬ covered t := Finset.mem_filter.mp ht
          by_cases hlt : t < M
          · exact Finset.mem_union_right _ (Finset.mem_range.mpr hlt)
          · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨htT,
              fun hv => hn (hM _ (le_of_not_gt hlt) hv)⟩)
        _ ≤ _ := by
          simpa only [Finset.card_range] using
            (Finset.card_union_le ((Finset.range T).filter bad) (Finset.range M))
    have hrem : |(∑ t ∈ R, a t) / (T : ℝ)| ≤ frequency bad T + (M : ℝ) / T := by
      rw [abs_div, abs_of_nonneg (show 0 ≤ (T : ℝ) from Nat.cast_nonneg T)]
      have hr : |∑ t ∈ R, a t| ≤ R.card := calc
        _ ≤ ∑ t ∈ R, |a t| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _ ∈ R, (1 : ℝ) := Finset.sum_le_sum (fun t _ => abs_centered_cylinder_le hb _ w)
        _ = _ := by simp
      rw [frequency, ← add_div, ← Nat.cast_add]
      exact div_le_div_of_nonneg_right (hr.trans (Nat.cast_le.mpr hR)) (Nat.cast_nonneg T)
    have hsplit : scalarCesaro a T = (∑ t ∈ (Finset.range T).filter covered, a t) / (T : ℝ) +
        (∑ t ∈ R, a t) / (T : ℝ) := by
      unfold scalarCesaro
      rw [← add_div, Finset.sum_filter_add_sum_filter_not]
    rw [Real.dist_eq, sub_zero, hsplit]
    rw [Real.dist_eq, sub_zero] at hsmall
    calc
      _ ≤ _ := abs_add_le _ _
      _ < ε := by linarith
  have H := hmean.add (tendsto_const_nhds (x := c))
  rw [zero_add] at H
  apply H.congr'
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with T hT
  have hne : (T : ℝ) ≠ 0 := by exact_mod_cast (show T ≠ 0 by omega)
  have hfun (t : ℕ) : a t = (if affineCylinder (x ∘ e) f w t then 1 else 0) - c := by
    change (if (fun j => x (e ((f j).cell t))) = w then (1 : ℝ) else 0) - c = _
    have hiff : ((fun j => x (e ((f j).cell t))) = w) ↔
        affineCylinder (x ∘ e) f w t := funext_iff
    by_cases hw : affineCylinder (x ∘ e) f w t
    · rw [ite_eq_left (hiff.mpr hw), ite_eq_left hw]
    · rw [ite_eq_right (fun h => hw (hiff.mp h)), ite_eq_right hw]
  simp only [hfun, scalarCesaro, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul, sub_div, mul_div_cancel_left₀ _ hne, sub_add_cancel]
  rw [← Finset.sum_filter]
  simp [frequency]

end

end Agafonov.Algthermo.Order
