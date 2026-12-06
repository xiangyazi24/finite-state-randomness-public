module
public import Agafonov.Algthermo.Order.RankLabels
public import Agafonov.Algthermo.Order.AffineGroupNormality
public import Agafonov.Algthermo.NullKernelBlockTests
public import Agafonov.Algthermo.Order.FairBitLaw
@[expose] public section

/-!
# The geometric obstruction to affine preservation

A failed rank cover provides paired cells invisible to fixed affine
source tests. The selected two-slope test detects their shared labels,
as in the rank obstruction cited by item 7, Theorem 1.
-/

namespace Agafonov.Algthermo.Order

open Agafonov.Algthermo MeasureTheory ProbabilityTheory Filter Topology
open scoped BigOperators Classical ENNReal

noncomputable section

private theorem letterSign_squared (a : Fin 2) :
    kernelLetterSign a * kernelLetterSign a = 1 := by
  by_cases h : a = 0 <;> norm_num [kernelLetterSign, h]

private abbrev fairLabels : ℕ → Measure (Fin 2) := fun _ => fairBitLaw

private theorem fair_cylinder {k : ℕ} (l : Fin k → ℕ) (hl : Function.Injective l)
    (w : Fin k → Fin 2) :
    (∫ z, (if ∀ i, z (l i) = w i then (1 : ℝ) else 0)
      ∂Measure.infinitePi fairLabels) = ((2 : ℝ)^k)⁻¹ := by
  have hprod (z : ℕ → Fin 2) :
      (if ∀ i, z (l i) = w i then (1 : ℝ) else 0) =
        ∏ i, if z (l i) = w i then 1 else 0 := by
    by_cases h : ∀ i, z (l i) = w i
    · simp [h]
    · obtain ⟨i, hi⟩ := not_forall.mp h
      exact (ite_eq_right (not_forall.mpr ⟨i, hi⟩)).trans
        (Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)).symm
  simp_rw [hprod]
  rw [integral_label_product fairLabels l (fun i a => if a = w i then 1 else 0),
    Finset.prod_image (fun _ _ _ _ h => hl h)]
  have hfib (i : Fin k) : (Finset.univ.filter (fun j => l j = l i)) = {i} := by
    ext j
    simp [hl.eq_iff]
  simp_rw [hfib, Finset.prod_singleton, fairBit_indicator]
  simp [one_div]

private theorem scalarCesaro_const_value (c : ℝ) :
    Tendsto (scalarCesaro (fun _ => c)) atTop (𝓝 c) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN
  have hn : (N : ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  simp [scalarCesaro, mul_div_cancel_left₀ _ hn]

private theorem fair_pair_product (i j : ℕ) :
    (∫ z, kernelLetterSign (z i) * kernelLetterSign (z j)
      ∂Measure.infinitePi fairLabels) = if i = j then 1 else 0 := by
  by_cases h : i = j
  · subst j
    simp only [letterSign_squared, integral_const, probReal_univ, smul_eq_mul, one_mul, ite_true]
  · let μ := Measure.infinitePi fairLabels
    have hc : iIndepFun (fun k (z : ℕ → Fin 2) => z k) μ :=
      iIndepFun_infinitePi (P := fairLabels) (X := fun _ (a : Fin 2) => a) (fun _ => measurable_id)
    have hme : Measurable kernelLetterSign := measurable_of_finite _
    have H := (hc.indepFun h).comp hme hme
    have hcalc (k : ℕ) : (∫ z, kernelLetterSign (z k) ∂μ) = 0 := by
      have hmap := integral_map (μ := μ) (φ := fun z : ℕ → Fin 2 => z k)
        (measurable_pi_apply k).aemeasurable hme.aestronglyMeasurable
      rw [Measure.infinitePi_map_eval] at hmap
      rw [← hmap]
      exact fairBit_sign_mean
    change IndepFun (fun z => kernelLetterSign (z i))
      (fun z => kernelLetterSign (z j)) μ at H
    change (∫ z, kernelLetterSign (z i) * kernelLetterSign (z j) ∂μ) = _
    rw [H.integral_fun_mul_eq_mul_integral
      (hme.comp (measurable_pi_apply i)).aestronglyMeasurable
      (hme.comp (measurable_pi_apply j)).aestronglyMeasurable,
      hcalc i, hcalc j, mul_zero, ite_eq_right h]

private def rankPairForms (q : ℕ) (hq : 0 < q) (i : Fin 2) : AffineForm :=
  ⟨if i = 0 then 1 else q, by split_ifs <;> omega, 0⟩

private theorem jointNormal_pair_sign {x : ℕ → Fin 2} (hx : JointNormal 2 x)
    {q : ℕ} (hq : 2 ≤ q) :
    Tendsto (scalarCesaro (fun t =>
      kernelLetterSign (x t) * kernelLetterSign (x (q * t)))) atTop (𝓝 0) := by
  let f := rankPairForms q (by omega)
  have hf : Function.Injective f := by
    intro i j he
    have hs := congrArg AffineForm.slope he
    fin_cases i <;> fin_cases j <;> simp [f, rankPairForms] at hs ⊢ <;> omega
  let y (t : ℕ) (i : Fin 2) := x ((f i).cell t)
  have hsize : (Finset.univ.image (fun i => (f i).slope)).card ≤ 2 := by
    calc
      _ ≤ (Finset.univ : Finset (Fin 2)).card := Finset.card_image_le
      _ = 2 := by simp
  have htest (w : Fin 2 → Fin 2) :
      Tendsto (frequency (fun t => y t = w)) atTop (𝓝 (((2 : ℝ)^2)⁻¹)) := by
    have H := affine_tuple_uniform_of_grouped_words (A := Fin 2) (by decide : 0 < 2) x
      (by simpa only [JointNormal, prefixList] using hx)
      (fun i => (f i).slope) (fun i => (f i).offset) (fun i => (f i).positive)
      (fun _ _ h => hf (forms_eq_of_coordinates _ _ (congrArg Prod.fst h) (congrArg Prod.snd h))) hsize w
    simpa only [Fintype.card_fin, Nat.cast_ofNat, y, AffineForm.cell] using H
  have H := scalarCesaro_uniform_centered y kernelGroupParity _ htest
    (kernelGroupParity_sum (by decide : 0 < 2))
  have h0 (t : ℕ) : (f 0).cell t = t := by simp [f, rankPairForms, AffineForm.cell]
  have h1 (t : ℕ) : (f 1).cell t = q * t := by
    simp only [f, rankPairForms, ite_eq_right (show (1 : Fin 2) ≠ 0 by decide), AffineForm.cell,
      add_zero, ← Nat.cast_mul, Int.toNat_natCast]
  simpa only [kernelGroupParity, Fin.prod_univ_two, y, h0, h1] using H

/-- Failure of affine rank comparability gives an infinite-order normal
binary source whose selected tape fails a two-slope test. -/
theorem exists_jointAll_not_jointTwo_of_not_comparable {e : ℕ → ℕ}
    (he : StrictMono e) (h : ¬ ComparableRanks e) :
    ∃ x : ℕ → Fin 2, JointAll x ∧ ¬ JointNormal 2 (x ∘ e) := by
  obtain ⟨q, hq, S, _, hS, hd, hav⟩ := exists_rank_matching_of_not_comparable h
  let L := matchedLabel e q S
  let μ := Measure.infinitePi fairLabels
  obtain ⟨F, hF, hFcard⟩ := matchedLabel_finite_fibers he q S
  have haenormal : ∀ᵐ z ∂μ, JointAll (z ∘ L) := by
    apply ae_groupedTape_atOrder fairLabels L (fun _ a => a) F 2 hF hFcard none
    intro k _ f hf _ w
    apply scalarCesaro_eventually_congr (scalarCesaro_const_value (((2 : ℝ)^k)⁻¹))
    filter_upwards [eventually_injective_cells f hf,
      eventually_no_rank_edge_in_affine_queries he q S hav f] with t ht havoid
    have hl : Function.Injective (fun i => L ((f i).cell t)) := by
      intro i j hi
      by_contra! hij
      obtain ⟨u, hu, hx⟩ := matchedLabel_collision he (fun H => hij (ht H)) hi
      rcases hx with hx | hx
      · exact havoid i j u hu hx
      · exact havoid j i u hu hx
    refine (fair_cylinder (fun i => L ((f i).cell t)) hl w).symm.trans ?_
    apply integral_congr_ae
    exact Eventually.of_forall (fun _ => if_congr Iff.rfl rfl rfl)
  let Q (t : ℕ) (i : Fin 2) := if i = 0 then e t else e (q * t)
  let ψ (u : Fin 2 → Fin 2) := kernelGroupParity u
  have hvisit (N n : ℕ) (i : Fin 2) :
      ((Finset.range N).filter (fun t => Q t i = n)).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro t ht t' ht'
    have H := (Finset.mem_filter.mp ht).2.trans (Finset.mem_filter.mp ht').2.symm
    by_cases hi : i = 0
    · exact he.injective (by simpa [Q, hi] using H)
    · have heq : e (q * t) = e (q * t') := by simpa only [Q, ite_eq_right hi] using H
      exact Nat.eq_of_mul_eq_mul_left (show 0 < q by omega) (he.injective heq)
  have hψ (u : Fin 2 → Fin 2) : |ψ u| ≤ 1 := (kernelGroupParity_abs u).le
  have H := ae_centered_tape_query_average fairLabels L (fun _ (a : Fin 2) => a)
    Q ψ 1 zero_le_one hψ F 2 1 hF hFcard hvisit
  obtain ⟨z, hz, hZ⟩ := (haenormal.and H).exists
  refine ⟨z ∘ L, hz, ?_⟩
  intro hnormal
  let Z (t : ℕ) := kernelLetterSign (z (L (e t))) * kernelLetterSign (z (L (e (q * t))))
  let E (t : ℕ) := ∫ z, kernelLetterSign (z (L (e t))) * kernelLetterSign (z (L (e (q * t)))) ∂μ
  have hmean : Tendsto (scalarCesaro Z) atTop (𝓝 0) := jointNormal_pair_sign hnormal hq
  have hdev : Tendsto (scalarCesaro (fun t => Z t - E t)) atTop (𝓝 0) := by
    have h1 : (1 : Fin 2) ≠ 0 := by decide
    change Tendsto (fun N : ℕ => (∑ t ∈ Finset.range N, (Z t - E t)) / (N : ℝ)) atTop (𝓝 0)
    simpa only [Z, E, μ, Q, ψ, kernelGroupParity, Fin.prod_univ_two,
      Fin.zero_eta, ite_true, h1, ite_false] using hZ
  have hlim : Tendsto (scalarCesaro E) atTop (𝓝 0) := by
    have H' := hmean.sub hdev
    rw [sub_zero] at H'
    apply H'.congr
    intro N
    simp only [scalarCesaro, Finset.sum_sub_distrib, sub_div]
    ring
  have hSlim : Tendsto (frequency S) atTop (𝓝 0) := by
    have H' := scalarCesaro_eventually_congr (v := fun t => if S t then 1 else 0) hlim (by
      filter_upwards [eventually_ge_atTop (1 : ℕ)] with t ht
      have hlabel : L (e t) = L (e (q * t)) ↔ S t :=
        matchedLabel_selected_iff he hq hS (t := t) (by omega)
      dsimp only [E, μ]
      rw [fair_pair_product]
      exact if_congr hlabel rfl rfl)
    apply H'.congr
    intro N
    simp only [scalarCesaro, frequency]
    rw [← Finset.sum_filter]
    simp
  exact (ne_of_gt hd) hSlim.limsup_eq

end

end Agafonov.Algthermo.Order
