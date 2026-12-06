module
public import Agafonov.Algthermo.Order.AffineGroupBiasSum
public import Agafonov.Algthermo.Order.AffineGroupCylinderMeans
public import Agafonov.Algthermo.Order.AffineGroupOutputMeans
public import Agafonov.Algthermo.Order.CommonSlopeKernel
public import Agafonov.Algthermo.Order.MultiplicativeMoments
@[expose] public section

/-!
# A finite-order obstruction from a non-deterministic affine chart

For item 7, Theorem P, a non-CD chart puts a common-slope null kernel
on the label sequence. Sampling the disjoint words gives jointly normal
input at the permitted slope budget and a biased selected dilation test.
-/

namespace Agafonov.Algthermo.Order

open Agafonov.Algthermo Agafonov.Kamae1973 MeasureTheory Filter Topology
open scoped BigOperators Classical

noncomputable section

private theorem sign_abs_le (a : Fin 2) : |kernelLetterSign a| ≤ 1 := by
  unfold kernelLetterSign
  split_ifs <;> norm_num

private theorem sign_sum_zero : ∑ a : Fin 2, kernelLetterSign a = 0 := by
  simpa only [pow_one] using letterSign_odd_power_sum (n := 1) (by decide)

private theorem sign_sq_sum : ∑ a : Fin 2, (kernelLetterSign a)^2 = 2 := by
  rw [Fin.sum_univ_two]
  norm_num [kernelLetterSign]

private theorem selected_dilation_contrast_null {r : ℕ} (hr : 0 < r)
    (q : Fin r → ℕ) (hq : ∀ i, 0 < q i) (hm : StrictMono q)
    (x : ℕ → Fin 2) (hx : JointNormal r x) :
    Tendsto (scalarCesaro (fun t => ∏ i, kernelLetterSign (x (q i*t)))) atTop (𝓝 0) := by
  let I : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
  let := I
  let y (n : ℕ) (i : Fin r) := x (q i*n)
  have H (w : Fin r → Fin 2) :
      Tendsto (frequency (fun t => y t = w)) atTop (𝓝 (((2 : ℝ)^r)⁻¹)) := by
    have hcount : (Finset.univ.image q).card ≤ r := Finset.card_image_le.trans (by simp)
    have hpair : Function.Injective (fun i => (q i, (0 : ℤ))) :=
      fun i j h => hm.injective (congrArg Prod.fst h)
    have hcell (i : Fin r) (t : ℕ) : ((q i : ℤ) * (t : ℤ) + 0).toNat = q i * t := by
      rw [add_zero, ← Nat.cast_mul, Int.toNat_natCast]
    simpa only [y, hcell, Fintype.card_fin, Nat.cast_ofNat] using
      affine_tuple_uniform_of_grouped_words (A := Fin r) (h := r)
      (by decide : 0 < 2) x
      (by simpa only [JointNormal, prefixList] using hx) q (fun _ => 0) hq hpair hcount w
  have hcenter : (∑ w : Fin r → Fin 2, ∏ i, kernelLetterSign (w i)) = 0 := by
    rw [← Fintype.prod_sum (fun (_ : Fin r) a => kernelLetterSign a)]
    exact Finset.prod_eq_zero (Finset.mem_univ (⟨0, hr⟩ : Fin r)) sign_sum_zero
  exact scalarCesaro_uniform_centered y (fun w => ∏ i, kernelLetterSign (w i)) _ H hcenter

/-- One effective non-CD chart with disjoint groups and the required
slope budget suffices to violate finite-order preservation. -/
theorem exists_affineGroup_obstruction {e : ℕ → ℕ} (he : StrictMono e)
    {r D h : ℕ} (hr : 0 < r) (hD : 0 < D) (p : RankPatch r)
    (hg : Function.Injective (fun a : ℕ × Fin r => (p.queries a.2).cell a.1))
    (hord : ∀ n, StrictMono (fun i => (p.queries i).cell n))
    (q : Fin r → ℕ) (hq : ∀ i, 0 < q i) (hmon : StrictMono q)
    (h₀ : q ⟨0, hr⟩ = 1) (hanchor : ∀ n, (p.queries ⟨0, hr⟩).cell n = D*n+p.residue)
    (hbudget : AffineGroupSlopeBudget p.queries h)
    (hCD : ¬ IsCompletelyDeterministic (fun n => decide (p.effective D e (dilationForms q hq) n))) :
    ∃ x : ℕ → Fin 2, JointNormal h x ∧ ¬ JointNormal r (x ∘ e) := by
  classical
  let y (n : ℕ) := decide (p.effective D e (dilationForms q hq) n)
  obtain ⟨v, hv, hV, N, hN, c, hc, hBias⟩ := exists_commonSlopeKernel_of_nonCD y hCD
  let L (t : ℕ) := (affineGroupAddress hr p.queries t).1
  let u (t : ℕ) (a : Fin r → Fin 2) : Fin 2 := a (affineGroupAddress hr p.queries t).2
  let pμ := affineGroupLaw hr kernelLetterSign sign_sum_zero sign_abs_le v hV
  let μ := Measure.infinitePi pμ
  let X := affineGroupTape (b := 2) hr p.queries
  obtain ⟨F, hF, hsize⟩ := affineGroupLabel_finite_fibers hr p.queries
  have hNorm : ∀ᵐ z ∂μ, JointNormal h (X z) := by
    apply ae_groupedTape_atOrder pμ L u F r hF hsize (some h)
    intro k hk f hf hs w
    exact affineGroupCylinderMean_uniform hr p.queries hg hbudget kernelLetterSign sign_sum_zero
      sign_abs_le v hv hV f hf (hs h (by simp)) w
  let Z (z : (ℕ ⊕ ℕ) → Fin r → Fin 2) (t : ℕ) := ∏ i, kernelLetterSign (X z (e (q i*t)))
  let E (t : ℕ) := ∫ z, Z z t ∂μ
  have hbound (w : Fin r → Fin 2) : |∏ i, kernelLetterSign (w i)| ≤ 1 := by
    rw [Finset.abs_prod]
    exact Finset.prod_le_one₀ (fun i _ => abs_nonneg _) (fun i _ => sign_abs_le _)
  have hCon : ∀ᵐ z ∂μ, Tendsto (scalarCesaro (fun t => Z z t - E t)) atTop (𝓝 0) := by
    apply ae_centered_tape_query_average pμ L u (fun t i => e (q i*t))
      (fun w => ∏ i, kernelLetterSign (w i)) 1 zero_le_one hbound F r 1 hF hsize
    intro N a i
    apply Finset.card_le_one.mpr
    intro t ht s hs
    have H := ((Finset.mem_filter.mp ht).2).trans (Finset.mem_filter.mp hs).2.symm
    exact Nat.eq_of_mul_eq_mul_left (hq i) (he.injective H)
  obtain ⟨z, hz, hZ⟩ := (hNorm.and hCon).exists
  refine ⟨X z, hz, ?_⟩
  intro hnormal
  have hlim := (selected_dilation_contrast_null hr q hq hmon _ hnormal).sub hZ
  rw [sub_zero] at hlim
  have heLim : Tendsto (scalarCesaro E) atTop (𝓝 0) := by
    apply hlim.congr
    intro n
    simp only [scalarCesaro, Z, Function.comp_apply, Finset.sum_sub_distrib, sub_div]
    ring
  let nAt (t : ℕ) := (e t - p.residue) / D
  let E' (t : ℕ) := if e t = D*nAt t+p.residue ∧ p.effective D e (dilationForms q hq) (nAt t)
      then v (nAt t) else 0
  have hE' : Tendsto (scalarCesaro E') atTop (𝓝 0) := by
    apply scalarCesaro_eventually_congr heLim
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with t ht
    have H := affineGroup_selected_contrast he hr hD p hg hord q hq hmon h₀ hanchor
      kernelLetterSign sign_sum_zero sign_abs_le v hV t (by omega)
    simpa only [sign_sq_sum, Nat.cast_ofNat, div_self (by norm_num : (2 : ℝ) ≠ 0), one_pow,
      one_mul, E, E', nAt, Z, X, pμ, μ] using H
  let M (k : ℕ) := rangeOneCount e (D*k+p.residue)
  have hM : Tendsto M atTop atTop := (rangeOneCount_tendsto_atTop e he).comp
    ((show StrictMono (fun k : ℕ => D*k+p.residue) from fun _ _ h =>
      Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_left h hD) _).tendsto_atTop)
  have hMR : ∀ᶠ k : ℕ in atTop, (M k : ℝ) / k ≤ (D : ℝ) + p.residue := by
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with k hk
    apply (div_le_iff₀ (by exact_mod_cast (show 0 < k by omega))).mpr
    have hK : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have hbound : (M k : ℝ) ≤ D * (k : ℝ) + p.residue := by
      exact_mod_cast rangeOneCount_le e (D*k+p.residue)
    nlinarith [mul_nonneg (show 0 ≤ (p.residue : ℝ) by positivity) (sub_nonneg.mpr hK)]
  have H := vanishing_average_at_bounded_cutoff hM _ hMR hE'
  have hzero : Tendsto (scalarCesaro (fun n => if y n then v n else 0)) atTop (𝓝 0) := by
    apply H.congr
    intro k
    unfold scalarCesaro
    congr 1
    simpa only [y, decide_eq_true_eq, E', nAt, M] using affineGroup_bias_sum he hD p (dilationForms q hq) v k
  exact hc.ne' (tendsto_nhds_unique hBias (hzero.comp hN.tendsto_atTop))

end

end Agafonov.Algthermo.Order
