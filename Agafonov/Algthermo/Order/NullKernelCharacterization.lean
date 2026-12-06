module
public import Agafonov.Algthermo.Order.PeriodicNormality
public import Agafonov.Algthermo.Order.SelectedGroupMoments
public import Agafonov.Algthermo.NullKernelOutput
@[expose] public section

/-!
# The null-kernel characterization of ordinary normal output

Item 7, Lemma X converts a mask-correlated null kernel into an admissible
source whose selected tape fails a consecutive contrast test. Theorem 3
combines this with the short-gap reduction under linear growth.
-/

namespace Agafonov.Algthermo.Order

open Agafonov.Algthermo Agafonov.Kamae1973 MeasureTheory Filter Topology
open scoped BigOperators Classical

noncomputable section

private theorem normal_contrast_mean {b r : ℕ} (hb : 2 ≤ b) (hr : 0 < r)
    (x : ℕ → Fin b) (hx : IsNormal x) (o : ℕ) (d : Fin b → ℝ) (hd : ∑ a, d a = 0) :
    Tendsto (scalarCesaro (fun t => ∏ i : Fin r, d (x (o + t + i.val)))) atTop (𝓝 0) := by
  classical
  let : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
  let y (t : ℕ) (i : Fin r) := x (o + t + i.val)
  have huf (w : Fin r → Fin b) :
      Tendsto (frequency fun t => y t = w) atTop (𝓝 (((b : ℝ)^r)⁻¹)) := by
    have H := affine_tuple_uniform_of_grouped_words (A := Fin r) (h := 1) (by omega : 0 < b) x
      (by simpa only [JointNormal, prefixList] using (oneSlope hb x).mpr hx)
      (fun _ => 1) (fun i => (o : ℤ) + i.val) (fun _ => by decide)
      (fun i j he => by
        have hij : (o : ℤ) + (i.val : ℤ) = (o : ℤ) + (j.val : ℤ) := congrArg Prod.snd he
        apply Fin.ext
        exact_mod_cast (add_left_cancel hij))
      (by
        have hsub : (Finset.univ : Finset (Fin r)).image (fun _ => 1) ⊆ ({1} : Finset ℕ) := by
          intro a ha
          obtain ⟨i, _, he⟩ := Finset.mem_image.mp ha
          exact Finset.mem_singleton.mpr he.symm
        exact (Finset.card_le_card hsub).trans_eq (Finset.card_singleton _)) w
    simpa only [y, Fintype.card_fin, Nat.cast_one, one_mul, ← Int.natCast_add,
      Int.toNat_natCast, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using H
  have hcenter : (∑ w : Fin r → Fin b, ∏ i, d (w i)) = 0 := by
    rw [← Fintype.prod_sum (fun (_i : Fin r) a => d a)]
    exact Finset.prod_eq_zero (Finset.mem_univ (⟨0, hr⟩ : Fin r)) hd
  exact scalarCesaro_uniform_centered y (fun w => ∏ i, d (w i)) _ huf hcenter

private theorem grid_rank_tendsto {e : ℕ → ℕ} (he : StrictMono e) {P : ℕ}
    (hP : 0 < P) (o : ℕ) :
    Tendsto (fun M : ℕ => rangeOneCount e (M * P + o) - rangeOneCount e o) atTop atTop := by
  apply tendsto_atTop.mpr
  intro k
  let U := rangeOneCount e o + k
  filter_upwards [eventually_ge_atTop (e U + 1)] with M hM
  have he' : e U < M * P + o := by
    have hmul := Nat.le_mul_of_pos_right M hP
    omega
  have H := ((selectedRange_arbitrary_cutoff he (M * P + o)).2.1 U).mp he'
  change k ≤ rangeOneCount e (M * P + o) - rangeOneCount e o
  omega

private theorem grid_rank_ratio_bound {e : ℕ → ℕ} (he : StrictMono e)
    (P o M : ℕ) :
    ((rangeOneCount e (M * P + o) - rangeOneCount e o : ℕ) : ℝ) / (M : ℝ) ≤ P + o := by
  by_cases hM : M = 0
  · simp only [hM, Nat.cast_zero, div_zero]
    positivity
  have hpos : (0 : ℝ) < M := by exact_mod_cast (Nat.pos_of_ne_zero hM)
  apply (div_le_iff₀ hpos).mpr
  have H := (selectedRange_arbitrary_cutoff he (M * P + o)).1
  calc
    _ ≤ ((M * P + o : ℕ) : ℝ) := by exact_mod_cast (Nat.sub_le _ _).trans H
    _ ≤ _ := by
      push_cast
      have hp : 1 ≤ (M : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero hM)
      nlinarith [mul_nonneg (show 0 ≤ (o : ℝ) from by positivity) (sub_nonneg.mpr hp)]

/-- Every biased kernel produces an admissible source with nonnormal
selected output over each finite alphabet of size at least two. -/
theorem exists_nonnormal_output_of_biasedKernel {e : ℕ → ℕ} (he : StrictMono e)
    {h : Option ℕ} (hh : ∀ j ∈ h, 0 < j) (H : BiasedKernel e h)
    (b : ℕ) (hb : 2 ≤ b) :
    ∃ x : ℕ → Fin b, AtOrder h x ∧ ¬ IsNormal (x ∘ e) := by
  classical
  obtain ⟨P, a, s, v, u, hP, _, hlen, hv, hV, hhead, hlast, hbias⟩ :=
    biasedKernel_exists_disjoint_core hh H
  let o := a + s
  let S := activeSlots P u
  let hS : S.Nonempty := ⟨_, activeSlots_zero hP hhead⟩
  let r := S.card
  have hr : 0 < r := Finset.card_pos.mpr hS
  let l₀ : Fin b := ⟨0, by omega⟩
  let l₁ : Fin b := ⟨1, by omega⟩
  let : Nonempty (Fin b) := ⟨l₀⟩
  let d := letterContrast l₀ l₁
  have hd : ∑ x, d x = 0 := sum_letterContrast _ _
  have hd' : ∀ x, |d x| ≤ 1 := abs_letterContrast_le _ _
  have hsq : ∑ x, (d x)^2 = 2 :=
    sum_letterContrast_sq l₀ l₁ (fun H' => by
      have := congrArg Fin.val H'
      simp [l₀, l₁] at this)
  let p (m : ℕ) := (activeGroupPMF S hS d hd hd' (v m) (hV m)).toMeasure
  let : ∀ m : ℕ, IsProbabilityMeasure (p m) := fun m => PMF.toMeasure.isProbabilityMeasure _
  let μ := Measure.infinitePi p
  let n₀ := rangeOneCount e o
  let q (t : ℕ) (i : Fin r) := e (n₀ + t + i.val)
  let Z (z : ℕ → Fin P → Fin b) (t : ℕ) :=
    ∏ i, d (periodicTape hP o z (q t i))
  let E (t : ℕ) := ∫ z, Z z t ∂μ
  obtain ⟨F, hF, hFsize⟩ := periodicLabel_finite_fibers hP o
  have hfiber (N addr : ℕ) (i : Fin r) :
      ((Finset.range N).filter fun t => q t i = addr).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro t ht t' ht'
    have heq := he.injective ((Finset.mem_filter.mp ht).2.trans (Finset.mem_filter.mp ht').2.symm)
    change n₀ + t + i.val = n₀ + t' + i.val at heq
    omega
  have hprod (w : Fin r → Fin b) : |∏ i, d (w i)| ≤ 1 := by
    rw [Finset.abs_prod]
    exact Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) (fun _ _ => hd' _)
  have hconcentration : ∀ᵐ z ∂μ,
      Tendsto (scalarCesaro (fun t => Z z t - E t)) atTop (𝓝 0) :=
    ae_centered_tape_query_average p (periodicLabel P o)
      (fun t (w : Fin P → Fin b) => w (periodicSlot hP o t)) q
      (fun w => ∏ i, d (w i)) 1 zero_le_one hprod F (P + o) 1 hF hFsize hfiber
  have hnormal := ae_periodicTape_atOrder hP o S hS d hd hd' v hv hV
  obtain ⟨z, hz, hZ⟩ := (hnormal.and hconcentration).exists
  refine ⟨periodicTape hP o z, hz, ?_⟩
  intro hout
  have hZnormal : Tendsto (scalarCesaro (Z z)) atTop (𝓝 0) :=
    normal_contrast_mean hb hr _ hout n₀ d hd
  have hEmean : Tendsto (scalarCesaro E) atTop (𝓝 0) := by
    have hE := hZnormal.sub hZ
    rw [sub_zero] at hE
    apply hE.congr
    intro N
    simp only [scalarCesaro, Finset.sum_sub_distrib, sub_div]
    ring
  let M (n : ℕ) := rangeOneCount e (n * P + o) - n₀
  let c := ((2 : ℝ) / b)^r
  have hbR : (0 : ℝ) < b := by exact_mod_cast (show 0 < b by omega)
  have hc : 0 < c := pow_pos (div_pos (by norm_num) hbR) r
  have hcut := grid_rank_tendsto he hP o
  have hsum (n : ℕ) :
      (∑ t ∈ Finset.range (M n), E t) =
        c * ∑ j ∈ Finset.range n, if rangeMaskMatches e (j * P + o) u then v j else 0 := by
    have hE (t : ℕ) :
        E t = c * (let h := periodicLabel P o (e (n₀ + t))
          if e (n₀ + t) = h * P + o ∧ rangeMaskMatches e (h * P + o) u then v h else 0) := by
      have ht : o ≤ e (n₀ + t) := by
        by_contra! h
        have hh := ((selectedRange_arbitrary_cutoff he o).2.1 _).mp h
        change n₀ + t < n₀ at hh
        omega
      have HE := selected_periodic_contrast_mean he hP o u hlen hhead hlast d hd hd' v hV _ ht
      dsimp only at HE
      rw [hsq] at HE
      exact HE
    simp_rw [hE]
    rw [← Finset.mul_sum, selected_grid_bias_sum he hP o u hhead]
  have hA : Tendsto (fun n : ℕ => scalarCesaro E (M n)) atTop (𝓝 0) := hEmean.comp hcut
  have hweighted :
      Tendsto (fun n : ℕ => scalarCesaro E (M n) * ((M n : ℝ) / (n : ℝ))) atTop (𝓝 0) := by
    let U (n : ℕ) := |scalarCesaro E (M n)| * ((P : ℝ) + o)
    have hU : Tendsto U atTop (𝓝 0) := by
      simpa only [U, abs_zero, zero_mul] using hA.abs.mul_const ((P : ℝ) + o)
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using hU.neg) hU
    · apply Eventually.of_forall
      intro n
      have H : |scalarCesaro E (M n) * ((M n : ℝ) / (n : ℝ))| ≤ U n := by
        rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (M n : ℝ) / (n : ℝ))]
        exact mul_le_mul_of_nonneg_left (grid_rank_ratio_bound he P o n) (abs_nonneg _)
      exact (abs_le.mp H).1
    · apply Eventually.of_forall
      intro n
      have H : |scalarCesaro E (M n) * ((M n : ℝ) / (n : ℝ))| ≤ U n := by
        rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (M n : ℝ) / (n : ℝ))]
        exact mul_le_mul_of_nonneg_left (grid_rank_ratio_bound he P o n) (abs_nonneg _)
      exact (abs_le.mp H).2
  apply hbias
  have hlimit := hweighted.const_mul c⁻¹
  rw [mul_zero] at hlimit
  apply hlimit.congr'
  filter_upwards [hcut.eventually (eventually_ge_atTop (1 : ℕ)),
    eventually_ge_atTop (1 : ℕ)] with n hn hN
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have hne : (M n : ℝ) ≠ 0 := by
    exact_mod_cast (show M n ≠ 0 by change 1 ≤ M n at hn; omega)
  rw [scalarCesaro, hsum]
  change c⁻¹ * ((c * _) / (M n : ℝ) * ((M n : ℝ) / (n : ℝ))) = _
  unfold scalarCesaro
  simp only [o, Nat.add_assoc]
  field_simp [hc.ne', hne, hnR]

end

end Agafonov.Algthermo.Order

namespace Agafonov.Algthermo

/-- Linear-growth selection preserves one-slope normality exactly when
its mask has no biased kernel of the source order. -/
theorem NullKernelSelection_holds : NullKernelSelectionStatement := by
  intro e he hlinear h hh
  constructor
  · intro H hbias
    obtain ⟨x, hx, hbad⟩ :=
      Agafonov.Algthermo.Order.exists_nonnormal_output_of_biasedKernel he hh hbias 2 (by decide)
    exact hbad ((oneSlope (by decide) (x ∘ e)).mp (H 2 (by decide) x hx))
  · exact preservesOrder_of_notBiasedKernel e he hlinear h

end Agafonov.Algthermo
