module
public import Agafonov.Algthermo.StorageGibbs.EmissionMass
public import Agafonov.Algthermo.StorageGibbs.SuppressionEnergy
@[expose] public section

/-!
# Generic suppression of substochastic presentations

Exponentially small substochastic weight on asymptotically full cylinder
sets implies pointwise exponential suppression in *Gibbs-generic
likelihood ratios*, §2.
-/

namespace Agafonov.Algthermo.StorageGibbs

open Algthermo Filter MeasureTheory Topology
open scoped BigOperators

noncomputable section

private theorem weighted_log_ratio_le {ι : Type*} [Fintype ι] (p s t : ι → ℝ)
    (hp : ∀ i, 0 < p i) (hs : ∀ i, 0 < s i) (hp1 : ∑ i, p i = 1)
    {C : ℝ} (hC : 0 < C) (ht : (∑ i, s i * Real.exp (t i)) ≤ C) :
    (∑ i, p i * (Real.log (s i / p i) + t i)) ≤ Real.log C := by
  have hpoint (i : ι) :
      p i * (Real.log (s i / p i) + t i) ≤
        p i * Real.log C + s i * Real.exp (t i) / C - p i := by
    have h := Real.log_le_sub_one_of_pos
      (div_pos (mul_pos (hs i) (Real.exp_pos (t i))) (mul_pos (hp i) hC))
    rw [Real.log_div (mul_pos (hs i) (Real.exp_pos (t i))).ne' (mul_pos (hp i) hC).ne',
      Real.log_mul (hs i).ne' (Real.exp_ne_zero _), Real.log_exp,
      Real.log_mul (hp i).ne' hC.ne'] at h
    have hmul := mul_le_mul_of_nonneg_left h (hp i).le
    have heq : p i * (s i * Real.exp (t i) / (p i * C)) =
        s i * Real.exp (t i) / C := by
      field_simp [(hp i).ne', hC.ne']
    simp only [mul_sub, heq, mul_one] at hmul
    rw [Real.log_div (hs i).ne' (hp i).ne']
    linarith only [hmul]
  have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hpoint i)
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul,
    ← Finset.sum_div, hp1, one_mul] at h
  have hnormalized : (∑ i, s i * Real.exp (t i)) / C ≤ 1 :=
    (div_le_iff₀ hC).mpr (by simpa only [one_mul] using ht)
  linarith only [h, hnormalized]

private def flooredMass {b : ℕ} (T : List (Fin b) → ℝ) (ρ : ℝ) (w : List (Fin b)) : ℝ :=
  max (T w) (ρ ^ w.length)

private theorem flooredMass_append {b : ℕ} (T : List (Fin b) → ℝ)
    {ρ : ℝ} (hρ : 0 < ρ) (hT : ∀ w, 0 ≤ T w) (hsub : ∀ u v, T (u ++ v) ≤ T u * T v)
    (u v : List (Fin b)) :
    flooredMass T ρ (u ++ v) ≤ flooredMass T ρ u * flooredMass T ρ v := by
  unfold flooredMass
  rw [List.length_append, pow_add]
  exact max_le
    ((hsub u v).trans (mul_le_mul (le_max_left _ _) (le_max_left _ _) (hT _)
      ((hT _).trans (le_max_left _ _))))
    (mul_le_mul (le_max_right _ _) (le_max_right _ _) (pow_nonneg hρ.le _)
      ((hT _).trans (le_max_left _ _)))

private theorem floor_sum {b : ℕ} (hb : 0 < b) (c : ℝ) (k : ℕ) :
    (∑ _ : Fin k → Fin b, (Real.exp (-c) / b) ^ k) = Real.exp (-c * k) := by
  have hbR : (b : ℝ) ≠ 0 := by exact_mod_cast hb.ne'
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_pow, div_pow]
  rw [← mul_div_assoc, mul_div_cancel_left₀ _ (pow_ne_zero _ hbR), mul_comm (-c), Real.exp_nat_mul]

private theorem flooredMass_tilt_le {b d : ℕ} (hb : 0 < b)
    (M : Fin b → Matrix (Fin d) (Fin d) ℝ) (hM : ∀ a i j, 0 ≤ M a i j)
    (hrow : ∀ i, (∑ a, ∑ j, M a i j) ≤ 1)
    {k : ℕ} (E : Finset (Fin k → Fin b)) {A c : ℝ} (hc : 0 < c)
    (hE : (∑ w ∈ E, totalEmission M (List.ofFn w)) ≤ A * Real.exp (-c * k)) :
    let S := flooredMass (totalEmission M) (Real.exp (-c) / b)
    (∑ w : Fin k → Fin b,
      S (List.ofFn w) * Real.exp (if w ∈ E then c * k else 0)) ≤ A + d + 2 := by
  classical
  let ρ : ℝ := Real.exp (-c) / b
  let S := flooredMass (totalEmission M) ρ
  have hρ : 0 < ρ := div_pos (Real.exp_pos _) (by exact_mod_cast hb)
  have hs (w : Fin k → Fin b) : 0 ≤ S (List.ofFn w) :=
    (totalEmission_nonneg M hM _).trans (le_max_left _ _)
  have hsle (w : Fin k → Fin b) :
      S (List.ofFn w) ≤ totalEmission M (List.ofFn w) + ρ ^ k := by
    simp only [S, flooredMass, List.length_ofFn]
    exact max_le (le_add_of_nonneg_right (pow_nonneg hρ.le _))
      (le_add_of_nonneg_left (totalEmission_nonneg M hM _))
  have hfloor : (∑ _ : Fin k → Fin b, ρ ^ k) = Real.exp (-c * k) := floor_sum hb c k
  have hsel : (∑ w ∈ E, S (List.ofFn w)) ≤ (A + 1) * Real.exp (-c * k) := by
    have h := Finset.sum_le_sum (s := E) (fun w _ => hsle w)
    rw [Finset.sum_add_distrib] at h
    have hf : (∑ _ ∈ E, ρ ^ k) ≤ Real.exp (-c * k) := by
      rw [← hfloor]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ E)
        (fun _ _ _ => pow_nonneg hρ.le _)
    linarith only [h, hf, hE]
  have hall : (∑ w : Fin k → Fin b, S (List.ofFn w)) ≤ d + 1 := by
    have h := Finset.sum_le_sum (s := Finset.univ) (fun w _ => hsle w)
    rw [Finset.sum_add_distrib, hfloor] at h
    have he : Real.exp (-c * k) ≤ 1 := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc.le) (Nat.cast_nonneg _))
    linarith only [h, he, totalEmission_sum_le M hM hrow k]
  have leTilt (w : Fin k → Fin b) :
      S (List.ofFn w) * Real.exp (if w ∈ E then c * k else 0) ≤
        (if w ∈ E then S (List.ofFn w) * Real.exp (c * k) else 0) + S (List.ofFn w) := by
    by_cases h : w ∈ E
    · simpa only [ite_eq_left h] using le_add_of_nonneg_right (a := S (List.ofFn w) * Real.exp (c * k)) (hs w)
    · simp [h]
  have hTilt := Finset.sum_le_sum (s := Finset.univ) (fun w _ => leTilt w)
  rw [Finset.sum_add_distrib, ← Finset.sum_filter] at hTilt
  have hfilter : (Finset.univ.filter fun w => w ∈ E) = E := by ext w; simp
  rw [hfilter, ← Finset.sum_mul] at hTilt
  have hExp : Real.exp (-c * k) * Real.exp (c * k) = 1 := by
    rw [← Real.exp_add, show -c * (k : ℝ) + c * k = 0 by ring, Real.exp_zero]
  have hprod := mul_le_mul_of_nonneg_right hsel (Real.exp_pos (c * k)).le
  rw [mul_assoc, hExp, mul_one] at hprod
  change (∑ w : Fin k → Fin b, S (List.ofFn w) *
    Real.exp (if w ∈ E then c * k else 0)) ≤ A + d + 2
  linarith only [hTilt, hprod, hall]

private theorem genericSuppression : GenericSuppressionStatement := by
  classical
  intro b d hb _ μ hG M hM hrow E A c hA hc htyp hrare x hx
  obtain ⟨hμ, _, φ, p, _, _, K, _, _, _, hK, _, hGibbs⟩ := hG
  let : IsProbabilityMeasure μ := hμ
  obtain ⟨hP, hprod⟩ := gibbsCylinderProduct b hb μ hμ φ p K hK hGibbs
  let P := cylinderProbability μ
  let D := K ^ 3
  let ρ : ℝ := Real.exp (-c) / b
  let S := flooredMass (totalEmission M) ρ
  let U := suppressionEnergy S P D
  have hb' : 0 < b := by omega
  have hρ : 0 < ρ := div_pos (Real.exp_pos _) (by exact_mod_cast hb')
  have hD : 1 ≤ D := one_le_pow₀ hK
  have hP1 (w : List (Fin b)) : P w ≤ 1 := by
    have hmeasure : μ {x | prefixList x w.length = w} ≤ 1 := by
      simpa only [measure_univ] using
        (measure_mono (Set.subset_univ {x | prefixList x w.length = w}) :
          μ {x | prefixList x w.length = w} ≤ μ Set.univ)
    simpa only [P, cylinderProbability, ENNReal.toReal_one] using
      ENNReal.toReal_mono ENNReal.one_ne_top hmeasure
  have hU : IsWordEnergy U := isWordEnergy_suppressionEnergy S P hD hρ
    (fun _ => le_max_right _ _) hP hP1
    (flooredMass_append (totalEmission M) hρ (totalEmission_nonneg M hM)
      (totalEmission_append_le M hM)) (fun u v => (hprod u v).1)
  let C : ℝ := A + d + 2
  have hC : 0 < C := by dsimp [C]; positivity
  obtain ⟨m, hm⟩ := exists_nat_ge ((Real.log C + Real.log D) / (c / 4))
  have htyp' : ∀ᶠ k : ℕ in atTop,
      (1 : ℝ) / 2 < ∑ w ∈ E k, P (List.ofFn w) :=
    htyp.eventually (lt_mem_nhds (by norm_num))
  obtain ⟨k, hk, hgood⟩ := ((eventually_ge_atTop (max m 1)).and htyp').exists
  have hkpos : 0 < k := by omega
  have hmR : (m : ℝ) ≤ k := by exact_mod_cast (le_max_left m 1).trans hk
  have hlarge := (div_le_iff₀ (show 0 < c / 4 by positivity)).mp (hm.trans hmR)
  let pW (w : Fin k → Fin b) := P (List.ofFn w)
  let t (w : Fin k → Fin b) : ℝ := if w ∈ E k then c * k else 0
  have hs (w : List (Fin b)) : 0 < S w :=
    (pow_pos hρ _).trans_le (le_max_right _ _)
  have hp1 : ∑ w, pW w = 1 := cylinderProbability_sum_of_generic hx k
  have hmean0 := weighted_log_ratio_le pW (fun w => S (List.ofFn w)) t
    (fun w => hP (List.ofFn w)) (fun w => hs (List.ofFn w)) hp1 hC
    (flooredMass_tilt_le hb' M hM hrow (E k) hc (hrare k hkpos))
  have htSum : (∑ w, pW w * t w) = (∑ w ∈ E k, pW w) * (c * k) := by
    rw [Finset.sum_mul]
    have hfilter : (Finset.univ.filter fun w => w ∈ E k) = E k := by ext w; simp
    conv_rhs => rw [← hfilter, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro w _
    by_cases hw : w ∈ E k <;> simp [t, hw]
  have huSum : (∑ w, pW w * U (List.ofFn w)) =
      (∑ w, pW w * Real.log (S (List.ofFn w) / pW w)) + Real.log D := by
    have hne (w : Fin k → Fin b) : List.ofFn w ≠ [] := by
      intro h
      exact hkpos.ne' (by simpa using congrArg List.length h)
    simp only [U, suppressionEnergy, hne, ↓reduceIte, mul_add, Finset.sum_add_distrib]
    rw [← Finset.sum_mul, hp1, one_mul]
  change (∑ w, pW w * (Real.log (S (List.ofFn w) / pW w) + t w)) ≤
    Real.log C at hmean0
  simp_rw [mul_add] at hmean0
  rw [Finset.sum_add_distrib, htSum] at hmean0
  have hck : 0 ≤ c * (k : ℝ) := mul_nonneg hc.le (Nat.cast_nonneg _)
  have hgoodTerm := mul_le_mul_of_nonneg_right (le_of_lt hgood) hck
  have hmean : (∑ w, pW w * U (List.ofFn w)) ≤ -c * k / 4 := by
    rw [huSum]
    linarith only [hmean0, hgoodTerm, hlarge]
  filter_upwards [prefixEnergy_eventually_le hx U hU hkpos hc hmean,
    eventually_ge_atTop (1 : ℕ)] with n hEnergy hn
  let w := prefixList x n
  have hne : w ≠ [] := by
    intro h
    have hn0 : n = 0 := by simpa [w] using congrArg List.length h
    omega
  change U w ≤ -c * n / 8 at hEnergy
  simp only [U, suppressionEnergy, hne, ↓reduceIte] at hEnergy
  have hlog : Real.log (S w / P w) ≤ -c * n / 8 :=
    le_trans (le_add_of_nonneg_right (Real.log_nonneg hD)) hEnergy
  have hRat := Real.exp_le_exp.mpr hlog
  rw [Real.exp_log (div_pos (hs w) (hP w))] at hRat
  exact (le_max_left _ _ : totalEmission M w ≤ S w).trans ((div_le_iff₀ (hP w)).mp hRat)

end

end Agafonov.Algthermo.StorageGibbs

namespace Agafonov.Algthermo

/-- Exponential suppression along every Gibbs-generic tape. -/
theorem genericSuppression_holds : GenericSuppressionStatement :=
  Algthermo.StorageGibbs.genericSuppression

end Agafonov.Algthermo
