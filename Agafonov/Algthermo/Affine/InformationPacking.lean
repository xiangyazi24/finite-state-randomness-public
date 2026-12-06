module
public import Agafonov.Algthermo.VectorInformation
public import Agafonov.Kamae1973.FiniteEntropy
public import Agafonov.ADSDRelativePinsker
@[expose] public section

/-!
# Information packing for affine tests

The finite inequality in KR §6.2 charges the information in each source window to
its master coordinates. The same inequality in each conditional law gives the
weighted bound used for activity phases and for the clock argument in KR §2.
All information and entropy here use natural logarithms.
-/

namespace Agafonov.Algthermo.Affine

open Agafonov.Algthermo
open scoped BigOperators

private theorem entropy_eq_logarithmic {A : Type*} [Fintype A] (p : A → ℝ) :
    finiteLawEntropy p = logarithmic_entropy p := by
  rw [logarithmic_entropy_eq_sum]
  rfl

private theorem fst_eq_projected {A B : Type*} [Fintype A] [Fintype B]
    (p : A × B → ℝ) : finiteFstMarginal p = projected_law p Prod.fst :=
  (funext (projected_law_fst p)).symm

private theorem snd_eq_projected {A B : Type*} [Fintype A] [Fintype B]
    (p : A × B → ℝ) : finiteSndMarginal p = projected_law p Prod.snd := by
  classical
  funext b
  unfold finiteSndMarginal projected_law
  rw [Fintype.sum_prod_type]
  simp

private theorem information_eq_logarithmic {A B : Type*} [Fintype A] [Fintype B]
    (p : A × B → ℝ) : finiteMutualInformation p =
    logarithmic_entropy (projected_law p Prod.fst) +
      logarithmic_entropy (projected_law p Prod.snd) - logarithmic_entropy p := by
  simp only [finiteMutualInformation, fst_eq_projected, snd_eq_projected, entropy_eq_logarithmic]

private theorem logarithmic_entropy_of_uniform {A : Type*} [Fintype A] [Nonempty A]
    (p : A → ℝ) (hp : ∀ a, p a = 1 / (Fintype.card A : ℝ)) :
    logarithmic_entropy p = Real.log (Fintype.card A : ℝ) := by
  have hcard : (Fintype.card A : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp only [logarithmic_entropy, hp, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    ← mul_assoc, mul_one_div, div_self hcard, one_mul, Real.log_div one_ne_zero hcard,
    Real.log_one, zero_sub, neg_neg]

private theorem uniform_coordinate_projection
    {A Y : Type*} [Fintype A] [Nonempty A] [Fintype Y] {m s : ℕ}
    (p : (Fin m → A) × Y → ℝ)
    (hu : ∀ w, projected_law p Prod.fst w = 1 / (Fintype.card A : ℝ) ^ m)
    (f : Fin s → Fin m) (hf : Function.Injective f) (v : Fin s → A) :
    projected_law p (fun z => z.1 ∘ f) v = 1 / (Fintype.card A : ℝ) ^ s := by
  classical
  rw [← show projected_law (projected_law p Prod.fst) (fun x => x ∘ f) =
      projected_law p (fun z => z.1 ∘ f) from projected_law_comp p _ _]
  have h := uniform_projection f hf v
  rw [Fintype.card_fin, Fintype.card_fin] at h
  calc
    _ = ∑ w : Fin m → A, if w ∘ f = v then 1 / (Fintype.card A : ℝ) ^ m else 0 := by
      unfold projected_law
      apply Finset.sum_congr rfl
      intro w _
      by_cases hw : w ∘ f = v
      · simpa only [hw, ite_true, projected_law] using hu w
      · simp only [hw, ite_false]
    _ = _ := h

private theorem uniform_entropy_additive
    {A Y : Type*} [Fintype A] [Nonempty A] [Fintype Y] {m s : ℕ}
    (p : (Fin m → A) × Y → ℝ)
    (hu : ∀ w, projected_law p Prod.fst w = 1 / (Fintype.card A : ℝ) ^ m)
    (f : Fin s → Fin m) (hf : Function.Injective f) :
    (∑ i : Fin s, logarithmic_entropy (projected_law p (fun z => z.1 (f i)))) =
      logarithmic_entropy (projected_law p (fun z => z.1 ∘ f)) := by
  classical
  have hsingle (i : Fin m) (a : A) :
      projected_law p (fun z => z.1 i) a = 1 / (Fintype.card A : ℝ) := by
    let g : Fin 1 → Fin m := fun _ => i
    have hg : Function.Injective g := fun _ _ _ => Subsingleton.elim _ _
    have H := uniform_coordinate_projection p hu g hg (fun _ => a)
    have key (x : Fin m → A) : x ∘ g = (fun _ : Fin 1 => a) ↔ x i = a := by
      constructor
      · intro h
        exact congrFun h 0
      · intro h
        exact funext (fun _ => h)
    simpa only [projected_law, key, pow_one] using H
  have hword (w : Fin s → A) :
      projected_law p (fun z => z.1 ∘ f) w = 1 / (Fintype.card (Fin s → A) : ℝ) := by
    rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
    exact uniform_coordinate_projection p hu f hf w
  rw [logarithmic_entropy_of_uniform _ hword, Fintype.card_fun, Fintype.card_fin,
    Nat.cast_pow, Real.log_pow]
  simp only [logarithmic_entropy_of_uniform _ (hsingle _), Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, Fintype.card_fin]

private theorem ordered_information_le_charge
    {A Y : Type*} [Fintype A] [Nonempty A] [Fintype Y] {m s : ℕ}
    (p : (Fin m → A) × Y → ℝ) (hp : ∀ z, 0 ≤ p z)
    (hu : ∀ w, projected_law p Prod.fst w = 1 / (Fintype.card A : ℝ) ^ m)
    (f : Fin s → Fin m) (hf : Function.Injective f) (charge : Fin m → ℝ)
    (hc : ∀ i, charge i = logarithmic_entropy (projected_law p (fun z => z.1 i)) +
      conditional_log_score
        (projected_law p (fun z => ((z.2, initial_coordinates i.isLt.le z.1), z.1 i)))) :
    finiteMutualInformation (projected_law p (fun z => ((fun i => z.1 (f i)), z.2))) ≤
      ∑ a ∈ Finset.univ.image f, charge a := by
  classical
  obtain ⟨h, e, he⟩ := injected_window_order f hf
  let S := Finset.univ.image f
  let g := S.orderEmbOfFin h
  let E : (Fin s → A) ≃ (Fin s → A) :=
    ⟨fun w i => w (e i), fun w i => w (e.symm i),
      fun w => funext (fun i => congrArg w (e.apply_symm_apply i)),
      fun w => funext (fun i => congrArg w (e.symm_apply_apply i))⟩
  have hsort := vector_pair_information_projection_left_equiv p
    (fun z : (Fin m → A) × Y => ((fun i => z.1 (f i)), z.2)) E
  have hfun : (fun z : (Fin m → A) × Y => (E (fun i => z.1 (f i)), z.2)) =
      (fun z => ((fun i => z.1 (g i)), z.2)) := by
    funext z
    exact Prod.ext (funext (fun i => congrArg z.1 (he i).symm)) rfl
  have hsort' :
      finiteMutualInformation (projected_law p (fun z => (E (fun i => z.1 (f i)), z.2))) =
        finiteMutualInformation (projected_law p (fun z => ((fun i => z.1 (f i)), z.2))) := by
    simp only [information_eq_logarithmic]
    exact hsort
  rw [hfun] at hsort'
  rw [← hsort', information_eq_logarithmic]
  calc
    _ ≤ ∑ i : Fin s, charge (g i) := by
      simpa only [hc] using ordered_subset_information_charge p hp g g.strictMono
        (uniform_entropy_additive p hu g g.injective)
    _ = ∑ a : S, charge a :=
      Fintype.sum_equiv (S.orderIsoOfFin h).toEquiv _ _ (fun _ => rfl)
    _ = ∑ a ∈ S, charge a := by
      rw [← Finset.sum_attach S]
      rfl

private theorem coordinate_charge_sum_le {J : Type*} [Fintype J] {m K : ℕ}
    (S : J → Finset (Fin m)) (charge : Fin m → ℝ) (hn : ∀ a, 0 ≤ charge a)
    (hoverlap : ∀ a, (Finset.univ.filter fun j => a ∈ S j).card ≤ K) :
    (∑ j, ∑ a ∈ S j, charge a) ≤ (K : ℝ) * ∑ a, charge a := by
  classical
  calc
    (∑ j, ∑ a ∈ S j, charge a) = ∑ j, ∑ a, if a ∈ S j then charge a else 0 := by
      apply Finset.sum_congr rfl
      intro j _
      rw [← Finset.sum_filter]
      congr
      ext a
      simp
    _ = ∑ a, ∑ j, if a ∈ S j then charge a else 0 := Finset.sum_comm
    _ = ∑ a, ((Finset.univ.filter fun j => a ∈ S j).card : ℝ) * charge a := by
      simp only [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ a, (K : ℝ) * charge a :=
      Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hoverlap a)) (hn a)
    _ = _ := (Finset.mul_sum _ _ _).symm

/-- Summed mutual information of injective windows in a uniform master word is
bounded by the overlap multiplicity times the entropy of the common observation. -/
theorem uniform_window_information_sum_le
    {A Y J : Type*} [Fintype A] [Nonempty A] [Fintype Y] [Fintype J] {m s K : ℕ}
    (p : (Fin m → A) × Y → ℝ) (hp : ∀ z, 0 ≤ p z) (hnorm : ∑ z, p z = 1)
    (hu : ∀ w, finiteFstMarginal p w = 1 / (Fintype.card A : ℝ) ^ m)
    (f : J → Fin s → Fin m) (hf : ∀ j, Function.Injective (f j))
    (hoverlap : ∀ a, (Finset.univ.filter fun j => a ∈ Finset.univ.image (f j)).card ≤ K) :
    (∑ j, finiteMutualInformation (projected_law p (fun z => ((fun i => z.1 (f j i)), z.2)))) ≤
      (K : ℝ) * finiteLawEntropy (finiteSndMarginal p) := by
  classical
  rw [fst_eq_projected] at hu
  let charge (i : Fin m) := logarithmic_entropy (projected_law p (fun z => z.1 i)) +
    conditional_log_score
      (projected_law p (fun z => ((z.2, initial_coordinates i.isLt.le z.1), z.1 i)))
  have hcharge (i : Fin m) : 0 ≤ charge i := by
    let q := projected_law p (fun z => ((z.2, initial_coordinates i.isLt.le z.1), z.1 i))
    have hq : ∀ z, 0 ≤ q z := projected_law_nonneg p _ hp
    have h := finiteMutualInformation_nonneg q hq ((projected_law_sum _ _).trans hnorm)
    rw [information_eq_logarithmic, add_comm] at h
    have hs : projected_law q Prod.snd = projected_law p (fun z => z.1 i) := by
      unfold q
      rw [projected_law_comp]
      rfl
    rw [hs, add_sub_assoc] at h
    change 0 ≤ logarithmic_entropy (projected_law p (fun z => z.1 i)) + conditional_log_score q
    rw [conditional_log_score_eq q hq, ← funext (projected_law_fst q)]
    exact h
  rw [snd_eq_projected, entropy_eq_logarithmic]
  calc
    _ ≤ ∑ j, ∑ a ∈ Finset.univ.image (f j), charge a :=
      Finset.sum_le_sum fun j _ => ordered_information_le_charge p hp hu (f j) (hf j) charge (fun _ => rfl)
    _ ≤ (K : ℝ) * ∑ a, charge a :=
      coordinate_charge_sum_le _ charge hcharge hoverlap
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (vector_information_charge_total p hp (uniform_entropy_additive p hu id Function.injective_id)).2
      (Nat.cast_nonneg _)

/-- The covariance of two coordinate observables in a finite joint law. -/
noncomputable def finiteCovariance {A B : Type*} [Fintype A] [Fintype B]
    (p : A × B → ℝ) (u : A → ℝ) (v : B → ℝ) : ℝ :=
  ∑ z, (p z - finiteFstMarginal p z.1 * finiteSndMarginal p z.2) * (u z.1 * v z.2)

/-- A centered first observable gives a covariance equal to the mixed mean. -/
theorem finiteCovariance_eq_mixed_mean
    {A B : Type*} [Fintype A] [Fintype B] (p : A × B → ℝ) (u : A → ℝ) (v : B → ℝ)
    (hu : ∑ a, finiteFstMarginal p a * u a = 0) :
    finiteCovariance p u v = ∑ z, p z * (u z.1 * v z.2) := by
  have h : (∑ z : A × B, finiteFstMarginal p z.1 * finiteSndMarginal p z.2 * (u z.1 * v z.2)) =
      (∑ a, finiteFstMarginal p a * u a) * (∑ b, finiteSndMarginal p b * v b) := by
    rw [Fintype.sum_prod_type, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro a _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro b _
    ring
  simp only [finiteCovariance, sub_mul, Finset.sum_sub_distrib, h, hu, zero_mul, sub_zero]

/-- Pinsker bounds squared covariance by twice the mutual information in nats. -/
theorem finiteCovariance_sq_le_information
    {A B : Type*} [Fintype A] [Fintype B] (p : A × B → ℝ)
    (hp : ∀ z, 0 ≤ p z) (hnorm : ∑ z, p z = 1)
    (u : A → ℝ) (v : B → ℝ) (hu : ∀ a, |u a| ≤ 1) (hv : ∀ b, |v b| ≤ 1) :
    finiteCovariance p u v ^ 2 ≤ 2 * finiteMutualInformation p := by
  classical
  let q (z : A × B) := finiteFstMarginal p z.1 * finiteSndMarginal p z.2
  let e := (Fintype.equivFin (A × B)).symm
  have hsum (g : A × B → ℝ) : (∑ i, g (e i)) = ∑ z, g z :=
    Fintype.sum_equiv e _ _ (fun _ => rfl)
  have hsupport (z : A × B) (hz : 0 < p z) : 0 < q z :=
    mul_pos (hz.trans_le (joint_le_finiteFstMarginal p hp z.1 z.2))
      (hz.trans_le (joint_le_finiteSndMarginal p hp z.1 z.2))
  let P : LetterDistribution (Fintype.card (A × B)) :=
    ⟨fun i => p (e i), fun i => hp (e i), (hsum p).trans hnorm⟩
  let Q : LetterDistribution (Fintype.card (A × B)) :=
    ⟨fun i => q (e i), fun i => mul_nonneg (finiteFstMarginal_nonneg p hp (e i).1)
      (finiteSndMarginal_nonneg p hp (e i).2), (hsum q).trans (finiteMarginalProduct_sum p hp hnorm)⟩
  have hfin : P.klBits Q ≠ ⊤ := by
    intro htop
    obtain ⟨i, hi, hz⟩ := (P.klBits_eq_top_iff Q).mp htop
    exact (ne_of_gt (hsupport (e i) hi)) hz
  have hI : (∑ z, p z * Real.log (p z / q z)) = finiteMutualInformation p := by
    rw [finiteMutualInformation_eq_information_sum]
    apply Finset.sum_congr rfl
    rintro ⟨a,b⟩ _
    rw [finiteInformationTerm_eq_product_log p hp]
    by_cases hz : p (a,b) = 0
    · simp only [hz, zero_mul]
    · exact congrArg (p (a,b) * ·) (Real.log_div hz
        (ne_of_gt (hsupport (a,b) (lt_of_le_of_ne (hp (a,b)) (Ne.symm hz)))))
  have hpin := ADSD_KL_pinsker_finite P Q hfin
  rw [P.klBits_finite_value Q hfin] at hpin
  change (∑ i, |p (e i) - q (e i)|) ^ 2 ≤
    2 * Real.log 2 * ((∑ i, p (e i) * Real.log (p (e i) / q (e i))) / Real.log 2) at hpin
  rw [hsum (fun z => |p z - q z|), hsum (fun z => p z * Real.log (p z / q z)), hI] at hpin
  have hlog : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
  have hscale (x : ℝ) : 2 * Real.log 2 * (x / Real.log 2) = 2 * x := by
    rw [mul_assoc, mul_comm (Real.log 2), div_mul_cancel₀ _ hlog]
  rw [hscale] at hpin
  have hbound : |finiteCovariance p u v| ≤ ∑ z, |p z - q z| := by
    calc
      _ ≤ ∑ z, |(p z - q z) * (u z.1 * v z.2)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro z _
        rw [abs_mul, abs_mul]
        have hprod : |u z.1| * |v z.2| ≤ 1 := by
          simpa only [one_mul] using mul_le_mul (hu z.1) (hv z.2) (abs_nonneg _) zero_le_one
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hprod (abs_nonneg (p z - q z))
  calc
    _ = |finiteCovariance p u v| ^ 2 := (sq_abs _).symm
    _ ≤ (∑ z, |p z - q z|) ^ 2 :=
      (sq_le_sq₀ (abs_nonneg _) (Finset.sum_nonneg fun _ _ => abs_nonneg _)).2 hbound
    _ ≤ _ := hpin

/-- Weighted conditional packing for activity phases or finite clock-conditioning
observations. Zero-weight phases can carry arbitrary arrays. -/
theorem weighted_uniform_window_covariance_sq_le
    {A Y J P : Type*} [Fintype A] [Nonempty A] [Fintype Y] [Fintype J] [Fintype P]
    {m s K : ℕ} (w : P → ℝ) (hw : ∀ c, 0 ≤ w c)
    (p : P → (Fin m → A) × Y → ℝ)
    (hp : ∀ c, 0 < w c → ∀ z, 0 ≤ p c z)
    (hnorm : ∀ c, 0 < w c → ∑ z, p c z = 1)
    (hu : ∀ c, 0 < w c → ∀ x, finiteFstMarginal (p c) x = 1 / (Fintype.card A : ℝ) ^ m)
    (f : J → Fin s → Fin m) (hf : ∀ j, Function.Injective (f j))
    (hoverlap : ∀ a, (Finset.univ.filter fun j => a ∈ Finset.univ.image (f j)).card ≤ K)
    (u : P → J → (Fin s → A) → ℝ) (v : P → J → Y → ℝ)
    (hU : ∀ c j x, |u c j x| ≤ 1) (hV : ∀ c j y, |v c j y| ≤ 1) :
    (∑ c, w c * ∑ j,
      finiteCovariance (projected_law (p c) (fun z => ((fun i => z.1 (f j i)), z.2)))
        (u c j) (v c j) ^ 2) ≤
      2 * (K : ℝ) * ∑ c, w c * finiteLawEntropy (finiteSndMarginal (p c)) := by
  classical
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro c _
  by_cases hc : 0 < w c
  · have hcov : (∑ j,
        finiteCovariance (projected_law (p c) (fun z => ((fun i => z.1 (f j i)), z.2)))
          (u c j) (v c j) ^ 2) ≤ 2 * ∑ j,
        finiteMutualInformation (projected_law (p c) (fun z => ((fun i => z.1 (f j i)), z.2))) := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro j _
      exact finiteCovariance_sq_le_information _ (projected_law_nonneg _ _ (hp c hc))
        ((projected_law_sum _ _).trans (hnorm c hc)) (u c j) (v c j) (hU c j) (hV c j)
    have hpack := uniform_window_information_sum_le (p c) (hp c hc) (hnorm c hc)
      (hu c hc) f hf hoverlap
    have h := hcov.trans (mul_le_mul_of_nonneg_left hpack (by norm_num : (0 : ℝ) ≤ 2))
    rw [← mul_assoc] at h
    exact (mul_le_mul_of_nonneg_left h (hw c)).trans_eq (by ring)
  · have hz : w c = 0 := le_antisymm (le_of_not_gt hc) (hw c)
    simp only [hz, zero_mul, mul_zero, le_refl]

end Agafonov.Algthermo.Affine
