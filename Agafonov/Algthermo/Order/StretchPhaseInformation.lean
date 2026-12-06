module
public import Agafonov.Algthermo.VectorInformation
public import Agafonov.Kamae1973.FiniteEntropy
public import Agafonov.ADSDRelativePinsker
@[expose] public section

/-!
# Window correlations in a finite stretch phase

The finite information estimate for the multiplicative stretch argument in
item 7, Theorem 4 counts the windows with a prescribed correlation on one
phase. Entropy and mutual information use natural logarithms.
-/

namespace Agafonov.Algthermo.Order

open Agafonov.Algthermo
open scoped BigOperators Classical

noncomputable section

private theorem entropy_eq_logarithmic {D : Type*} [Fintype D] (p : D → ℝ) :
    finiteLawEntropy p = logarithmic_entropy p := by
  rw [logarithmic_entropy_eq_sum]
  rfl

private theorem information_eq_logarithmic {A B : Type*} [Fintype A] [Fintype B]
    (p : A × B → ℝ) : finiteMutualInformation p =
      logarithmic_entropy (projected_law p Prod.fst) +
      logarithmic_entropy (projected_law p Prod.snd) - logarithmic_entropy p := by
  have hfst : finiteFstMarginal p = projected_law p Prod.fst :=
    (funext (projected_law_fst p)).symm
  have hsnd : finiteSndMarginal p = projected_law p Prod.snd := by
    funext b
    unfold finiteSndMarginal projected_law
    rw [Fintype.sum_prod_type]
    simp
  simp only [finiteMutualInformation, hfst, hsnd, entropy_eq_logarithmic]

private theorem sum_projected_mul {A B : Type*} [Fintype A] [Fintype B]
    (p : A → ℝ) (f : A → B) (u : B → ℝ) :
    (∑ b, projected_law p f b * u b) = ∑ a, p a * u (f a) := by
  classical
  simp only [projected_law, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  have h (b : B) : (if f a = b then p a else 0) * u b =
      if b = f a then p a * u (f a) else 0 := by
    by_cases hb : b = f a
    · subst b
      simp
    · simp [hb, Ne.symm hb]
  simp only [h, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

private theorem uniform_window_marginal
    {A Y : Type*} [Fintype A] [Nonempty A] [Fintype Y] {m r : ℕ}
    (p : (Fin m → A) × Y → ℝ)
    (hu : ∀ w, projected_law p Prod.fst w = 1 / (Fintype.card A : ℝ) ^ m)
    (f : Fin r → Fin m) (hf : Function.Injective f) (v : Fin r → A) :
    projected_law p (fun z => z.1 ∘ f) v = 1 / (Fintype.card A : ℝ) ^ r := by
  classical
  rw [← show projected_law (projected_law p Prod.fst) (fun x => x ∘ f) =
      projected_law p (fun z => z.1 ∘ f) from projected_law_comp p _ _]
  have h := uniform_projection f hf v
  rw [Fintype.card_fin, Fintype.card_fin] at h
  refine Eq.trans ?_ h
  unfold projected_law
  apply Finset.sum_congr rfl
  intro w _
  by_cases hw : w ∘ f = v
  · simpa only [hw, ite_true, projected_law] using hu w
  · simp only [hw, ite_false]

private theorem centered_mixed_mean_sq_le_information
    {A B : Type*} [Fintype A] [Fintype B] (p : A × B → ℝ)
    (hp : ∀ z, 0 ≤ p z) (hnorm : ∑ z, p z = 1)
    (u : A → ℝ) (v : B → ℝ) (hu : ∀ a, |u a| ≤ 1) (hv : ∀ b, |v b| ≤ 1)
    (hcenter : ∑ a, finiteFstMarginal p a * u a = 0) :
    (∑ z, p z * (u z.1 * v z.2)) ^ 2 ≤ 2 * finiteMutualInformation p := by
  classical
  let q (z : A × B) := finiteFstMarginal p z.1 * finiteSndMarginal p z.2
  have hzero : (∑ z : A × B, q z * (u z.1 * v z.2)) = 0 := by
    calc
      _ = (∑ a, finiteFstMarginal p a * u a) * (∑ b, finiteSndMarginal p b * v b) := by
        rw [Fintype.sum_prod_type, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro a _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro b _
        dsimp only [q]
        ring
      _ = 0 := by rw [hcenter, zero_mul]
  have hdiff : (∑ z, (p z - q z) * (u z.1 * v z.2)) = ∑ z, p z * (u z.1 * v z.2) := by
    simp only [sub_mul, Finset.sum_sub_distrib, hzero, sub_zero]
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
      (finiteSndMarginal_nonneg p hp (e i).2),
      (hsum q).trans (finiteMarginalProduct_sum p hp hnorm)⟩
  have hfin : P.klBits Q ≠ ⊤ := by
    intro htop
    obtain ⟨i, hi, hz⟩ := (P.klBits_eq_top_iff Q).mp htop
    exact (ne_of_gt (hsupport (e i) hi)) hz
  have hI : (∑ z, p z * Real.log (p z / q z)) = finiteMutualInformation p := by
    rw [finiteMutualInformation_eq_information_sum]
    apply Finset.sum_congr rfl
    rintro ⟨a, b⟩ _
    rw [finiteInformationTerm_eq_product_log p hp]
    by_cases hz : p (a, b) = 0
    · simp only [hz, zero_mul]
    · exact congrArg (p (a, b) * ·) (Real.log_div hz
        (ne_of_gt (hsupport (a, b) (lt_of_le_of_ne (hp (a, b)) (Ne.symm hz)))))
  have hpin := ADSD_KL_pinsker_finite P Q hfin
  rw [P.klBits_finite_value Q hfin] at hpin
  change (∑ i, |p (e i) - q (e i)|) ^ 2 ≤
    2 * Real.log 2 * ((∑ i, p (e i) * Real.log (p (e i) / q (e i))) / Real.log 2) at hpin
  rw [hsum (fun z => |p z - q z|), hsum (fun z => p z * Real.log (p z / q z)), hI] at hpin
  have hlog : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
  have hscale (x : ℝ) : 2 * Real.log 2 * (x / Real.log 2) = 2 * x := by
    rw [mul_assoc, mul_comm (Real.log 2), div_mul_cancel₀ _ hlog]
  rw [hscale] at hpin
  have hbound : |∑ z, p z * (u z.1 * v z.2)| ≤ ∑ z, |p z - q z| := by
    rw [← hdiff]
    calc
      _ ≤ ∑ z, |(p z - q z) * (u z.1 * v z.2)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro z _
        rw [abs_mul, abs_mul]
        have hprod : |u z.1| * |v z.2| ≤ 1 := by
          simpa only [one_mul] using mul_le_mul (hu z.1) (hv z.2) (abs_nonneg _) zero_le_one
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hprod (abs_nonneg (p z - q z))
  rw [← sq_abs (∑ z, p z * (u z.1 * v z.2))]
  exact ((sq_le_sq₀ (abs_nonneg _) (Finset.sum_nonneg fun _ _ => abs_nonneg _)).2 hbound).trans hpin

/-- The correlation of a source window and a mask observable under one phase law. -/
def stretchWindowCorrelation
    {A Y : Type*} [Fintype A] [Fintype Y] {m r : ℕ}
    (p : (Fin m → A) × Y → ℝ) (f : Fin r → Fin m)
    (F : (Fin r → A) → ℝ) (G : Y → ℝ) : ℝ :=
  ∑ z, p z * (F (z.1 ∘ f) * G z.2)

private theorem stretchWindowCorrelation_sq_le_information
    {A Y : Type*} [Fintype A] [Nonempty A] [Fintype Y] {m r : ℕ}
    (p : (Fin m → A) × Y → ℝ) (hp : ∀ z, 0 ≤ p z) (hnorm : ∑ z, p z = 1)
    (hu : ∀ w, projected_law p Prod.fst w = 1 / (Fintype.card A : ℝ) ^ m)
    (f : Fin r → Fin m) (hf : Function.Injective f)
    (F : (Fin r → A) → ℝ) (G : Y → ℝ)
    (hF : ∀ w, |F w| ≤ 1) (hG : ∀ y, |G y| ≤ 1) (hcenter : ∑ w, F w = 0) :
    stretchWindowCorrelation p f F G ^ 2 ≤
      2 * finiteMutualInformation (projected_law p (fun z => (z.1 ∘ f, z.2))) := by
  let g (z : (Fin m → A) × Y) := (z.1 ∘ f, z.2)
  let q := projected_law p g
  have hfq (w : Fin r → A) : finiteFstMarginal q w = 1 / (Fintype.card A : ℝ) ^ r := by
    change (∑ y, q (w, y)) = _
    rw [← projected_law_fst q w]
    unfold q
    rw [projected_law_comp]
    exact uniform_window_marginal p hu f hf w
  have hz : ∑ w, finiteFstMarginal q w * F w = 0 := by
    simp only [hfq, ← Finset.mul_sum, hcenter, mul_zero]
  have h := centered_mixed_mean_sq_le_information q (projected_law_nonneg p g hp)
    ((projected_law_sum p g).trans hnorm) F G hF hG hz
  change (∑ w, projected_law p g w * (F w.1 * G w.2)) ^ 2 ≤ _ at h
  rw [sum_projected_mul p g (fun w => F w.1 * G w.2)] at h
  exact h

/-- The number of windows with absolute correlation exceeding `ε` in a
stretch phase is bounded by twice the window overlap budget times the mask
entropy, divided by `ε²`. The source vector has the uniform product law. -/
theorem stretchPhase_correlated_windows_card_le
    {A Y W : Type*} [Fintype A] [Nonempty A] [Fintype Y] [Fintype W] {m r : ℕ}
    (p : (Fin m → A) × Y → ℝ) (hp : ∀ z, 0 ≤ p z) (hnorm : ∑ z, p z = 1)
    (hu : ∀ w, projected_law p Prod.fst w = 1 / (Fintype.card A : ℝ) ^ m)
    (embed : W → Fin r → Fin m) (hinj : ∀ j, Function.Injective (embed j))
    (overlap : ∀ a, ((Finset.univ : Finset (W)).filter fun j =>
      a ∈ (Finset.univ : Finset (Fin r)).image (embed j)).card ≤ r)
    (F : W → (Fin r → A) → ℝ) (G : W → Y → ℝ)
    (hF : ∀ j w, |F j w| ≤ 1) (hG : ∀ j y, |G j y| ≤ 1)
    (hcenter : ∀ j, ∑ w, F j w = 0) {ε : ℝ} (hε : 0 < ε) :
    (((Finset.univ : Finset (W)).filter fun j =>
      ε < |stretchWindowCorrelation p (embed j) (F j) (G j)|).card : ℝ) ≤
      (2 * (r : ℝ) * logarithmic_entropy (projected_law p Prod.snd)) / ε ^ 2 := by
  classical
  let S : Finset (W) := Finset.univ.filter fun j =>
    ε < |stretchWindowCorrelation p (embed j) (F j) (G j)|
  let e := S.equivFin.symm
  let idx (k : Fin S.card) : W := (e k).val
  have hOverlap (a : Fin m) : ((Finset.univ : Finset (Fin S.card)).filter fun k =>
      a ∈ (Finset.univ : Finset (Fin r)).image (embed (idx k))).card ≤ r := by
    apply (Finset.card_le_card_of_injOn idx ?_ ?_).trans (overlap a)
    · intro k hk
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hk).2⟩
    · intro k _ l _ he
      exact e.injective (Subtype.ext he)
  have hpack : (S.card : ℝ) * (ε ^ 2 / 2) ≤
      (r : ℝ) * logarithmic_entropy (projected_law p Prod.snd) := by
    apply uniform_injected_window_information_bound p hp hnorm hu
      (fun k => embed (idx k)) (fun k => hinj (idx k)) (fun _ (y : Y) => y) _ hOverlap
    intro k
    let j := idx k
    let q := projected_law p (fun z => (z.1 ∘ embed j, z.2))
    change ε ^ 2 / 2 ≤ logarithmic_entropy (projected_law q Prod.fst) +
      logarithmic_entropy (projected_law q Prod.snd) - logarithmic_entropy q
    rw [← information_eq_logarithmic q]
    have hj : ε < |stretchWindowCorrelation p (embed j) (F j) (G j)| :=
      (Finset.mem_filter.mp (e k).property).2
    have hsq : ε ^ 2 ≤ stretchWindowCorrelation p (embed j) (F j) (G j) ^ 2 := by
      simpa only [sq_abs] using pow_le_pow_left₀ hε.le hj.le 2
    have hi := stretchWindowCorrelation_sq_le_information p hp hnorm hu (embed j)
      (hinj j) (F j) (G j) (hF j) (hG j) (hcenter j)
    apply (div_le_iff₀ (by norm_num : 0 < (2 : ℝ))).2
    rw [mul_comm _ (2 : ℝ)]
    exact hsq.trans hi
  change (S.card : ℝ) ≤ _
  apply (le_div_iff₀ (sq_pos_of_pos hε)).2
  calc
    _ = 2 * ((S.card : ℝ) * (ε ^ 2 / 2)) := by ring
    _ ≤ 2 * ((r : ℝ) * logarithmic_entropy (projected_law p Prod.snd)) :=
      mul_le_mul_of_nonneg_left hpack (by norm_num)
    _ = _ := by rw [mul_assoc]

end

end Agafonov.Algthermo.Order
