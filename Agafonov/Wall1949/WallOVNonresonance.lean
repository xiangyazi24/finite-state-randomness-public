module
public import Agafonov.Wall1949.WallOVMetricStatements
public import Agafonov.Wall1949.WallOVResonance
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Topology.Algebra.InfiniteSum.NatInt
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
@[expose] public section

/-!
# Nonresonant Fourier estimates for the Wall products

Absolute shell bounds convert uniform lower bounds on translated frequencies
into estimates on a scalar Fourier limit. The low-frequency shell weights
are bounded by the actual product mass at the spatial point zero; no count
of unweighted ternary strings is used for those shells.
-/

open scoped BigOperators
open Filter Set

namespace Agafonov.Wall1949

noncomputable section

/-- The Fourier witness has the normalized absolutely convergent product expansion. -/
def GoodProduct {β : ℝ} (W : FourierWitness β) : Prop :=
  ∃ J0, ProductExpansion β J0 W

/-- The sum of the absolute contributions at a given top exponent. -/
def shellMass (β : ℝ) (J0 J : ℕ) (t : ℝ) : ℝ :=
  ∑ σ ∈ topPatterns J0 J, ‖digitProbe β t σ‖

private theorem sum_powers_le {β : ℝ} (hβ : 10 ≤ β) (J : ℕ) :
    (∑ j ∈ Finset.range J, β^j) ≤ β^J/9 := by
  induction J with
  | zero => norm_num
  | succ J ih =>
      rw [Finset.sum_range_succ, pow_succ]
      have h := mul_le_mul_of_nonneg_left hβ (show 0 ≤ β^J by positivity)
      linarith
private theorem patternFreq_leading {β : ℝ} (hβ : 10 ≤ β) {J0 J : ℕ}
    {σ : Fin (J+1) → Digit} (hσ : σ ∈ topPatterns J0 J) :
    (8/9 : ℝ)*β^J ≤ |patternFreq β σ| := by
  classical
  have hn := (Finset.mem_filter.mp hσ).2
  have hlast : |(digitInt (σ (Fin.last J)) : ℝ)| = 1 := by
    generalize hd : σ (Fin.last J) = d at hn ⊢
    fin_cases d <;> first | (norm_num [isZero] at hn; done) | norm_num [digitInt]
  let k (j : Fin J) : ℝ := (digitInt (σ j.castSucc) : ℝ)*β^j.val
  let a : ℝ := ∑ j : Fin J, k j
  let b : ℝ := (digitInt (σ (Fin.last J)) : ℝ)*β^J
  have hb : |b| = β^J := by
    simp [b, abs_mul, hlast, abs_of_nonneg (show 0 ≤ β^J by positivity)]
  have ha : |a| ≤ β^J/9 := by
    calc
      _ ≤ ∑ j : Fin J, |k j| := by
        simpa only [Real.norm_eq_abs, a] using (norm_sum_le Finset.univ k)
      _ ≤ ∑ j : Fin J, β^j.val := by
        apply Finset.sum_le_sum
        intro j _
        have hd : |(digitInt (σ j.castSucc) : ℝ)| ≤ 1 := by
          generalize σ j.castSucc = d
          fin_cases d <;> norm_num [digitInt]
        rw [show |k j| = |(digitInt (σ j.castSucc) : ℝ)| * β^j.val by
          simp [k, abs_mul, abs_of_nonneg (show 0 ≤ β^j.val by positivity)]]
        simpa using mul_le_mul_of_nonneg_right hd (show 0 ≤ β^j.val by positivity)
      _ ≤ _ := by rw [Fin.sum_univ_eq_sum_range]; exact sum_powers_le hβ J
  have ht : |b| ≤ |a+b| + |a| := by
    simpa [Real.norm_eq_abs] using (norm_sub_le (a+b) a)
  unfold patternFreq
  rw [Fin.sum_univ_castSucc]
  change (8/9 : ℝ)*β^J ≤ |a+b|
  linarith
private theorem top_weight_le (J0 J : ℕ) :
    (∑ σ ∈ topPatterns J0 J, patternWeight σ) ≤ (3/2 : ℝ)^(J+1) := by
  classical
  have hv : ∀ t : ℝ, char t 0 = 1 := fun t => by simp [char]
  have h := productDensity_mul_char 0 0 0 J0 J
  simp only [hv, mul_one] at h
  have hh : (∑ σ ∈ patterns J0 J, patternWeight σ) = productDensity 0 J0 J 0 := by
    simpa using (congrArg Complex.re h).symm
  calc
    _ ≤ ∑ σ ∈ patterns J0 J, patternWeight σ :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => by
        unfold patternWeight
        positivity)
    _ = productDensity 0 J0 J 0 := hh
    _ ≤ _ := (productDensity_bounds 0 J0 J 0).2
/-- A uniform separated shell costs at most its actual coefficient weight. -/
theorem shellMass_le_of_separation {β t B d : ℝ} (J0 J : ℕ)
    (hB : 0 ≤ B) (hd : 0 < d)
    (hdecay : ∀ u : ℝ, u ≠ 0 → ‖baseHat u‖ ≤ B / |u|)
    (hsep : ∀ σ ∈ topPatterns J0 J, d ≤ |t + patternFreq β σ|) :
    shellMass β J0 J t ≤ (3/2 : ℝ)^(J+1) * (B/d) := by
  calc
    _ ≤ ∑ σ ∈ topPatterns J0 J, patternWeight σ * (B/d) := by
      unfold shellMass
      apply Finset.sum_le_sum
      intro σ hs
      have hw : 0 ≤ patternWeight σ := by unfold patternWeight; positivity
      have ha := hsep σ hs
      have hz : t + patternFreq β σ ≠ 0 := by
        intro hz
        rw [hz, abs_zero] at ha
        linarith
      rw [digitProbe,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hw]
      exact mul_le_mul_of_nonneg_left
        ((hdecay _ hz).trans (div_le_div_of_nonneg_left hB hd ha)) hw
    _ = (∑ σ ∈ topPatterns J0 J, patternWeight σ) * (B/d) := by
      rw [Finset.sum_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (top_weight_le J0 J) (by positivity)

/-- Past the cancellation region, the shell decays at the ratio 3/(2 beta). -/
theorem shellMass_le_of_small_frequency {β t B : ℝ} (hβ : 10 ≤ β) (J0 J : ℕ)
    (hB : 0 ≤ B)
    (hdecay : ∀ u : ℝ, u ≠ 0 → ‖baseHat u‖ ≤ B / |u|)
    (ht : |t| ≤ β^J/4) :
    shellMass β J0 J t ≤ (3*B)*((3/2 : ℝ)/β)^J := by
  have hp : 0 < β^J := by positivity
  have hsep (σ : Fin (J+1) → Digit) (hσ : σ ∈ topPatterns J0 J) :
      β^J/2 ≤ |t+patternFreq β σ| := by
    have hh := patternFreq_leading hβ hσ
    have htri : |patternFreq β σ| ≤ |t+patternFreq β σ|+|t| := by
      simpa [Real.norm_eq_abs] using (norm_sub_le (t+patternFreq β σ) t)
    linarith
  calc
    _ ≤ (3/2 : ℝ)^(J+1) * (B/(β^J/2)) :=
      shellMass_le_of_separation J0 J hB (by positivity) hdecay hsep
    _ = (3*B)*((3/2 : ℝ)^J/β^J) := by
      rw [pow_succ]
      field_simp
    _ = _ := by rw [div_pow ((3/2 : ℝ)) β]

/-- Normalization amplifies a bound on the entire absolute expansion by at most two. -/
theorem norm_fourier_le_of_shellMass {β : ℝ} {W : FourierWitness β} {J0 : ℕ}
    (hW : ProductExpansion β J0 W) (t : ℝ) :
    ‖W.F t‖ ≤ 2 * (‖baseHat t‖ + ∑' J : ℕ, shellMass β J0 J t) := by
  obtain ⟨Z,hZ,_,_,_,_,habs,hexp⟩ := hW
  have hs : Summable (fun J : ℕ => shellMass β J0 J t) := habs t
  have hb (J : ℕ) : ‖topBlock β J0 J t‖ ≤ shellMass β J0 J t :=
    norm_sum_le _ _
  have hs' : Summable (fun J : ℕ => ‖topBlock β J0 J t‖) :=
    hs.of_nonneg_of_le (fun _ => norm_nonneg _) hb
  have hts : ‖∑' J : ℕ, topBlock β J0 J t‖ ≤
      ∑' J : ℕ, shellMass β J0 J t :=
    (norm_tsum_le_tsum_norm hs').trans (hs'.tsum_le_tsum hb hs)
  have he : Z * ‖W.F t‖ = ‖baseHat t + ∑' J : ℕ, topBlock β J0 J t‖ := by
    rw [← hexp t, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by linarith : 0 ≤ Z)]
  have hv := (norm_add_le (baseHat t) (∑' J : ℕ, topBlock β J0 J t)).trans
    (add_le_add_right hts _)
  rw [← he] at hv
  nlinarith [mul_le_mul_of_nonneg_right hZ (norm_nonneg (W.F t))]

/-- Unary estimates from the normalized probability limit hold at any frequency. -/
theorem norm_fourier_le_one {β : ℝ} (W : FourierWitness β) (t : ℝ) :
    ‖W.F t‖ ≤ 1 :=
  le_of_tendsto (W.tends t).norm (Eventually.of_forall (fun k => norm_probChar_le_one (W.μ k) t))

/-- The finite ternary frequency cannot exceed the sum of its powers. -/
theorem norm_patternFreq_le {β : ℝ} (hβ : 0 ≤ β) {J : ℕ} (σ : Fin (J+1) → Digit) :
    |patternFreq β σ| ≤ ∑ j ∈ Finset.range (J+1), β^j := by
  unfold patternFreq
  calc
    _ ≤ ∑ j : Fin (J+1), |(digitInt (σ j) : ℝ) * β^j.val| := by
      simpa only [Real.norm_eq_abs] using
        (norm_sum_le Finset.univ (fun j : Fin (J+1) => (digitInt (σ j) : ℝ) * β^j.val))
    _ ≤ ∑ j : Fin (J+1), β^j.val := by
      apply Finset.sum_le_sum
      intro j _
      have hd : |(digitInt (σ j) : ℝ)| ≤ 1 := by
        generalize σ j = d
        fin_cases d <;> norm_num [digitInt]
      simp only [abs_mul,abs_of_nonneg (pow_nonneg hβ _)]
      simpa using mul_le_mul_of_nonneg_right hd (pow_nonneg hβ j.val)
    _ = _ := Fin.sum_univ_eq_sum_range (fun j : ℕ => β^j) (J+1)

/-- Constant-rate geometric tail; the cutoff is a natural exponent. -/
theorem shellMass_tail_le {β t B : ℝ} (hβ : 10 ≤ β) (J0 L : ℕ)
    (hB : 0 ≤ B)
    (hdecay : ∀ u : ℝ, u ≠ 0 → ‖baseHat u‖ ≤ B / |u|)
    (ht : |t| ≤ β^L/4)
    (hs : Summable (fun J : ℕ => shellMass β J0 J t)) :
    (∑' j : ℕ, shellMass β J0 (L+j) t) ≤
      (3*B)*((3/2 : ℝ)/β)^L/(1-(3/2 : ℝ)/β) := by
  let q : ℝ := (3/2)/β
  have hq₀ : 0 ≤ q := by dsimp [q]; positivity
  have hq₁ : q < 1 := by
    dsimp [q]
    exact (div_lt_one (by positivity : 0 < β)).2 (by linarith)
  have hleft : Summable (fun j : ℕ => shellMass β J0 (L+j) t) := by
    simpa only [Nat.add_comm L] using ((summable_nat_add_iff L).2 hs)
  have hright : Summable (fun j : ℕ => ((3*B)*q^L)*q^j) :=
    (summable_geometric_of_lt_one hq₀ hq₁).mul_left _
  calc
    _ ≤ ∑' j : ℕ, ((3*B)*q^L)*q^j := by
      apply hleft.tsum_le_tsum _ hright
      intro j
      have hp : β^L ≤ β^(L+j) := pow_le_pow_right₀ (by linarith) (Nat.le_add_right _ _)
      have ht' : |t| ≤ β^(L+j)/4 := by linarith
      calc
        _ ≤ (3*B)*q^(L+j) := shellMass_le_of_small_frequency hβ J0 (L+j) hB hdecay ht'
        _ = _ := by rw [pow_add]; ring
    _ = _ := by rw [tsum_mul_left, tsum_geometric_of_lt_one hq₀ hq₁, div_eq_mul_inv]


private theorem sum_weights_le (L : ℕ) :
    (∑ j ∈ Finset.range L, (3/2 : ℝ)^(j+1)) ≤ 3*(3/2 : ℝ)^L := by
  induction L with
  | zero => norm_num
  | succ L ih =>
    rw [Finset.sum_range_succ, pow_succ (3/2 : ℝ) L]
    linarith

/-- Split the Fourier expansion before its first uniformly large top exponent. -/
theorem norm_fourier_le_of_cutoff {β t B d : ℝ} {W : FourierWitness β} {J0 : ℕ}
    (hβ : 10 ≤ β) (hW : ProductExpansion β J0 W) (L : ℕ)
    (hB : 0 ≤ B) (hd : 0 < d)
    (hdecay : ∀ u : ℝ, u ≠ 0 → ‖baseHat u‖ ≤ B / |u|)
    (ht : d ≤ |t|) (hL : |t| ≤ β^L/4)
    (hsep : ∀ J < L, ∀ σ ∈ topPatterns J0 J, d ≤ |t + patternFreq β σ|) :
    ‖W.F t‖ ≤ 2 * (4*(3/2 : ℝ)^L*(B/d) +
      (3*B)*((3/2 : ℝ)/β)^L/(1-(3/2 : ℝ)/β)) := by
  obtain ⟨Z,hZ,hZ',hraw,hlim,hid,habs,hexp⟩ := hW
  have hs : Summable (fun J : ℕ => shellMass β J0 J t) := habs t
  have he : (∑' J : ℕ, shellMass β J0 J t) =
      (∑ J ∈ Finset.range L, shellMass β J0 J t) +
        ∑' j : ℕ, shellMass β J0 (L+j) t := by
    simpa only [Nat.add_comm L] using (Summable.sum_add_tsum_nat_add L hs).symm
  have hlow : (∑ J ∈ Finset.range L, shellMass β J0 J t) ≤
      3*(3/2 : ℝ)^L*(B/d) := by
    calc
      _ ≤ ∑ J ∈ Finset.range L, (3/2 : ℝ)^(J+1)*(B/d) := by
        apply Finset.sum_le_sum
        intro J hJ
        exact shellMass_le_of_separation J0 J hB hd hdecay
          (hsep J (Finset.mem_range.mp hJ))
      _ = (∑ J ∈ Finset.range L, (3/2 : ℝ)^(J+1))*(B/d) := (Finset.sum_mul _ _ _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right (sum_weights_le L) (by positivity)
  have hhigh := shellMass_tail_le hβ J0 L hB hdecay hL hs
  have ht0 : t ≠ 0 := by
    intro h
    rw [h,abs_zero] at ht
    linarith
  have hbase := (hdecay t ht0).trans (div_le_div_of_nonneg_left hB hd ht)
  have hp : 1 ≤ (3/2 : ℝ)^L := one_le_pow₀ (by norm_num)
  have hp' := mul_le_mul_of_nonneg_right hp (show 0 ≤ B/d by positivity)
  have hnorm := norm_fourier_le_of_shellMass
    (W := W) (J0 := J0) ⟨Z,hZ,hZ',hraw,hlim,hid,habs,hexp⟩ t
  rw [he] at hnorm
  linarith

private theorem digit_isSigned (d : Digit) :
    digitInt d = -1 ∨ digitInt d = 0 ∨ digitInt d = 1 := by
  fin_cases d <;> decide

/-- A finite polynomial, rescaled by a power of the base, is an allowed signed expansion. -/
theorem patternFreq_scaled_signed {β : ℝ} (hβ : β ≠ 0) {J : ℕ}
    (n : ℕ) (σ : Fin (J+1) → Digit) (a : ℤ) (ha : a = 1 ∨ a = -1) :
    ∃ τ : ℕ → ℤ, IsSigned τ ∧
      signedValue β ((J : ℤ) - n) τ * β^n = (a : ℝ) * patternFreq β σ := by
  classical
  let τ : ℕ → ℤ := fun j => if hj : j < J+1 then a * digitInt (σ ⟨J-j, by omega⟩) else 0
  refine ⟨τ, ?_, ?_⟩
  · intro j
    dsimp [τ]
    split
    next h =>
      rcases ha with rfl | rfl <;>
        rcases digit_isSigned (σ ⟨J-j, by omega⟩) with h'|h'|h' <;> simp [h']
    next _ => simp
  have hfin : signedValue β ((J : ℤ)-n) τ =
      ∑ j ∈ Finset.range (J+1), signedTerm β ((J : ℤ)-n) τ j := by
    unfold signedValue
    apply tsum_eq_sum
    intro j hj
    have hj' : ¬ j < J+1 := fun h => hj (Finset.mem_range.mpr h)
    simp only [signedTerm, τ, dite_eq_right hj', Int.cast_zero, zero_mul]
  let f : ℕ → ℝ := fun j =>
    if hj : j < J+1 then (digitInt (σ ⟨j,hj⟩) : ℝ)*β^j else 0
  have hf : (∑ j ∈ Finset.range (J+1), f j) = patternFreq β σ := by
    unfold patternFreq
    rw [← Fin.sum_univ_eq_sum_range f]
    apply Finset.sum_congr rfl
    intro j _
    simp only [f, dite_eq_left j.isLt]
  rw [hfin, Finset.sum_mul, ← hf, ← Finset.sum_range_reflect f (J+1), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  have hj' : j < J+1 := Finset.mem_range.mp hj
  have hj'' : J-j < J+1 := by omega
  have hcast : (J : ℤ) - (n : ℤ) - (j : ℤ) + (n : ℤ) =
      ((J-j : ℕ) : ℤ) := by omega
  simp only [signedTerm, τ, dite_eq_left hj', f, Nat.add_sub_cancel, dite_eq_left hj'']
  push_cast
  rw [mul_assoc, ← zpow_natCast β n, ← zpow_add₀ hβ, hcast, zpow_natCast]
  ring

/-- Relative separation controls every finite translated shell, in either sign. -/
theorem scaled_separation {β : ℝ} (hβ : 0 < β) (hrel : RelativeSeparation β)
    (h : ℤ) (hh : 2 ≤ h.natAbs) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ (n J : ℕ) (σ : Fin (J+1) → Digit),
      δ * β^n ≤ |(h : ℝ)*β^n + patternFreq β σ| := by
  obtain ⟨u,hu,hs⟩ := hrel h.natAbs hh
  let δ : ℝ := min u 1
  have hd : 0 < δ := lt_min hu zero_lt_one
  refine ⟨δ,hd,min_le_right _ _,?_⟩
  intro n J σ
  obtain ⟨a,ha,hah⟩ : ∃ a : ℤ, (a = 1 ∨ a = -1) ∧
      (a : ℝ) * (h : ℝ) = (h.natAbs : ℝ) := by
    by_cases hz : 0 ≤ h
    · refine ⟨1,Or.inl rfl,?_⟩
      simpa only [Int.cast_one, one_mul, Int.cast_natCast] using congrArg (fun z : ℤ => (z : ℝ)) (Int.ofNat_natAbs_of_nonneg hz).symm
    · refine ⟨-1,Or.inr rfl,?_⟩
      simpa only [Int.cast_neg, Int.cast_one, neg_one_mul, Int.cast_natCast] using congrArg (fun z : ℤ => (z : ℝ)) (Int.ofNat_natAbs_of_nonpos (show h ≤ 0 by omega)).symm
  obtain ⟨τ,hτ,hrepr⟩ := patternFreq_scaled_signed hβ.ne' n σ a ha
  have habs : |(a : ℝ)| = 1 := by rcases ha with rfl|rfl <;> norm_num
  have he : ((h.natAbs : ℝ) + signedValue β ((J : ℤ)-n) τ) * β^n =
      (a : ℝ) * ((h : ℝ)*β^n+patternFreq β σ) := by
    rw [add_mul, hrepr, mul_add, ← mul_assoc, hah]
  have hp : 0 ≤ β^n := pow_nonneg hβ.le n
  calc
    δ*β^n ≤ |(h.natAbs : ℝ) + signedValue β ((J : ℤ)-n) τ| * β^n :=
      mul_le_mul_of_nonneg_right ((min_le_left u 1).trans (hs _ τ hτ)) hp
    _ = |((h.natAbs : ℝ) + signedValue β ((J : ℤ)-n) τ)*β^n| := by
      rw [abs_mul,abs_of_nonneg hp]
    _ = _ := by rw [he,abs_mul,habs,one_mul]


/-- The higher harmonics decay away from a fixed-width diagonal strip.
The numerical base hypothesis is explicit: it is not part of GoodProduct. -/
theorem higher_estimates {β : ℝ} (W : FourierWitness β) (hβ : β ∈ G) :
    GoodProduct W → RelativeSeparation β → ∀ h : ℤ, 2 ≤ h.natAbs →
      ∃ D : ℕ, ∃ C η : ℝ, 0 ≤ C ∧ 0 < η ∧ η < 1 ∧
        (∀ n : ℕ, ‖W.F ((h : ℝ)*β^n)‖ ≤ C*η^n) ∧
        (∀ m n : ℕ, m < n → D ≤ n-m →
          ‖W.F ((h : ℝ)*(β^n-β^m))‖ ≤ C*η^n) := by
  intro hprod hrel h hh
  obtain ⟨J0,hW⟩ := hprod
  have hb : 10 ≤ β := le_of_lt hβ.1
  have hb₀ : 0 < β := by linarith
  have hb₁ : 1 < β := by linarith
  obtain ⟨B,hB,hdecay⟩ := baseHat_decay
  obtain ⟨δ,hδ,hδ₁,hsep⟩ := scaled_separation hb₀ hrel h hh
  let A : ℝ := |(h : ℝ)|
  have hA : 2 ≤ A := by
    dsimp [A]
    by_cases hh' : 0 ≤ h
    · rw [abs_of_nonneg (by exact_mod_cast hh')]
      have ht : (2 : ℤ) ≤ (h.natAbs : ℤ) := by exact_mod_cast hh
      rw [Int.ofNat_natAbs_of_nonneg hh'] at ht
      exact_mod_cast ht
    · rw [abs_of_nonpos (by exact_mod_cast (show h ≤ 0 by omega))]
      have ht : (2 : ℤ) ≤ (h.natAbs : ℤ) := by exact_mod_cast hh
      rw [Int.ofNat_natAbs_of_nonpos (by omega)] at ht
      exact_mod_cast ht
  obtain ⟨D,hD⟩ := pow_unbounded_of_one_lt (2*A/δ) hb₁
  obtain ⟨K₀,hK₀⟩ := pow_unbounded_of_one_lt (4*A) hb₁
  let q : ℝ := (3/2)/β
  have hq : 0 < q := by dsimp [q]; positivity
  have hq' : q < 1 := by dsimp [q]; exact (div_lt_one hb₀).2 (by linarith)
  have hqsub : 0 < 1-q := sub_pos.mpr hq'
  let C : ℝ := 2*(4*(3/2 : ℝ)^K₀*(B/(δ/2)) + (3*B)*q^K₀/(1-q))
  have hc : 0 ≤ C := by dsimp [C]; positivity
  have hest (n : ℕ) (t : ℝ) (htlo : (δ/2)*β^n ≤ |t|)
      (hthi : |t| ≤ A*β^n)
      (hts : ∀ J (σ : Fin (J+1) → Digit), (δ/2)*β^n ≤ |t+patternFreq β σ|) :
      ‖W.F t‖ ≤ C*q^n := by
    have hp : 0 < β^n := pow_pos hb₀ n
    have hcut : |t| ≤ β^(n+K₀)/4 := by
      rw [pow_add]
      nlinarith [mul_le_mul_of_nonneg_left hK₀.le hp.le]
    have hu := norm_fourier_le_of_cutoff hb hW (n+K₀) hB
      (show 0 < (δ/2)*β^n by positivity) hdecay htlo hcut
      (fun J _ σ _ => hts J σ)
    refine hu.trans_eq ?_
    dsimp [C]
    rw [pow_add (3/2 : ℝ), show ((3/2 : ℝ)/β) = q from rfl,
      pow_add q, show q^n = (3/2 : ℝ)^n/β^n by simp [q,div_pow]]
    field_simp [ne_of_gt hp, ne_of_gt hδ, ne_of_gt hqsub]
  refine ⟨D,C,q,hc,hq,hq',?_,?_⟩
  · intro n
    apply hest
    · rw [abs_mul, abs_of_nonneg (pow_nonneg hb₀.le _)]
      exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    · rw [abs_mul, abs_of_nonneg (pow_nonneg hb₀.le n)]
    · intro J σ
      exact (mul_le_mul_of_nonneg_right (by linarith : δ/2 ≤ δ) (by positivity)).trans
        (hsep n J σ)
  · intro m n hmn hgap
    have hp : 0 ≤ β^m := by positivity
    have hmono : β^m ≤ β^n := pow_le_pow_right₀ hb₁.le hmn.le
    have hsmall : A*β^m ≤ (δ/2)*β^n := by
      have hx : β^D ≤ β^(n-m) := pow_le_pow_right₀ hb₁.le hgap
      have hh' : 2*A ≤ δ*β^D := by
        have H := (div_le_iff₀ hδ).1 hD.le
        simpa only [mul_comm] using H
      have He : β^(n-m)*β^m = β^n := by rw [← pow_add, Nat.sub_add_cancel hmn.le]
      have H : (2*A)*β^m ≤ δ*β^n := calc
        _ ≤ (δ*β^D)*β^m := mul_le_mul_of_nonneg_right hh' hp
        _ = (δ*β^m)*β^D := by ring
        _ ≤ (δ*β^m)*β^(n-m) := mul_le_mul_of_nonneg_left hx (by positivity)
        _ = δ*β^n := by rw [← He]; ring
      nlinarith
    have hdiff : 0 ≤ β^n-β^m := sub_nonneg.mpr hmono
    apply hest
    · rw [abs_mul, abs_of_nonneg hdiff]
      nlinarith [mul_le_mul_of_nonneg_right (show δ ≤ A by linarith) (show 0 ≤ β^n by positivity)]
    · rw [abs_mul, abs_of_nonneg hdiff]
      nlinarith [mul_nonneg (show 0 ≤ A by positivity) hp]
    · intro J σ
      have htri : |(h : ℝ)*β^n+patternFreq β σ| ≤
          |(h : ℝ)*(β^n-β^m)+patternFreq β σ| + A*β^m := by
        have he : (h : ℝ)*β^n+patternFreq β σ =
          ((h : ℝ)*(β^n-β^m)+patternFreq β σ)+(h : ℝ)*β^m := by ring
        rw [he]
        simpa only [abs_mul,abs_of_nonneg hp] using
          (abs_add_le ((h : ℝ)*(β^n-β^m)+patternFreq β σ) ((h : ℝ)*β^m))
      linarith [hsep n J σ]


/-- The constant digit may be present at cutoff zero; it costs at most one
in the integer-difference separation estimate. -/
theorem integer_pattern_separation {β : ℝ} (b : ℕ) (h : ℤ) (n m : ℕ)
    (H : ∀ (σ : ℕ → ℤ) (L : ℕ), IsSigned σ →
      ((h.natAbs : ℝ)*((b : ℝ)^n-(b : ℝ)^m))^(1/4 : ℝ) <
        |(h.natAbs : ℝ)*((b : ℝ)^n-(b : ℝ)^m) +
          ∑ j ∈ Finset.range L, (σ j : ℝ)*β^(j+1)|)
    {J : ℕ} (s : Fin (J+1) → Digit) :
    ((h.natAbs : ℝ)*((b : ℝ)^n-(b : ℝ)^m))^(1/4 : ℝ) - 1 ≤
       |(h : ℝ)*((b : ℝ)^n-(b : ℝ)^m) + patternFreq β s| := by
  classical
  obtain ⟨a,ha,hah⟩ : ∃ a : ℤ, (a = 1 ∨ a = -1) ∧
      (a : ℝ) * (h : ℝ) = (h.natAbs : ℝ) := by
    by_cases hz : 0 ≤ h
    · refine ⟨1,Or.inl rfl,?_⟩
      simpa only [Int.cast_one, one_mul, Int.cast_natCast] using congrArg (fun z : ℤ => (z : ℝ)) (Int.ofNat_natAbs_of_nonneg hz).symm
    · refine ⟨-1,Or.inr rfl,?_⟩
      simpa only [Int.cast_neg, Int.cast_one, neg_one_mul, Int.cast_natCast] using congrArg (fun z : ℤ => (z : ℝ)) (Int.ofNat_natAbs_of_nonpos (show h ≤ 0 by omega)).symm
  have ha' : |(a : ℝ)| = 1 := by rcases ha with rfl | rfl <;> norm_num
  let σ : ℕ → ℤ := fun j => if hj : j < J then a*digitInt (s ⟨j+1,by omega⟩) else 0
  have hσ : IsSigned σ := by
    intro j
    by_cases hj : j < J
    · simp only [σ,dite_eq_left hj]
      rcases ha with rfl | rfl <;>
        rcases digit_isSigned (s ⟨j+1,by omega⟩) with he|he|he <;> simp [he]
    · simp [σ,hj]
  let c : ℝ := (a : ℝ)*(digitInt (s 0) : ℝ)
  have hc : |c| ≤ 1 := by
    have hd : |(digitInt (s 0) : ℝ)| ≤ 1 := by
      generalize s 0 = d
      fin_cases d <;> norm_num [digitInt]
    simpa [c,abs_mul,ha'] using hd
  have he : (a : ℝ)*patternFreq β s =
      c + ∑ j ∈ Finset.range J, (σ j : ℝ)*β^(j+1) := by
    unfold patternFreq
    rw [Fin.sum_univ_succ, mul_add, Finset.mul_sum]
    congr 1
    · simp [c]
    · rw [← Fin.sum_univ_eq_sum_range (fun j : ℕ => (σ j : ℝ)*β^(j+1))]
      apply Finset.sum_congr rfl
      intro j _
      simp only [σ, dite_eq_left j.isLt, Int.cast_mul, Fin.val_succ]
      have E : (⟨j.val+1,by omega⟩ : Fin (J+1))=j.succ := Fin.ext rfl
      rw [E]
      ring
  let B : ℝ := (h.natAbs : ℝ)*((b : ℝ)^n-(b : ℝ)^m)
  let t : ℝ := (h : ℝ)*((b : ℝ)^n-(b : ℝ)^m)
  have hrel := H σ J hσ
  have het : (a : ℝ)*(t+patternFreq β s)-c =
      B + ∑ j ∈ Finset.range J, (σ j : ℝ)*β^(j+1) := by
    have ht : (a : ℝ)*t = B := by dsimp [t,B]; rw [← mul_assoc,hah]
    rw [mul_add,ht,he]
    ring
  rw [← het] at hrel
  have hd := abs_sub ((a : ℝ)*(t+patternFreq β s)) c
  rw [abs_mul,ha',one_mul] at hd
  linarith

/-- Above the quarter-power separation scale, a Fourier coefficient at an
integer-base sample decays at power one twentieth of its magnitude. -/
theorem norm_fourier_le_integer_power {β t B M : ℝ} {W : FourierWitness β} {J0 : ℕ}
    (hb : 10 ≤ β) (hW : ProductExpansion β J0 W)
    (hB : 0 ≤ B) (hM : 1 ≤ M) (ht : |t| = M)
    (hdecay : ∀ u : ℝ, u ≠ 0 → ‖baseHat u‖ ≤ B / |u|)
    (hsep : ∀ J (σ : Fin (J+1) → Digit),
      M^(1/4 : ℝ)/2 ≤ |t+patternFreq β σ|) :
    ‖W.F t‖ ≤ (24*B*(4*β)^(1/5 : ℝ))*M^(-1/20 : ℝ) := by
  have hb₀ : 0 < β := by linarith
  have hM₀ : 0 < M := by linarith
  obtain ⟨k,hk,hk'⟩ := exists_nat_pow_near (x := 4*M) (y := β) (by linarith) (by linarith)
  let L := k+1
  have hcut : |t| ≤ β^L/4 := by rw [ht]; dsimp [L]; linarith
  have hpow : β^L ≤ (4*β)*M := by
    dsimp [L]
    rw [pow_succ]
    nlinarith [mul_le_mul_of_nonneg_right hk hb₀.le]
  have hm₄ : 0 < M^(1/4 : ℝ) := Real.rpow_pos_of_pos hM₀ _
  have hminor : M^(1/4 : ℝ) ≤ M := by
    calc
      _ ≤ M^(1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hM (by norm_num)
      _ = M := Real.rpow_one M
  have hnorm := norm_fourier_le_of_cutoff hb hW L hB
    (show 0 < M^(1/4 : ℝ)/2 by linarith) hdecay
    (show M^(1/4 : ℝ)/2 ≤ |t| by rw [ht]; linarith)
    hcut (fun J _ σ _ => hsep J σ)
  let q : ℝ := (3/2)/β
  have hq : q ≤ 1/4 := by
    dsimp [q]
    exact (div_le_iff₀ hb₀).2 (by linarith)
  have hpow₅ : (3/2 : ℝ)^5 ≤ β := by norm_num; linarith
  have hbase₅ : (3/2 : ℝ) ≤ β^(1/5 : ℝ) := by
    have H := (Real.rpow_le_rpow (by positivity : 0 ≤ (3/2 : ℝ)^5)
      hpow₅ (by norm_num : 0 ≤ (1/5 : ℝ)))
    have he : ((3/2 : ℝ)^5)^(1/5 : ℝ) = 3/2 := by
      rw [← Real.rpow_natCast_mul (by norm_num : 0 ≤ (3/2 : ℝ))]
      norm_num
    rwa [he] at H
  have hweight : (3/2 : ℝ)^L ≤ (4*β)^(1/5 : ℝ)*M^(1/5 : ℝ) := by
    calc
      _ ≤ (β^(1/5 : ℝ))^L := pow_le_pow_left₀ (by norm_num) hbase₅ _
      _ = (β^L)^(1/5 : ℝ) := Real.rpow_pow_comm hb₀.le _ _
      _ ≤ ((4*β)*M)^(1/5 : ℝ) := Real.rpow_le_rpow (by positivity) hpow (by norm_num)
      _ = _ := Real.mul_rpow (by positivity) hM₀.le
  let A : ℝ := (3/2)^L
  have hd : M^(1/4 : ℝ) ≤ β^L := by rw [ht] at hcut; linarith
  have hqpow : q^L ≤ A/M^(1/4 : ℝ) := by
    dsimp [q,A]
    rw [div_pow]
    exact div_le_div_of_nonneg_left (by positivity) hm₄ hd
  have htail : (3*B)*q^L/(1-q) ≤ 3*B*A/M^(1/4 : ℝ)* (4/3) := by
    have hn : 0 < 1-q := by linarith
    calc
      _ ≤ ((3*B)*(A/M^(1/4 : ℝ)))/(1-q) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hqpow (by positivity)) hn.le
      _ = ((3*B)*(A/M^(1/4 : ℝ)))*(1/(1-q)) := by ring
      _ ≤ ((3*B)*(A/M^(1/4 : ℝ)))*(4/3) := by
        apply mul_le_mul_of_nonneg_left _ (by dsimp [A]; positivity)
        exact (div_le_iff₀ hn).2 (by linarith)
      _ = _ := by ring
  have htotal : ‖W.F t‖ ≤ 24*B*A/M^(1/4 : ℝ) := by
    change ‖W.F t‖ ≤ 2*(4*A*(B/(M^(1/4 : ℝ)/2))+(3*B)*q^L/(1-q)) at hnorm
    calc
      _ ≤ _ := hnorm
      _ ≤ 2*(4*A*(B/(M^(1/4 : ℝ)/2))+3*B*A/M^(1/4 : ℝ)*(4/3)) := by linarith
      _ = _ := by ring
  have he : M^(1/5 : ℝ)/M^(1/4 : ℝ) = M^(-1/20 : ℝ) := by
    rw [div_eq_mul_inv, ← Real.rpow_neg hM₀.le, ← Real.rpow_add hM₀]
    norm_num
  calc
    _ ≤ 24*B*A/M^(1/4 : ℝ) := htotal
    _ ≤ 24*B*((4*β)^(1/5 : ℝ)*M^(1/5 : ℝ))/M^(1/4 : ℝ) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hweight (by positivity)) hm₄.le
    _ = 24*B*(4*β)^(1/5 : ℝ)*M^(-1/20 : ℝ) := by rw [← he]; ring


/-- Integer-base two-point probes decay geometrically in the larger index,
uniformly over the smaller index, including finitely many early rows. -/
theorem integer_estimates {β : ℝ} (W : FourierWitness β) (hβ : β ∈ G) :
    GoodProduct W → IntegerDifferenceSeparation β →
      ∀ b : ℕ, 2 ≤ b → ∀ h : ℤ, h ≠ 0 →
        ∃ C θ : ℝ, 0 ≤ C ∧ 0 < θ ∧ θ < 1 ∧
          ∀ m n : ℕ, 1 ≤ m → m < n →
            ‖W.F ((h : ℝ)*((b : ℝ)^n-(b : ℝ)^m))‖ ≤ C*θ^n := by
  intro hprod hsep b hb h hh
  obtain ⟨J0,hW⟩ := hprod
  obtain ⟨B,hB,hdecay⟩ := baseHat_decay
  have ha : 1 ≤ h.natAbs := Nat.one_le_iff_ne_zero.mpr (by simpa using hh)
  have ha' : (1 : ℝ) ≤ (h.natAbs : ℝ) := by exact_mod_cast ha
  obtain ⟨n₀,hn₀⟩ := hsep b hb h.natAbs ha
  have hb₂ : (2 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
  have hb₁ : (1 : ℝ) < (b : ℝ) := by linarith
  have hb₀ : (0 : ℝ) < (b : ℝ) := by linarith
  have hβ₀ : 0 < β := by linarith [hβ.1]
  let θ : ℝ := (b : ℝ)^(-1/20 : ℝ)
  have hθ₀ : 0 < θ := Real.rpow_pos_of_pos hb₀ _
  have hθ₁ : θ < 1 := by
    simpa only [θ, Real.rpow_zero] using
      (Real.rpow_lt_rpow_left_iff hb₁).2 (show (-1/20 : ℝ) < 0 by norm_num)
  let N := max n₀ 5
  let C₀ : ℝ := 24*B*(4*β)^(1/5 : ℝ)*(2 : ℝ)^(1/20 : ℝ)
  let C : ℝ := C₀ + (θ^N)⁻¹
  have hc₀ : 0 ≤ C₀ := by dsimp [C₀]; positivity
  have hc : 0 ≤ C := by dsimp [C]; positivity
  refine ⟨C,θ,hc,hθ₀,hθ₁,?_⟩
  intro m n hm hmn
  let M : ℝ := (h.natAbs : ℝ)*((b : ℝ)^n-(b : ℝ)^m)
  let t : ℝ := (h : ℝ)*((b : ℝ)^n-(b : ℝ)^m)
  by_cases hN : N ≤ n
  · have hpm : (b : ℝ)^m ≤ (b : ℝ)^n :=
      pow_le_pow_right₀ hb₁.le hmn.le
    have hpm' : (b : ℝ)^(m+1) ≤ (b : ℝ)^n :=
      pow_le_pow_right₀ hb₁.le (by omega)
    rw [pow_succ] at hpm'
    have hbnd : (b : ℝ)^n/2 ≤ M := by
      have hx : (b : ℝ)^n/2 ≤ (b : ℝ)^n-(b : ℝ)^m := by
        nlinarith [mul_le_mul_of_nonneg_left hb₂ (show 0 ≤ (b : ℝ)^m by positivity)]
      exact hx.trans (le_mul_of_one_le_left (sub_nonneg.mpr hpm) ha')
    have hn₅ : 5 ≤ n := (le_max_right _ _).trans hN
    have hx₅ : (32 : ℝ) ≤ (b : ℝ)^n := by
      calc
        _ = (2 : ℝ)^5 := by norm_num
        _ ≤ (b : ℝ)^5 := pow_le_pow_left₀ (by norm_num) hb₂ _
        _ ≤ _ := pow_le_pow_right₀ hb₁.le hn₅
    have hm₁₆ : 16 ≤ M := by linarith
    have hm₄ : (2 : ℝ) ≤ M^(1/4 : ℝ) := by
      have H := Real.rpow_le_rpow (by norm_num : 0 ≤ (16 : ℝ)) hm₁₆
        (by norm_num : 0 ≤ (1/4 : ℝ))
      have he : (16 : ℝ)^(1/4 : ℝ) = 2 := by
        rw [show (16 : ℝ) = (2 : ℝ)^4 by norm_num, ← Real.rpow_natCast_mul
          (by norm_num : 0 ≤ (2 : ℝ))]
        norm_num
      simpa only [he] using H
    have habs : |(h : ℝ)| = (h.natAbs : ℝ) := by
      by_cases hx : 0 ≤ h
      · rw [abs_of_nonneg (by exact_mod_cast hx)]
        simpa only [Int.cast_natCast] using congrArg (fun z : ℤ => (z : ℝ)) (Int.ofNat_natAbs_of_nonneg hx).symm
      · rw [abs_of_nonpos (by exact_mod_cast (show h ≤ 0 by omega))]
        simpa only [Int.cast_natCast, Int.cast_neg] using congrArg (fun z : ℤ => (z : ℝ)) (Int.ofNat_natAbs_of_nonpos (show h ≤ 0 by omega)).symm
    have ht : |t| = M := by dsimp [t,M]; rw [abs_mul,habs,abs_of_nonneg (sub_nonneg.mpr hpm)]
    have hhsep (J : ℕ) (σ : Fin (J+1) → Digit) :
        M^(1/4 : ℝ)/2 ≤ |t+patternFreq β σ| := by
      have H := integer_pattern_separation (β := β) b h n m
        (hn₀ n m ((le_max_left _ _).trans hN) hm hmn) σ
      change M^(1/4 : ℝ)-1 ≤ |t+patternFreq β σ| at H
      linarith
    have H := norm_fourier_le_integer_power (le_of_lt hβ.1) hW hB
      (show 1 ≤ M by linarith) ht hdecay hhsep
    have hrate : M^(-1/20 : ℝ) ≤ (2 : ℝ)^(1/20 : ℝ)*θ^n := by
      calc
        _ ≤ ((b : ℝ)^n/2)^(-1/20 : ℝ) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) hbnd (by norm_num)
        _ = _ := by
          have hnum : ((b : ℝ)^n)^(-1/20 : ℝ) = θ^n :=
            (Real.rpow_pow_comm hb₀.le _ _).symm
          have hden : (2 : ℝ)^(-1/20 : ℝ) = ((2 : ℝ)^(1/20 : ℝ))⁻¹ := by
            rw [show (-1/20 : ℝ) = -(1/20 : ℝ) by ring,
              Real.rpow_neg (by norm_num : 0 ≤ (2 : ℝ))]
          rw [Real.div_rpow (by positivity) (by norm_num : 0 ≤ (2 : ℝ)),hnum,hden,
            div_inv_eq_mul,mul_comm]
    calc
      ‖W.F t‖ ≤ (24*B*(4*β)^(1/5 : ℝ))*M^(-1/20 : ℝ) := H
      _ ≤ (24*B*(4*β)^(1/5 : ℝ))*((2 : ℝ)^(1/20 : ℝ)*θ^n) :=
        mul_le_mul_of_nonneg_left hrate (by positivity)
      _ = C₀*θ^n := by dsimp [C₀]; ring
      _ ≤ C*θ^n := mul_le_mul_of_nonneg_right
          (by dsimp [C]; linarith [show 0 ≤ (θ^N)⁻¹ by positivity]) (by positivity)
  · have hpow : θ^N ≤ θ^n := pow_le_pow_of_le_one hθ₀.le hθ₁.le (by omega)
    calc
      ‖W.F t‖ ≤ 1 := norm_fourier_le_one W t
      _ = (θ^N)⁻¹*θ^N := (inv_mul_cancel₀ (pow_ne_zero _ hθ₀.ne')).symm
      _ ≤ (θ^N)⁻¹*θ^n := mul_le_mul_of_nonneg_left hpow (by positivity)
      _ ≤ C*θ^n := mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) (by positivity)

end
end Agafonov.Wall1949
