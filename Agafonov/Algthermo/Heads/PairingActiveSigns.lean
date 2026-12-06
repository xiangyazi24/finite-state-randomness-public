module
public import Agafonov.Algthermo.Heads.PairingExcursionWeights
public import Agafonov.Algthermo.Heads.RejoiningWordMix
public import Agafonov.Algthermo.Heads.WeightedWordLaw
@[expose] public section

/-!
# Independent fair signs in the pairing excursion law

Unit positive and unit negative excursions have the same weight.
An auxiliary bit can therefore resample the sign of each such
excursion while preserving the weighted law of the whole word.
For the occupation bound in the three-head separation (§5), the
number of available signs usually exceeds a linear cutoff.
-/

namespace Agafonov.Algthermo.Heads

open scoped BigOperators ENNReal Classical

noncomputable section

/-- The two unit-displacement excursions supply one fair sign. -/
def pairingUnitExcursion (e : PairingExcursion) : Prop := e = .first 0 ∨ e = .second 0

/-- Resample a unit displacement with the auxiliary bit and
preserve every other excursion. -/
def pairingSignExchange : PairingExcursion × Fin 2 ≃ PairingExcursion × Fin 2 :=
  rejoiningWordPermutation (show PairingExcursion.first 0 ≠ .second 0 by decide)

/-- The resampling preserves each pair's excursion weight. -/
theorem pairingSignExchange_weight (p : PairingExcursion × Fin 2) :
    pairingExcursionWeight (pairingSignExchange p).1 = pairingExcursionWeight p.1 := by
  rcases p with ⟨e,b⟩
  change pairingExcursionWeight (rejoiningWordSwitch (.first 0) (.second 0) (e,b)).1 =
    pairingExcursionWeight e
  by_cases h₁ : e = .first 0
  · subst e
    fin_cases b <;> simp [rejoiningWordSwitch,pairingExcursionWeight_unit.1,pairingExcursionWeight_unit.2]
  · by_cases h₂ : e = .second 0
    · subst e
      fin_cases b <;> simp [rejoiningWordSwitch,pairingExcursionWeight_unit.1,pairingExcursionWeight_unit.2]
    · simp [rejoiningWordSwitch,h₁,h₂]

/-- At an active coordinate the resampled displacement is the fair sign
in integer form. At other coordinates the displacement is retained. -/
theorem pairingSignExchange_displacement (e : PairingExcursion) (b : Fin 2) :
    (pairingSignExchange (e,b)).1.displacement =
      if pairingUnitExcursion e then -1+2*(b.val : ℤ) else e.displacement := by
  change (rejoiningWordSwitch (.first 0) (.second 0) (e,b)).1.displacement = _
  by_cases h : pairingUnitExcursion e
  · rw [ite_eq_left h,rejoiningWord_weight PairingExcursion.displacement h]
    norm_num [PairingExcursion.displacement,PairingExcursion.firstFlags,PairingExcursion.secondFlags]
  · rw [ite_eq_right h]
    have h₁ : e ≠ .first 0 := fun he => h (Or.inl he)
    have h₂ : e ≠ .second 0 := fun he => h (Or.inr he)
    simp [rejoiningWordSwitch,h₁,h₂]

/-- The number of unit excursions in the sampled word. -/
def pairingSignCount {n : ℕ} (w : Fin n → PairingExcursion) : ℕ :=
  (Finset.univ.filter (fun i => pairingUnitExcursion (w i))).card

private theorem pairingSignCount_row :
    (∑' e, pairingExcursionWeight e*((2 : ℝ≥0∞)⁻¹)^(if pairingUnitExcursion e then 1 else 0)) =
      ENNReal.ofReal (7/8) := by
  let f := pairingExcursionWeight
  let r : ℝ≥0∞ := (2 : ℝ≥0∞)⁻¹
  let g (e : PairingExcursion) := f e*r^(if pairingUnitExcursion e then 1 else 0)
  let l (e : PairingExcursion) := if pairingUnitExcursion e then f e*r else 0
  have htwo : r = ENNReal.ofReal (1/2) := by
    unfold r
    rw [one_div,ENNReal.ofReal_inv_of_pos (by norm_num),ENNReal.ofReal_ofNat]
  have hl : (∑' e, l e) = ENNReal.ofReal (1/8) := by
    rw [tsum_eq_sum (s := ({PairingExcursion.first 0,PairingExcursion.second 0} : Finset PairingExcursion))]
    · rw [Finset.sum_pair (by decide)]
      simp only [l,f,pairingUnitExcursion,pairingExcursionWeight_unit.1,pairingExcursionWeight_unit.2,
        true_or,or_true,ite_true,htwo]
      rw [show (2 : ℝ≥0∞)⁻¹ = ENNReal.ofReal (1/2) from htwo,
        ← ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 1/2),
        ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ (1/2)^3),
        ← ENNReal.ofReal_add (by norm_num : (0 : ℝ) ≤ (1/2)^3*(1/2)) (by norm_num)]
      congr 1
      norm_num
    · intro e he
      have h : ¬ pairingUnitExcursion e := by simpa [pairingUnitExcursion] using he
      simp only [l,ite_eq_right h]
  have hg (e : PairingExcursion) : g e + l e = f e := by
    by_cases h : pairingUnitExcursion e
    · simp only [g,l,ite_eq_left h,pow_one,← mul_add]
      rw [htwo,← ENNReal.ofReal_add (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num),
        show (1/2 : ℝ)+1/2 = 1 by norm_num,ENNReal.ofReal_one,mul_one]
    · simp [g,l,h]
  have hsum := tsum_add (f := g) (g := l)
  rw [tsum_congr hg,pairingExcursionWeight_tsum,hl] at hsum
  have htop : (∑' e, g e) ≠ ∞ := by
    apply ne_top_of_le_ne_top ENNReal.one_ne_top
    calc
      _ ≤ (∑' e, g e)+ENNReal.ofReal (1/8) := le_self_add
      _ = _ := hsum.symm
  change (∑' e, g e) = _
  have hr := congrArg ENNReal.toReal hsum
  rw [ENNReal.toReal_add htop ENNReal.ofReal_ne_top,ENNReal.toReal_one,
    ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1/8)] at hr
  rw [← ENNReal.ofReal_toReal htop]
  congr 1
  linarith only [hr]

/-- Fewer than a sixteenth of the excursions supplying a fair sign
has exponentially small total product weight. -/
theorem pairingSignCount_lower_tail (n : ℕ) :
    (∑' w : Fin n → PairingExcursion, if pairingSignCount w < n/16
      then ∏ i, pairingExcursionWeight (w i) else 0) ≤ ENNReal.ofReal (Real.exp (-(n : ℝ)/16)) := by
  let K := n/16
  let r : ℝ≥0∞ := (2 : ℝ≥0∞)⁻¹
  let f (e : PairingExcursion) := pairingExcursionWeight e*r^(if pairingUnitExcursion e then 1 else 0)
  have hprod (w : Fin n → PairingExcursion) :
      (∏ i, f (w i)) = (∏ i, pairingExcursionWeight (w i))*r^pairingSignCount w := by
    simp only [f,Finset.prod_mul_distrib, pairingSignCount,Finset.card_filter,Finset.prod_pow_eq_pow_sum]
  calc
    _ ≤ ∑' w : Fin n → PairingExcursion, (∏ i, f (w i)) * (2 : ℝ≥0∞)^K := by
      apply tsum_le_tsum
      intro w
      change (if pairingSignCount w < K then ∏ i, pairingExcursionWeight (w i) else 0) ≤
        (∏ i, f (w i)) * (2 : ℝ≥0∞)^K
      rw [hprod,mul_assoc]
      by_cases h : pairingSignCount w < K
      · rw [ite_eq_left h,show r^pairingSignCount w = ((2 : ℝ≥0∞)^pairingSignCount w)⁻¹ by
          rw [← ENNReal.inv_pow]]
        have hp := pow_le_pow_right₀ (by norm_num : (1 : ℝ≥0∞) ≤ 2) h.le
        have hd : 1 ≤ ((2 : ℝ≥0∞)^pairingSignCount w)⁻¹*(2 : ℝ≥0∞)^K := by
          calc
            _ = ((2 : ℝ≥0∞)^pairingSignCount w)⁻¹*(2 : ℝ≥0∞)^pairingSignCount w := by
              rw [ENNReal.inv_mul_cancel (by positivity) (by simp)]
            _ ≤ _ := by gcongr
        conv_lhs => rw [← mul_one (∏ i, pairingExcursionWeight (w i))]
        gcongr
      · rw [ite_eq_right h]
        exact zero_le
    _ = (ENNReal.ofReal (7/8))^n*(2 : ℝ≥0∞)^K := by
      rw [ENNReal.tsum_mul_right,finiteWordWeights_tsum,pairingSignCount_row]
    _ ≤ _ := by
      have hreal : (7/8 : ℝ)^n*2^K ≤ Real.exp (-(n : ℝ)/16) := by
        have ha : (7/8 : ℝ) ≤ Real.exp (-1/8) := by linarith only [Real.add_one_le_exp (-1/8 : ℝ)]
        have hb : (2 : ℝ) ≤ Real.exp 1 := by linarith only [Real.add_one_le_exp (1 : ℝ)]
        have hK : (K : ℝ) ≤ (n : ℝ)/16 := by
          apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 16)).2
          exact_mod_cast (Nat.div_mul_le_self n 16)
        calc
          _ ≤ (Real.exp (-1/8))^n*(Real.exp 1)^K := by gcongr
          _ ≤ _ := by
            rw [← Real.exp_nat_mul,← Real.exp_nat_mul,← Real.exp_add]
            apply Real.exp_le_exp.mpr
            linarith only [hK]
      have H := ENNReal.ofReal_le_ofReal hreal
      rw [ENNReal.ofReal_mul (by positivity : 0 ≤ (7/8 : ℝ)^n),
        ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 7/8),
        ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 2),ENNReal.ofReal_ofNat] at H
      exact H

end
end Agafonov.Algthermo.Heads
