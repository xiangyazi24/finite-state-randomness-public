module
public import Agafonov.MultiheadHierarchyDirectionAssembly
public import Mathlib.Data.Finset.Max
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
@[expose] public section

/-!
# Bounded inverse corridors for the finite-state hierarchy

This is the quantitative finite-slope step in Theorem 5.1 of
Huang, Li, Lutz, and Lutz, *Multi-Head Finite-State Dimension*.
Only the observed part of the inverse closure, namely coordinates
at most the block endpoint, is covered by the finite slope box.
-/

namespace Agafonov

open scoped BigOperators
open MultiheadSequenceMap
open MultiheadHierarchySlopes
open MultiheadHierarchyDirection
open MultiheadHierarchyDirectionAssembly

noncomputable section

/-- The least multiplicity threshold for one initial and one inverse
direction. Existence is the Archimedean cutoff proved in the slope module. -/
private def inverseExponentCutoff {h : ℕ}
    (P : PrimeSchedule h) (d : ℕ) (j l : Fin h) : ℕ :=
  Nat.find
    (existsSlopeCutoff P.schedule.period
      (P.schedule.rate j) (P.schedule.rate l) d
      (P.schedule.rate_pos j) (P.schedule.rate_pos l)
      (P.schedule.rate_lt l))

private theorem inverseExponentCutoff_spec {h : ℕ}
    (P : PrimeSchedule h) (d : ℕ) (j l : Fin h) :
    (2 : ℚ) <
      ((P.schedule.rate j : ℚ) / (P.schedule.period : ℚ)) ^ d *
        ((P.schedule.period : ℚ) / (P.schedule.rate l : ℚ)) ^
          (inverseExponentCutoff P d j l + 1) := by
  unfold inverseExponentCutoff
  exact Nat.find_spec
    (existsSlopeCutoff P.schedule.period
      (P.schedule.rate j) (P.schedule.rate l) d
      (P.schedule.rate_pos j) (P.schedule.rate_pos l)
      (P.schedule.rate_lt l))

/-- The maximum of the least cutoffs over every ordered pair of
initial and inverse directions. The empty maximum is zero. -/
private def inverseExponentBound {h : ℕ}
    (P : PrimeSchedule h) (d : ℕ) : ℕ :=
  Finset.univ.sup (fun j : Fin h =>
    Finset.univ.sup (fun l : Fin h =>
      inverseExponentCutoff P d j l))

private theorem inverseExponentCutoff_le_bound {h : ℕ}
    (P : PrimeSchedule h) (d : ℕ) (j l : Fin h) :
    inverseExponentCutoff P d j l ≤ inverseExponentBound P d := by
  unfold inverseExponentBound
  exact le_trans
    (Finset.le_sup
      (f := fun l : Fin h => inverseExponentCutoff P d j l)
      (Finset.mem_univ l))
    (Finset.le_sup
      (f := fun i : Fin h =>
        Finset.univ.sup (fun l : Fin h => inverseExponentCutoff P d i l))
      (Finset.mem_univ j))

/-- The common maximum cutoff works for every pair of directions. -/
private theorem inverseExponentBound_spec {h : ℕ}
    (P : PrimeSchedule h) (d : ℕ) (j l : Fin h) :
    (2 : ℚ) <
      ((P.schedule.rate j : ℚ) / (P.schedule.period : ℚ)) ^ d *
        ((P.schedule.period : ℚ) / (P.schedule.rate l : ℚ)) ^
          (inverseExponentBound P d + 1) := by
  let cutoff := inverseExponentCutoff P d j l
  let bound := inverseExponentBound P d
  let rho : ℚ :=
    (P.schedule.period : ℚ) / (P.schedule.rate l : ℚ)
  have hcutoff : cutoff ≤ bound :=
    inverseExponentCutoff_le_bound P d j l
  have hden : (0 : ℚ) < (P.schedule.rate l : ℚ) := by
    exact_mod_cast P.schedule.rate_pos l
  have hnum :
      (P.schedule.rate l : ℚ) < (P.schedule.period : ℚ) := by
    exact_mod_cast P.schedule.rate_lt l
  have hrho : (1 : ℚ) < rho := by
    dsimp [rho]
    exact (lt_div_iff₀ hden).2
      (by simpa only [one_mul] using hnum)
  have hrhononneg : (0 : ℚ) ≤ rho :=
    le_trans (by norm_num) hrho.le
  have hmore : (1 : ℚ) ≤ rho ^ (bound - cutoff) :=
    one_le_pow₀ hrho.le
  have hpow :
      rho ^ (cutoff + 1) ≤ rho ^ (bound + 1) := by
    calc
      rho ^ (cutoff + 1) =
          rho ^ (cutoff + 1) * 1 := (mul_one _).symm
      _ ≤ rho ^ (cutoff + 1) * rho ^ (bound - cutoff) :=
        mul_le_mul_of_nonneg_left hmore
          (pow_nonneg hrhononneg _)
      _ = rho ^ ((cutoff + 1) + (bound - cutoff)) :=
        (pow_add _ _ _).symm
      _ = rho ^ (bound + 1) := by
        congr 1
        omega
  have hcut :
      (2 : ℚ) <
        ((P.schedule.rate j : ℚ) / (P.schedule.period : ℚ)) ^ d *
          rho ^ (cutoff + 1) := by
    simpa [rho, cutoff] using
      inverseExponentCutoff_spec P d j l
  have hfirst_nonneg :
      (0 : ℚ) ≤
        ((P.schedule.rate j : ℚ) / (P.schedule.period : ℚ)) ^ d := by
    apply pow_nonneg
    exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  calc
    (2 : ℚ) <
        ((P.schedule.rate j : ℚ) / (P.schedule.period : ℚ)) ^ d *
          rho ^ (cutoff + 1) := hcut
    _ ≤
        ((P.schedule.rate j : ℚ) / (P.schedule.period : ℚ)) ^ d *
          rho ^ (bound + 1) :=
      mul_le_mul_of_nonneg_left hpow hfirst_nonneg

/-- If one inverse multiplicity exceeds the common cutoff, the
corresponding formal slope is already larger than two. -/
private theorem formalSlope_large_of_large_multiplicity
    {h : ℕ} (P : PrimeSchedule h) (d : ℕ)
    (j l : Fin h) (e : ℕ) (a : Fin h → ℕ)
    (he : e ≤ d) (ha : inverseExponentBound P d < a l) :
    (2 : ℚ) < formalSlope P.schedule.period P.schedule.rate j e a := by
  classical
  let alpha : ℚ :=
    (P.schedule.rate j : ℚ) / (P.schedule.period : ℚ)
  let rho : ℚ :=
    (P.schedule.period : ℚ) / (P.schedule.rate l : ℚ)
  let factors : Fin h → ℚ :=
    fun i => ((P.schedule.period : ℚ) / (P.schedule.rate i : ℚ)) ^ (a i)
  have hpq : (0 : ℚ) < (P.schedule.period : ℚ) := by
    exact_mod_cast P.schedule.period_pos
  have hjq : (0 : ℚ) < (P.schedule.rate j : ℚ) := by
    exact_mod_cast P.schedule.rate_pos j
  have hαpos : (0 : ℚ) < alpha := by
    dsimp [alpha]
    exact div_pos hjq hpq
  have hjlt :
      (P.schedule.rate j : ℚ) < (P.schedule.period : ℚ) := by
    exact_mod_cast P.schedule.rate_lt j
  have hαlt : alpha < 1 := by
    dsimp [alpha]
    apply (div_lt_iff₀ hpq).2
    simpa only [one_mul] using hjlt
  have hden : (0 : ℚ) < (P.schedule.rate l : ℚ) := by
    exact_mod_cast P.schedule.rate_pos l
  have hnum :
      (P.schedule.rate l : ℚ) < (P.schedule.period : ℚ) := by
    exact_mod_cast P.schedule.rate_lt l
  have hrho : (1 : ℚ) < rho := by
    dsimp [rho]
    exact (lt_div_iff₀ hden).2
      (by simpa only [one_mul] using hnum)
  have hrhononneg : (0 : ℚ) ≤ rho :=
    le_trans (by norm_num) hrho.le
  have hpow_le_one : ∀ m : ℕ, alpha ^ m ≤ 1 := by
    intro m
    induction m with
    | zero =>
        simp
    | succ m ih =>
        rw [pow_succ]
        calc
          alpha ^ m * alpha ≤ 1 * alpha :=
            mul_le_mul_of_nonneg_right ih hαpos.le
          _ ≤ 1 * 1 :=
            mul_le_mul_of_nonneg_left hαlt.le (by norm_num)
          _ = 1 := by norm_num
  have hpowAlpha : alpha ^ d ≤ alpha ^ e := by
    calc
      alpha ^ d = alpha ^ (e + (d - e)) := by
        congr 1
        omega
      _ = alpha ^ e * alpha ^ (d - e) := by
        rw [pow_add]
      _ ≤ alpha ^ e * 1 :=
        mul_le_mul_of_nonneg_left (hpow_le_one _)
          (pow_nonneg hαpos.le _)
      _ = alpha ^ e := by rw [mul_one]
  have hK : inverseExponentBound P d + 1 ≤ a l := by
    omega
  have hmore :
      (1 : ℚ) ≤ rho ^ (a l - (inverseExponentBound P d + 1)) :=
    one_le_pow₀ hrho.le
  have hpowRho :
      rho ^ (inverseExponentBound P d + 1) ≤ rho ^ (a l) := by
    calc
      rho ^ (inverseExponentBound P d + 1) =
          rho ^ (inverseExponentBound P d + 1) * 1 :=
        (mul_one _).symm
      _ ≤ rho ^ (inverseExponentBound P d + 1) *
          rho ^ (a l - (inverseExponentBound P d + 1)) :=
        mul_le_mul_of_nonneg_left hmore
          (pow_nonneg hrhononneg _)
      _ = rho ^ ((inverseExponentBound P d + 1) +
          (a l - (inverseExponentBound P d + 1))) :=
        (pow_add _ _ _).symm
      _ = rho ^ (a l) := by
        congr 1
        omega
  have hratio : ∀ i : Fin h,
      (1 : ℚ) ≤
        (P.schedule.period : ℚ) / (P.schedule.rate i : ℚ) := by
    intro i
    have hdeni : (0 : ℚ) < (P.schedule.rate i : ℚ) := by
      exact_mod_cast P.schedule.rate_pos i
    have hnumi :
        (P.schedule.rate i : ℚ) < (P.schedule.period : ℚ) := by
      exact_mod_cast P.schedule.rate_lt i
    apply (le_div_iff₀ hdeni).2
    simpa only [one_mul] using hnumi.le
  have hrest :
      (1 : ℚ) ≤ ∏ i ∈ Finset.univ.erase l, factors i := by
    apply Finset.prod_induction _ (fun z : ℚ => (1 : ℚ) ≤ z)
    · intro u v hu hv
      exact one_le_mul_of_one_le_of_one_le hu hv
    · exact le_rfl
    · intro i _
      exact one_le_pow₀ (hratio i)
  have hsplit := Finset.mul_prod_erase
    Finset.univ factors (Finset.mem_univ l)
  have hfactor_nonneg : (0 : ℚ) ≤ factors l := by
    dsimp [factors]
    apply pow_nonneg
    exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hprod :
      rho ^ (a l) ≤ ∏ i : Fin h, factors i := by
    calc
      rho ^ (a l) = factors l := rfl
      _ = factors l * 1 := (mul_one _).symm
      _ ≤ factors l * ∏ i ∈ Finset.univ.erase l, factors i :=
        mul_le_mul_of_nonneg_left hrest hfactor_nonneg
      _ = ∏ i : Fin h, factors i := hsplit
  have hlargeProduct :
      alpha ^ d * rho ^ (inverseExponentBound P d + 1) ≤
        alpha ^ e * ∏ i : Fin h, factors i := by
    calc
      alpha ^ d * rho ^ (inverseExponentBound P d + 1) ≤
          alpha ^ e * rho ^ (inverseExponentBound P d + 1) :=
        mul_le_mul_of_nonneg_right hpowAlpha
          (pow_nonneg hrhononneg _)
      _ ≤ alpha ^ e * ∏ i : Fin h, factors i :=
        mul_le_mul_of_nonneg_left (hpowRho.trans hprod) (pow_nonneg hαpos.le _)
  have hcut :
      (2 : ℚ) < alpha ^ d * rho ^ (inverseExponentBound P d + 1) := by
    simpa [alpha, rho] using inverseExponentBound_spec P d j l
  calc
    (2 : ℚ) < alpha ^ d * rho ^ (inverseExponentBound P d + 1) := hcut
    _ ≤ alpha ^ e * ∏ i : Fin h, factors i := hlargeProduct
    _ = formalSlope P.schedule.period P.schedule.rate j e a := by
      simp [alpha, factors, formalSlope]

/-- Every observed coordinate in an inverse closure belongs to one
corridor from a finite, direction-uniform formal-slope box. -/
theorem bounded_inverse_corridors {h : ℕ}
    (P : PrimeSchedule h) (d : ℕ) :
    ∃ K : ℕ, ∀ (j : Fin h) (b n : ℕ) (gamma : ℚ),
      (1 / 2 : ℚ) < gamma →
      gamma * (n : ℚ) < (b : ℚ) →
      0 < n →
      ∀ x : ℕ, x ≤ n →
        x ∈ inverseClosure P.schedule.period P.schedule.rate
          j d b n →
        ∃ tau ∈ boundedSlopeValues P.schedule.period
          P.schedule.rate j d K,
          x ∈ formalCorridor gamma tau n := by
  classical
  let K := inverseExponentBound P d
  refine ⟨K, ?_⟩
  intro j b n gamma hgamma hfloor hn x hxn hclosure
  obtain ⟨e, a, he, hcorr⟩ :=
    inverseClosure_formalSlope
      P.schedule.period P.schedule.rate
      P.schedule.period_pos P.schedule.rate_pos
      j d b n gamma hfloor x hclosure
  let tau := formalSlope P.schedule.period P.schedule.rate j e a
  have hcorr' : x ∈ formalCorridor gamma tau n := by
    simpa [tau] using hcorr
  have htaupos : (0 : ℚ) < tau := by
    dsimp [tau]
    exact formalSlope_pos P.schedule.period P.schedule.rate j e a
      P.schedule.period_pos P.schedule.rate_pos
  have hnq : (0 : ℚ) < (n : ℚ) := by
    exact_mod_cast hn
  have hxnq : (x : ℚ) ≤ (n : ℚ) := by
    exact_mod_cast hxn
  have hprodlt : gamma * tau < 1 := by
    have hmul : gamma * tau * (n : ℚ) < (n : ℚ) :=
      lt_of_lt_of_le hcorr'.1 hxnq
    exact lt_of_mul_lt_mul_right (by simpa only [one_mul] using hmul) hnq.le
  have htauless : tau < 2 := by
    by_contra hnot
    have htwo : (2 : ℚ) ≤ tau := le_of_not_gt hnot
    have hone : (1 : ℚ) ≤ (1 / 2 : ℚ) * tau := by
      calc
        (1 : ℚ) = (1 / 2 : ℚ) * 2 := by norm_num
        _ ≤ (1 / 2 : ℚ) * tau :=
          mul_le_mul_of_nonneg_left htwo (by norm_num)
    have hstrict :
        (1 / 2 : ℚ) * tau < gamma * tau :=
      mul_lt_mul_of_pos_right hgamma htaupos
    linarith
  have ha : ∀ l : Fin h, a l ≤ K := by
    intro l
    by_contra hnot
    have hlarge : K < a l := Nat.lt_of_not_ge hnot
    have hlargeSlope :=
      formalSlope_large_of_large_multiplicity P d j l e a he
        (by simpa [K] using hlarge)
    have hlargeTau : (2 : ℚ) < tau := by
      simpa [tau] using hlargeSlope
    linarith
  have hmem :=
    formalSlope_mem_finiteSlopeValues
      P.schedule.period P.schedule.rate j d K e a he ha
  have hbounded :
      tau ∈ boundedSlopeValues P.schedule.period P.schedule.rate j d K := by
    change tau ∈
      (finiteSlopeValues P.schedule.period P.schedule.rate j d K).filter
        (fun z => z ≤ 2)
    exact Finset.mem_filter.mpr
      ⟨by simpa [tau] using hmem, htauless.le⟩
  exact ⟨tau, hbounded, hcorr'⟩

end
end Agafonov
