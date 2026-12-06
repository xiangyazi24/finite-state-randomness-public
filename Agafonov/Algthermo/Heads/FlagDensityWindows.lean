module
public import Agafonov.Algthermo.Heads.FairFlagWindows
public import Agafonov.Algthermo.Heads.FlagLagGeometry
public import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
@[expose] public section

/-!
# Uniform lower flag counts in short windows

The flag-and-copy construction of *Selection-based multi-head
Kamae–Weiss* (§3.7.2) uses backward windows containing a prescribed
number of set flags. In a dyadic physical era, all short windows
simultaneously have positive density almost surely.
-/

namespace Agafonov.Algthermo.Heads

open Algthermo Filter MeasureTheory
open scoped BigOperators ENNReal Classical

noncomputable section

private theorem rank_shift (P : ℕ → Prop) (a d : ℕ) :
    retained P (a+d) = retained P a + retained (fun i => P (a+i)) d := by
  induction d with
  | zero => simp [retained]
  | succ d ih =>
    rw [show a+(d+1) = (a+d)+1 by omega, retained_succ, retained_succ, ih]
    by_cases h : P (a+d) <;> simp [h,Nat.add_assoc]

private theorem exp_one_less_half : Real.exp (-4) < (1/2 : ℝ) := by
  rw [Real.exp_neg]
  have h : (2 : ℝ) < Real.exp 4 := by linarith [Real.add_one_le_exp 4]
  rw [← one_div]
  exact one_div_lt_one_div_of_lt (by norm_num) h

private theorem dyadic_window_summable (C : ℕ) :
    Summable (fun j : ℕ => ((2 : ℝ)^(j+C)+1)*2*Real.exp (-4*((j : ℝ)+1))) := by
  let r := 2*Real.exp (-4)
  have hr : ‖r‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (by dsimp [r]; positivity)]
    dsimp [r]
    linarith only [exp_one_less_half]
  have hs := (summable_geometric_of_norm_lt_one hr).mul_left (2*((2 : ℝ)^C+1)*Real.exp (-4))
  apply Summable.of_nonneg_of_le (fun j => by positivity) ?_ hs
  intro j
  have hp : (1 : ℝ) ≤ 2^j := one_le_pow₀ (by norm_num)
  have he : Real.exp (-4*((j : ℝ)+1)) = Real.exp (-4)*(Real.exp (-4))^j := by
    rw [show -4*((j : ℝ)+1) = -4+(j : ℝ)*(-4) by ring,Real.exp_add,Real.exp_nat_mul]
  rw [he,pow_add]
  dsimp only [r]
  rw [mul_pow]
  have hb : (2 : ℝ)^j * 2^C+1 ≤ (2^C+1)*2^j := by nlinarith only [hp]
  calc
    _ ≤ ((2 : ℝ)^C+1)*2^j*2*(Real.exp (-4)*(Real.exp (-4))^j) := by gcongr
    _ = _ := by ring

/-- At almost every flag tape, every window of length `192*(j+1)`
ending before the prescribed dyadic horizon has a quarter set flags,
simultaneously for all sufficiently large scales `j`. -/
theorem fairFlags_ae_short_density {I : Type*} [DecidableEq I]
    (addr : ℕ → I) (ha : Function.Injective addr) (C : ℕ) :
    ∀ᵐ x ∂(fairRootLaw I), ∀ᶠ j : ℕ in atTop,
      ∀ a, a+192*(j+1) ≤ 2^(j+C) →
        let R := retained (fun i => x (addr i) = 1)
        192*(j+1) ≤ 4*(R (a+192*(j+1))-R a) := by
  let W (j : ℕ) := 192*(j+1)
  let D (j : ℕ) := 2^(j+C)
  let E (j : ℕ) : Set (I → Fin 2) :=
    {x | ∃ a < D j+1,
      (retained (fun i => x (addr (a+i)) = 1) (W j) : ℝ) < ((W j : ℕ) : ℝ)/4}
  have hbound (j : ℕ) : fairRootLaw I (E j) ≤
      ENNReal.ofReal (((2 : ℝ)^(j+C)+1)*2*Real.exp (-4*((j : ℝ)+1))) := by
    let F (a : Fin (D j+1)) : Set (I → Fin 2) :=
      {x | (retained (fun i => x (addr (a.val+i)) = 1) (W j) : ℝ) < ((W j : ℕ) : ℝ)/4}
    have he : E j = ⋃ a, F a := by
      ext x
      constructor
      · rintro ⟨a,ha,hx⟩
        exact Set.mem_iUnion.mpr ⟨⟨a,ha⟩,hx⟩
      · intro hx
        obtain ⟨a,ha⟩ := Set.mem_iUnion.mp hx
        exact ⟨a.val,a.isLt,ha⟩
    have hfiber (a : Fin (D j+1)) : fairRootLaw I (F a) ≤
        ENNReal.ofReal (2*Real.exp (-4*((j : ℝ)+1))) := by
      have H := fairFlagWindow_lower_tail addr ha a.val (W j) (by dsimp [W]; omega)
      convert H using 3
      dsimp [W]
      push_cast
      ring_nf
    rw [he]
    calc
      _ ≤ ∑ a, fairRootLaw I (F a) := measure_iUnion_fintype_le _ _
      _ ≤ ∑ _a : Fin (D j+1), ENNReal.ofReal (2*Real.exp (-4*((j : ℝ)+1))) :=
        Finset.sum_le_sum (fun a _ => hfiber a)
      _ = _ := by
        simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
        rw [← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (by positivity)]
        congr 1
        dsimp [D]
        push_cast
        ring
  have hsum : (∑' j, fairRootLaw I (E j)) ≠ ∞ :=
    ne_top_of_le_ne_top (dyadic_window_summable C).tsum_ofReal_ne_top
      (tsum_le_tsum hbound)
  filter_upwards [ae_eventually_notMem (μ := fairRootLaw I) hsum] with x hx
  filter_upwards [hx] with j hj
  intro a ha
  let R := retained (fun i => x (addr i) = 1)
  change W j ≤ 4*(R (a+W j)-R a)
  have h := rank_shift (fun i => x (addr i) = 1) a (W j)
  change R (a+W j) = R a+_ at h
  rw [h,Nat.add_sub_cancel_left]
  have ha' : a+W j ≤ D j := ha
  have ha₀ : a < D j+1 := Nat.lt_succ_of_le ((Nat.le_add_right a (W j)).trans ha')
  have h' := le_of_not_gt (show ¬ (retained (fun i => x (addr (a+i)) = 1) (W j) : ℝ) <
      ((W j : ℕ) : ℝ)/4 from fun hbad => hj ⟨a,ha₀,hbad⟩)
  have h'' := (div_le_iff₀ (by norm_num : (0 : ℝ) < 4)).mp h'
  exact_mod_cast (show ((W j : ℕ) : ℝ) ≤ 4*
    (retained (fun i => x (addr (a+i)) = 1) (W j) : ℝ) by linarith)

end
end Agafonov.Algthermo.Heads
