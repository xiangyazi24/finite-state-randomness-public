module
public import Agafonov.Algthermo.Heads.PairingAlarmCount
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
@[expose] public section

/-!
# Logarithmic growth of the power-of-two pair count

In the three-head separation (§4), the pair clock is at most linear
and, on dyadic cutoffs, at least linear divided by a logarithm.
The number of power-of-two opportunities therefore has the same
logarithmic growth as the physical clock.
-/

namespace Agafonov.Algthermo.Heads

open Algthermo Filter Topology

private theorem log_linear_over_nat_zero :
    Tendsto (fun j : ℕ => Real.log (2*(3*(j : ℝ)+1))/(j : ℝ)) atTop (𝓝 0) := by
  have ht : Tendsto (fun j : ℕ => (j : ℝ)+1) atTop atTop :=
    tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop
  have hz : Tendsto (fun j : ℕ => Real.log ((j : ℝ)+1)/(j : ℝ)) atTop (𝓝 0) := by
    convert (Real.tendsto_pow_log_div_mul_add_atTop 1 (-1) 1 one_ne_zero).comp ht using 1
    funext j
    dsimp only [Function.comp_apply]
    rw [pow_one,one_mul,show (j : ℝ)+1+(-1) = j by ring]
  have hconst : Tendsto (fun j : ℕ => Real.log 6/(j : ℝ)) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat _
  have hsum : Tendsto (fun j : ℕ =>
      (Real.log 6+Real.log ((j : ℝ)+1))/(j : ℝ)) atTop (𝓝 0) := by
    simpa only [← add_div,zero_add] using hconst.add hz
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
  · exact Eventually.of_forall (fun j => div_nonneg
      (Real.log_nonneg (by nlinarith only [Nat.cast_nonneg (α := ℝ) j])) (Nat.cast_nonneg _))
  · exact Eventually.of_forall (fun j => by
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
      rw [← Real.log_mul (by norm_num : (6 : ℝ) ≠ 0) (by positivity)]
      exact Real.log_le_log (by positivity) (by nlinarith))

private theorem dyadic_pair_log_lower (A B : ℕ → Fin 2) (j : ℕ)
    (hcount : 2^j/(3*j+1) ≤ (pairingRun A B (2^j)).2.2)
    (hsmall : 3*j+1 ≤ 2^j) :
    (j : ℝ)*Real.log 2-Real.log (2*(3*(j : ℝ)+1)) ≤
      Real.log ((pairingRun A B (2^j)).2.2 : ℝ) := by
  let C := (pairingRun A B (2^j)).2.2
  let d := 3*j+1
  let M := (2 : ℕ)^j
  have hq : 1 ≤ M/d := (Nat.le_div_iff_mul_le (by dsimp [d]; omega)).mpr (by simpa)
  have hC : 0 < C := hq.trans hcount
  have hd := Nat.mod_add_div M d
  have hr := Nat.mod_lt M (show 0 < d by dsimp [d]; omega)
  have hmul : (2 : ℕ)^j ≤ 2*(3*j+1)*C := by
    change M ≤ 2*d*C
    have h₁ := Nat.mul_le_mul_left d (show M/d ≤ C from hcount)
    have h₂ := Nat.mul_le_mul_left d (show 1 ≤ C from hC)
    calc
      M ≤ d*(M/d)+d := by omega
      _ ≤ d*C+d*C := by simpa using Nat.add_le_add h₁ h₂
      _ = _ := by ring
  have hreal : (2 : ℝ)^j ≤ (2*(3*(j : ℝ)+1))*(C : ℝ) := by exact_mod_cast hmul
  have H := Real.log_le_log (by positivity : 0 < (2 : ℝ)^j) hreal
  rw [Real.log_pow,Real.log_mul (by positivity) (Nat.cast_ne_zero.mpr hC.ne')] at H
  linarith

private theorem dyadic_linear_eventually : ∀ᶠ j : ℕ in atTop, 3*j+1 ≤ 2^j := by
  apply eventually_atTop.mpr
  refine ⟨4,fun j hj => ?_⟩
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hj
  induction k with
  | zero => decide
  | succ k ih =>
    rw [show 4+(k+1)=4+k+1 by omega,pow_succ]
    omega

private theorem opportunity_log_bounds (A B : ℕ → Fin 2) (n : ℕ)
    (hp : 0 < (pairingRun A B n).2.2) :
    let m := retained (pairingMaskTime A B) (n+2)
    let C := (pairingRun A B n).2.2
    Real.log (C : ℝ) ≤ (m : ℝ)*Real.log 2 ∧
      (m : ℝ)*Real.log 2 ≤ Real.log (n : ℝ)+Real.log 2 := by
  intro m C
  have he : m = Nat.log 2 C+1 := by
    have h := pairingMask_count_rounds A B n
    exact h.trans (ite_eq_right hp.ne')
  have h₁ : (C : ℝ) ≤ (2 : ℝ)^(Nat.log 2 C+1) := by
    exact_mod_cast (Nat.lt_pow_succ_log_self (by decide : 1 < 2) C).le
  have h₂ : (2 : ℝ)^(Nat.log 2 C) ≤ (C : ℝ) := by exact_mod_cast Nat.pow_log_le_self 2 hp.ne'
  have h₃ : (C : ℝ) ≤ n := by exact_mod_cast (pairingClock_le A B n).2.2
  have hlow := Real.log_le_log (Nat.cast_pos.mpr hp) h₁
  have hhigh := Real.log_le_log (by positivity : 0 < (2 : ℝ)^Nat.log 2 C) (h₂.trans h₃)
  rw [Real.log_pow] at hlow hhigh
  rw [he,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
  push_cast at hlow
  exact ⟨by simpa only [add_mul,one_mul] using hlow,add_le_add_left hhigh _⟩

/-- The total opportunity count, multiplied by the gain per alarm,
has unit logarithmic rate before the fair mask thinning. -/
theorem pairingMask_log_rate (A B : ℕ → Fin 2)
    (hdyadic : ∀ᶠ j : ℕ in atTop, (2 : ℕ)^j/(3*j+1) ≤ (pairingRun A B (2^j)).2.2) :
    Tendsto (fun n : ℕ => (retained (pairingMaskTime A B) (n+2) : ℝ)*Real.log 2 /
      Real.log (n : ℝ)) atTop (𝓝 1) := by
  have hlog₂ := Real.log_pos (by norm_num : 1 < (2 : ℝ))
  have hphase : Tendsto (fun n : ℕ => Nat.log 2 n) atTop atTop := by
    apply tendsto_atTop.2
    intro k
    filter_upwards [eventually_ge_atTop ((2 : ℕ)^k)] with n hn
    exact (Nat.le_log_iff_pow_le (by decide : 1 < 2)
      ((Nat.two_pow_pos k).trans_le hn).ne').mpr hn
  have hzero : Tendsto (fun n : ℕ => Real.log 2/Real.log (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  apply tendsto_order.2
  constructor
  · intro a ha
    let ε := (1-a)/3
    have hε : 0 < ε := by dsimp [ε]; linarith
    have hsmall := hphase.eventually ((tendsto_order.1 log_linear_over_nat_zero).2 (ε*Real.log 2)
      (mul_pos hε hlog₂))
    filter_upwards [hphase.eventually hdyadic,hphase.eventually dyadic_linear_eventually,
      hphase.eventually (eventually_ge_atTop (1 : ℕ)),hsmall,
      (tendsto_order.1 hzero).2 ε hε,eventually_ge_atTop (2 : ℕ)] with n hn hd hn₁ hs hz hn₂
    let j := Nat.log 2 n
    have hnl := Nat.pow_log_le_self 2 (by omega : n ≠ 0)
    have hnu := Nat.lt_pow_succ_log_self (by decide : 1 < 2) n
    have hnlog : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
    have hcountMono : Monotone (fun m => (pairingRun A B m).2.2) := by
      apply monotone_nat_of_le_succ
      intro m
      rw [pairingCount_succ]
      exact Nat.le_add_right _ _
    have hC : 0 < (pairingRun A B (2^j)).2.2 :=
      ((Nat.le_div_iff_mul_le (by omega : 0 < 3*j+1)).mpr (by simpa using hd)).trans hn
    have hC' := hC.trans_le (hcountMono hnl)
    have hlow := (opportunity_log_bounds A B n hC').1
    have hdy := dyadic_pair_log_lower A B j hn hd
    have hmono := Real.log_le_log (Nat.cast_pos.mpr hC) (Nat.cast_le.mpr (hcountMono hnl))
    have hlo : (j : ℝ)*Real.log 2 ≤ Real.log (n : ℝ) := by
      have h := Real.log_le_log (by positivity : 0 < (2 : ℝ)^j)
        (by exact_mod_cast hnl : (2 : ℝ)^j ≤ (n : ℝ))
      rwa [Real.log_pow] at h
    have hhi : Real.log (n : ℝ) ≤ ((j : ℝ)+1)*Real.log 2 := by
      have h := Real.log_le_log (by positivity : 0 < (n : ℝ)) (by exact_mod_cast hnu.le :
        (n : ℝ) ≤ (2 : ℝ)^(j+1))
      rwa [Real.log_pow,Nat.cast_add,Nat.cast_one] at h
    have he : Real.log (2*(3*(j : ℝ)+1)) < ε*Real.log (n : ℝ) := by
      have H := (div_lt_iff₀ (Nat.cast_pos.mpr (Nat.succ_le_iff.mp hn₁))).mp hs
      exact H.trans_le (by
        rw [mul_assoc,mul_comm (Real.log 2)]
        exact mul_le_mul_of_nonneg_left hlo hε.le)
    have hconst := (div_lt_iff₀ hnlog).mp hz
    apply (lt_div_iff₀ hnlog).2
    have ha' : a < 1-2*ε := by dsimp [ε]; linarith
    nlinarith only [hhi,hdy,hmono,hlow,he,hconst,mul_lt_mul_of_pos_right ha' hnlog]
  · intro a ha
    have hε : 0 < a-1 := sub_pos.mpr ha
    filter_upwards [hphase.eventually hdyadic,hphase.eventually dyadic_linear_eventually,
      (tendsto_order.1 hzero).2 (a-1) hε,eventually_ge_atTop (2 : ℕ)] with n hn hd hz hn₂
    let j := Nat.log 2 n
    have hC : 0 < (pairingRun A B (2^j)).2.2 :=
      ((Nat.le_div_iff_mul_le (by omega : 0 < 3*j+1)).mpr (by simpa using hd)).trans hn
    have hcountMono : Monotone (fun m => (pairingRun A B m).2.2) := by
      apply monotone_nat_of_le_succ
      intro m
      rw [pairingCount_succ]
      exact Nat.le_add_right _ _
    have hC' := hC.trans_le (hcountMono (Nat.pow_log_le_self 2 (by omega : n ≠ 0)))
    have H := (opportunity_log_bounds A B n hC').2
    have hnlog : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
    apply (div_lt_iff₀ hnlog).2
    have H' := (div_lt_iff₀ hnlog).mp hz
    linarith only [H,H']

end Agafonov.Algthermo.Heads
