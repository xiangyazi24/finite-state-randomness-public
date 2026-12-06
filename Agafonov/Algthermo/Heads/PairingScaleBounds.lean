module
public import Agafonov.Algthermo.Heads.PairingPhysicalStrips
public import Agafonov.Algthermo.Heads.PairingFiniteHorizons
@[expose] public section

/-!
# Sublinear contact constants at the pairing scales

At block width one eighth power of the horizon, the pairing
walk's strip counts and range give a sublinear number of old
read-window contacts. The integral scales in the adaptive
three-head separation (§§5, 7) are powers of four.
-/

namespace Agafonov.Algthermo.Heads

open Filter Topology

noncomputable section

/-- Stride selected for the occupation bound at level j. -/
def pairingGridStride (j : ℕ) : ℕ := (pairingGridWidth j)^3

/-- Physical lag envelope through the next selected horizon. -/
def pairingGridRange (j : ℕ) : ℕ := 64*(8*j+1)*(pairingGridWidth j)^4+1

/-- The count bound for one cursor tracker at the selected scale. -/
def pairingGridContactBound (j : ℕ) : ℝ :=
  let L := pairingGridWidth j
  let w := L+1
  let d := pairingGridStride j
  let R := pairingGridRange j
  2*pairingStrideBandBound d w*(pairingGridHorizon j : ℝ)+
    ((R/(2*w)+1 : ℕ) : ℝ)*(d : ℝ)*(8*((8*j : ℕ) : ℝ)+9)

/-- Grid horizons agree with the square dyadic scales at index eight j. -/
theorem pairingGridHorizon_square (j : ℕ) : pairingGridHorizon j = (2^(8*j))^2 := by
  unfold pairingGridHorizon pairingGridWidth
  rw [show (4 : ℕ) = 2^2 by decide,← pow_mul,← pow_mul,← pow_mul]
  congr 1
  omega

/-- The widest physical band and its selected stride have vanishing
hit probability, bounded by a constant divided by the square root
of the leader block width. -/
theorem pairingGridBandBound_le (j : ℕ) :
    pairingStrideBandBound (pairingGridStride j) (pairingGridWidth j+1) ≤ 192/(2 : ℝ)^j := by
  let s : ℝ := (2 : ℝ)^j
  let L := pairingGridWidth j
  let D := pairingGridStride j
  have hs : 1 ≤ s := one_le_pow₀ (by norm_num)
  have hs₀ : 0 < s := by positivity
  have hL : (L : ℝ) = s^2 := by
    dsimp [L,pairingGridWidth,s]
    push_cast
    rw [show (4 : ℝ) = 2^2 by norm_num,← pow_mul,← pow_mul,Nat.mul_comm]
  have hD : (D : ℝ) = s^6 := by
    change ((L^3 : ℕ) : ℝ) = s^6
    rw [Nat.cast_pow,hL,← pow_mul]
  have hcut : (D : ℝ)/16 ≤ ((D/16+1 : ℕ) : ℝ) := by
    apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 16)).2
    have h := Nat.mod_add_div D 16
    have hb := Nat.mod_lt D (by decide : 0 < 16)
    have hn : D ≤ (D/16+1)*16 := by omega
    exact_mod_cast hn
  have hsqrt : Real.sqrt ((2 : ℝ)/((D/16+1 : ℕ) : ℝ)) ≤ 6/s^3 := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity,?_⟩
    calc
      _ ≤ (2 : ℝ)/((D : ℝ)/16) := div_le_div_of_nonneg_left (by norm_num) (by rw [hD]; positivity) hcut
      _ ≤ (6/s^3)^2 := by rw [hD]; field_simp; nlinarith
  have hexp : Real.exp (-(D : ℝ)/16) ≤ 16/s^6 := by
    rw [hD,show -(s^6)/16 = -(s^6/16) by ring,Real.exp_neg,inv_eq_one_div]
    calc
      _ ≤ 1/(s^6/16) := div_le_div_of_nonneg_left (by norm_num) (by positivity)
        (by linarith only [Real.add_one_le_exp (s^6/16)])
      _ = _ := by ring
  have hpow : s^3 ≤ s^6 := pow_le_pow_right₀ hs (by decide)
  have hE : Real.exp (-(D : ℝ)/16) ≤ 16/s^3 :=
    hexp.trans (div_le_div_of_nonneg_left (by norm_num) (by positivity) hpow)
  change 4*((L+1 : ℕ) : ℝ)*_ ≤ 192/s
  rw [Nat.cast_add,Nat.cast_one,hL]
  calc
    _ ≤ (8*s^2)*(22/s^3) := by
      apply mul_le_mul _ _ (by positivity) (by positivity)
      · have H : 1 ≤ s^2 := one_le_pow₀ hs
        linarith
      · calc
          _ ≤ 6/s^3+16/s^3 := add_le_add hsqrt hE
          _ = _ := by ring
    _ ≤ _ := by field_simp; nlinarith

/-- The grid contact bound is negligible as a fraction of the horizon. -/
theorem pairingGridContactBound_tendsto :
    Tendsto (fun j : ℕ => pairingGridContactBound j/(pairingGridHorizon j : ℝ)) atTop (𝓝 0) := by
  let L := pairingGridWidth
  let s (j : ℕ) : ℝ := (2 : ℝ)^j
  have hs (j : ℕ) : 1 ≤ s j := one_le_pow₀ (by norm_num)
  have hL (j : ℕ) : (L j : ℝ) = (s j)^2 := by
    unfold L pairingGridWidth s
    push_cast
    rw [show (4 : ℝ) = 2^2 by norm_num,← pow_mul,← pow_mul,Nat.mul_comm]
  have hU (j : ℕ) : (pairingGridHorizon j : ℝ) = (s j)^16 := by
    unfold pairingGridHorizon
    rw [Nat.cast_pow,show (pairingGridWidth j : ℝ) = (s j)^2 from hL j,← pow_mul]
  have hdom (j : ℕ) : pairingGridContactBound j/(pairingGridHorizon j : ℝ) ≤
      384/s j+524288*((j : ℝ)+1)^2/(s j)^4 := by
    let x := s j
    have hx : 0 < x := (zero_lt_one.trans_le (hs j))
    let R := pairingGridRange j
    let w := L j+1
    have hw : (w : ℝ) = x^2+1 := by dsimp [w]; rw [Nat.cast_add,Nat.cast_one,hL]
    have hR : (R : ℝ) = 64*(8*(j : ℝ)+1)*x^8+1 := by
      unfold R pairingGridRange
      push_cast
      rw [show (pairingGridWidth j : ℝ) = x^2 from hL j,← pow_mul]
    have hd : (pairingGridStride j : ℝ) = x^6 := by
      unfold pairingGridStride
      rw [Nat.cast_pow,show (pairingGridWidth j : ℝ) = x^2 from hL j,← pow_mul]
    have hbucket : ((R/(2*w)+1 : ℕ) : ℝ) ≤ 40*(8*(j : ℝ)+1)*x^6 := by
      have hf : ((R/(2*w) : ℕ) : ℝ) ≤ (R : ℝ)/(2*(w : ℝ)) := by
        apply (le_div_iff₀ (by positivity)).2
        exact_mod_cast Nat.div_mul_le_self R (2*w)
      rw [Nat.cast_add,Nat.cast_one]
      calc
        _ ≤ (R : ℝ)/(2*(w : ℝ))+1 := add_le_add_left hf _
        _ ≤ (R : ℝ)/(2*x^2)+1 := by
          apply add_le_add_left
          apply div_le_div_of_nonneg_left (by positivity) (by positivity)
          rw [hw]
          linarith
        _ ≤ _ := by
          rw [hR]
          have hx₈ : 1 ≤ x^8 := one_le_pow₀ (hs j)
          have hx₂ : x^2 ≤ x^8 := pow_le_pow_right₀ (hs j) (by decide)
          apply (le_of_sub_nonneg ?_)
          field_simp
          nlinarith only [hx₈,hx₂,Nat.cast_nonneg (α := ℝ) j,
            mul_nonneg (Nat.cast_nonneg (α := ℝ) j) (sub_nonneg.mpr hx₈)]
    have hcharge :
        ((R/(2*w)+1 : ℕ) : ℝ)*(pairingGridStride j : ℝ)*(8*((8*j : ℕ) : ℝ)+9) ≤
          524288*((j : ℝ)+1)^2*x^12 := by
      rw [hd]
      push_cast
      push_cast at hbucket
      calc
        _ ≤ (40*(8*(j : ℝ)+1)*x^6)*x^6*(8*(8*(j : ℝ))+9) := by gcongr
        _ ≤ _ := by
          rw [show (40*(8*(j : ℝ)+1)*x^6)*x^6*(8*(8*(j : ℝ))+9) =
            (40*(8*(j : ℝ)+1)*(8*(8*(j : ℝ))+9))*x^12 by ring]
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          nlinarith only [Nat.cast_nonneg (α := ℝ) j,sq_nonneg (j : ℝ)]
    unfold pairingGridContactBound
    change (2*pairingStrideBandBound _ w * (pairingGridHorizon j : ℝ)+_) /
      (pairingGridHorizon j : ℝ) ≤ _
    rw [add_div,mul_div_cancel_right₀ _ (by rw [hU]; positivity)]
    calc
      _ ≤ 2*(192/x)+(524288*((j : ℝ)+1)^2*x^12)/(pairingGridHorizon j : ℝ) := by
        exact add_le_add (mul_le_mul_of_nonneg_left (pairingGridBandBound_le j) (by norm_num))
          (div_le_div_of_nonneg_right hcharge (by positivity))
      _ = _ := by
        rw [hU]
        change 2*(192/x)+(524288*((j : ℝ)+1)^2*x^12)/x^16 = 384/x+524288*((j : ℝ)+1)^2/x^4
        field_simp [hx.ne']
        ring
  have hzero₁ : Tendsto (fun j : ℕ => 384/s j) atTop (𝓝 0) := by
    have H := (summable_geometric_of_norm_lt_one (by norm_num : ‖(1/2 : ℝ)‖ < 1)).mul_left 384
    simpa only [s,div_eq_mul_inv,one_div,one_mul,inv_pow] using H.tendsto_atTop_zero
  have hzero₂ : Tendsto (fun j : ℕ => 524288*((j : ℝ)+1)^2/(s j)^4) atTop (𝓝 0) := by
    have H := (summable_pow_mul_geometric_of_norm_lt_one 2 (by norm_num : ‖(1/16 : ℝ)‖ < 1)).mul_left
      (524288*16)
    have H' := (summable_nat_add_iff (f := fun n : ℕ =>
      (524288*16)*((n : ℝ)^2*(1/16 : ℝ)^n)) 1).2 H
    refine H'.tendsto_atTop_zero.congr fun j => ?_
    change (524288*16 : ℝ)*(((j+1 : ℕ) : ℝ)^2*(1/16 : ℝ)^(j+1)) =
      524288*((j : ℝ)+1)^2/((2 : ℝ)^j)^4
    rw [Nat.cast_add,Nat.cast_one,pow_succ (1/16 : ℝ) j,← pow_mul,Nat.mul_comm j 4,pow_mul]
    norm_num
    rw [show (1/16 : ℝ) = (16 : ℝ)⁻¹ by norm_num,inv_pow,div_eq_mul_inv]
    ring
  apply squeeze_zero (fun j => by unfold pairingGridContactBound pairingStrideBandBound; positivity) hdom
  simpa only [add_zero] using hzero₁.add hzero₂

end
end Agafonov.Algthermo.Heads
