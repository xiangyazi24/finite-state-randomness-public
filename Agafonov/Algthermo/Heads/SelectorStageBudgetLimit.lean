module
public import Agafonov.Algthermo.Heads.SelectorStageEnvelopes
@[expose] public section

/-!
# The normalized physical-stage capital budget

The exceptional cost in *Selection-based multi-head
Kamae–Weiss* (§3.14.15) is the block length times the number
of contacts. The inverse-square-root rank atom gives a cubic
inverse phase factor after that multiplication. The range
term is polynomial times the inverse square-root stage width.
-/

namespace Agafonov.Algthermo.Heads

open Filter Topology
open scoped Classical

/-- The total upper log charge in a physical stage, independent
of the raw sample and of the actual contact locations. -/
noncomputable def selectorPhysicalStageCharge (b B C D e k j : ℕ) (A : ℝ) : ℝ :=
  let K := b^2
  let a := corridorStageStart K (j+1)
  let H := a+corridorStageWidth K (j+1)
  let O := corridorStageStart K (j+2)
  let L := selectorPhysicalStageLength j
  let w := selectorPhysicalSourceWidth D j+L
  let d := selectorPhysicalStageStride j*B
  let radius := selectorPhysicalStageRadius C b j
  let κ := ((4*w : ℕ) : ℝ)*(A/Real.sqrt ((selectorPhysicalStageStride j : ℝ)+1))
  let τ := selectorPhysicalStageExponent b e j
  (τ*Real.log 2)*((O-a)/L : ℕ)+Real.log 2*(L : ℝ)*
    (3+(k : ℝ)*(2*κ*(H+1 : ℕ)+((2*radius/(2*w)+1 : ℕ) : ℝ)*(d : ℝ)*(τ+1)))

private theorem selectorStageKappa_bound (J A D w t : ℝ) (hJ : 1 ≤ J)
    (hA : 0 ≤ A) (hD : 0 ≤ D) (hw : w ≤ (2*D+1)*J^2) (ht : J^7 ≤ t) :
    J^2*(4*w*(A/t)) ≤ 4*(2*D+1)*A/J^3 := by
  have hJp : 0 < J := by linarith
  have htp : 0 < t := lt_of_lt_of_le (by positivity : (0 : ℝ) < J^7) ht
  have hκ : 4*w*(A/t) ≤ 4*(2*D+1)*J^2*(A/J^7) :=
    mul_le_mul (by linarith only [hw]) (div_le_div_of_nonneg_left hA (by positivity) ht)
      (div_nonneg hA htp.le) (by positivity)
  calc
    _ ≤ J^2*(4*(2*D+1)*J^2*(A/J^7)) := mul_le_mul_of_nonneg_left hκ (sq_nonneg _)
    _ = _ := by field_simp

private theorem selectorStageCharge_arithmetic
    (b B C D k A c J z a v κ h bands : ℝ)
    (_ : 0 ≤ b) (hB : 0 ≤ B) (hC : 0 ≤ C) (hD : 0 ≤ D) (hk : 0 ≤ k)
    (hA : 0 ≤ A) (hc : 0 ≤ c) (hJ : 1 ≤ J) (hz : 1 ≤ z)
    (_ : 0 ≤ κ) (hh : 0 ≤ h) (_ : 0 ≤ bands)
    (hden : z^2 ≤ a) (hv : v ≤ b^4*z^2/J^2)
    (hatom : J^2*κ ≤ 4*(2*D+1)*A/J^3) (hH : h ≤ (b^2+2)*z^2)
    (hband : bands ≤ (2*C+1)*J*z) :
    (c*J*Real.log 2*v+Real.log 2*J^2*(3+k*(2*κ*h+bands*(J^14*B)*(c*J+1))))/a ≤
      c*Real.log 2*b^4/J+
      Real.log 2*(k*8*(2*D+1)*A*(b^2+2))/J^3+
      Real.log 2*(3+k*(2*C+1)*B*(c+1))*(J^18/z) := by
  have hJp : 0 < J := by linarith
  have hzp : 0 < z := by linarith
  have hap : 0 < a := lt_of_lt_of_le (by positivity : (0 : ℝ) < z^2) hden
  have hl : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hBlock : c*J*Real.log 2*v/a ≤ c*Real.log 2*b^4/J := by
    calc
      _ ≤ c*J*Real.log 2*(b^4*z^2/J^2)/a :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hv (by positivity)) hap.le
      _ ≤ c*J*Real.log 2*(b^4*z^2/J^2)/z^2 :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hden
      _ = _ := by field_simp
  have hAtom : Real.log 2*J^2*(k*(2*κ*h))/a ≤ Real.log 2*(k*8*(2*D+1)*A*(b^2+2))/J^3 := by
    calc
      _ = Real.log 2*k*2*(J^2*κ)*h/a := by ring
      _ ≤ Real.log 2*k*2*(4*(2*D+1)*A/J^3)*((b^2+2)*z^2)/a := by gcongr
      _ ≤ Real.log 2*k*2*(4*(2*D+1)*A/J^3)*((b^2+2)*z^2)/z^2 :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hden
      _ = _ := by field_simp; ring
  have hτ : c*J+1 ≤ (c+1)*J := by linarith
  have hRange : Real.log 2*J^2*(k*bands*(J^14*B)*(c*J+1))/a ≤
      Real.log 2*(k*(2*C+1)*B*(c+1))*(J^18/z) := by
    calc
      _ ≤ Real.log 2*J^2*(k*((2*C+1)*J*z)*(J^14*B)*((c+1)*J))/a := by gcongr
      _ ≤ Real.log 2*J^2*(k*((2*C+1)*J*z)*(J^14*B)*((c+1)*J))/z^2 :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hden
      _ = _ := by field_simp
  have hRemainder : Real.log 2*J^2*3/a ≤ Real.log 2*3*(J^18/z) := by
    have hp : J^2 ≤ J^18 := pow_le_pow_right₀ hJ (by decide)
    calc
      _ ≤ Real.log 2*J^2*3/z^2 := div_le_div_of_nonneg_left (by positivity) (by positivity) hden
      _ ≤ Real.log 2*J^18*3/z^2 := div_le_div_of_nonneg_right (by gcongr) (by positivity)
      _ ≤ Real.log 2*J^18*3/z := div_le_div_of_nonneg_left (by positivity) hzp
        (by nlinarith only [mul_nonneg (sub_nonneg.mpr hz) hzp.le])
      _ = _ := by ring
  calc
    _ = c*J*Real.log 2*v/a+Real.log 2*J^2*(k*(2*κ*h))/a+
        Real.log 2*J^2*(k*bands*(J^14*B)*(c*J+1))/a+Real.log 2*J^2*3/a := by ring
    _ ≤ _ := by
      ring_nf at hBlock hAtom hRange hRemainder ⊢
      linarith only [hBlock,hAtom,hRange,hRemainder]

private theorem selectorPhysicalStageCharge_le (b B C D e k j : ℕ) (hb : 2 ≤ b)
    (A c : ℝ) (hA : 0 ≤ A) (hc : 0 ≤ c)
    (hcval : c = (((e : ℝ)+2)*Real.log b+1)/Real.log 2) :
    selectorPhysicalStageCharge b B C D e k j A/(corridorStageStart (b^2) (j+1) : ℝ) ≤
      c*Real.log 2*(b : ℝ)^4/((j : ℝ)+1)+
      Real.log 2*((k : ℝ)*8*(2*(D : ℝ)+1)*A*((b : ℝ)^2+2))/((j : ℝ)+1)^3+
      Real.log 2*(3+(k : ℝ)*(2*(C : ℝ)+1)*(B : ℝ)*(c+1))*
        (((j : ℝ)+1)^18/(selectorPhysicalStageRoot b j : ℝ)) := by
  let J : ℝ := (j : ℝ)+1
  let z : ℝ := selectorPhysicalStageRoot b j
  let K := b^2
  let a := corridorStageStart K (j+1)
  let W := corridorStageWidth K (j+1)
  let H := a+W
  let O := corridorStageStart K (j+2)
  let L := selectorPhysicalStageLength j
  let w := selectorPhysicalSourceWidth D j+L
  let d := selectorPhysicalStageStride j*B
  let radius := selectorPhysicalStageRadius C b j
  let κ := ((4*w : ℕ) : ℝ)*(A/Real.sqrt ((selectorPhysicalStageStride j : ℝ)+1))
  let τ := selectorPhysicalStageExponent b e j
  have hJ : 1 ≤ J := by unfold J; linarith [Nat.cast_nonneg (α := ℝ) j]
  have hJp : 0 < J := by linarith
  have hz : 1 ≤ z := by
    unfold z
    exact_mod_cast (show 1 ≤ selectorPhysicalStageRoot b j from (by omega : 1 ≤ j+1).trans (selectorStageIndex_le_root b j hb))
  have hzp : 0 < z := by linarith
  have hL : (L : ℝ) = J^2 := by unfold L selectorPhysicalStageLength J; push_cast; rfl
  have hd : (d : ℝ) = J^14*(B : ℝ) := by unfold d selectorPhysicalStageStride J; push_cast; rfl
  have hRad : (radius : ℝ) = (C : ℝ)*J*z := by unfold radius selectorPhysicalStageRadius J z; push_cast; rfl
  have hτ : τ = c*J := by rw [hcval]; unfold τ selectorPhysicalStageExponent J; ring
  have hW : (W : ℝ) = z^2 := by unfold W K z; exact_mod_cast selectorPhysicalStageWidth_eq b j
  have ha : (a : ℝ) = (b : ℝ)^2*z^2 := by
    have hh : a = K*W := by unfold a W corridorStageStart corridorStageWidth; rw [pow_succ']
    rw [hh,Nat.cast_mul,hW]; unfold K; push_cast; rfl
  have hO : (O : ℝ) = (b : ℝ)^4*z^2 := by
    have hh : O = K^2*W := by
      unfold O W corridorStageStart corridorStageWidth
      rw [show j+2+1 = 2+(j+1) by omega,pow_add]
    rw [hh,Nat.cast_mul,hW]; unfold K; push_cast; ring
  have hH : (H : ℝ)+1 ≤ ((b : ℝ)^2+2)*z^2 := by
    unfold H
    push_cast
    rw [ha,hW]
    nlinarith only [hz,mul_nonneg (sub_nonneg.mpr hz) (by positivity : 0 ≤ z+1)]
  have hden : z^2 ≤ (a : ℝ) := by
    rw [ha]
    have hb' : (2 : ℝ) ≤ b := by exact_mod_cast hb
    have hbb : 1 ≤ (b : ℝ)^2 := one_le_pow₀ (by linarith)
    nlinarith only [mul_nonneg (sub_nonneg.mpr hbb) (sq_nonneg z)]
  have hsqrt : J^7 ≤ Real.sqrt ((selectorPhysicalStageStride j : ℝ)+1) := by
    apply Real.le_sqrt_of_sq_le
    unfold selectorPhysicalStageStride J
    push_cast
    rw [← pow_mul]
    norm_num
  have hw : (w : ℝ) ≤ (2*(D : ℝ)+1)*J^2 := by
    change ((D*(L+1)+L : ℕ) : ℝ) ≤ _
    push_cast
    rw [hL]
    have hJ2 : 1 ≤ J^2 := one_le_pow₀ hJ
    nlinarith only [mul_nonneg (Nat.cast_nonneg (α := ℝ) D) (sub_nonneg.mpr hJ2)]
  have hκ : (L : ℝ)*κ ≤ 4*(2*(D : ℝ)+1)*A/J^3 := by
    rw [hL]
    unfold κ
    push_cast
    exact selectorStageKappa_bound J A D w _ hJ hA (by positivity) hw hsqrt
  have hDiv : (((O-a)/L : ℕ) : ℝ) ≤ (O : ℝ)/(L : ℝ) := by
    apply (le_div_iff₀ (by rw [hL]; positivity)).2
    have h : (O-a)/L*L ≤ O := (Nat.div_mul_le_self (O-a) L).trans (Nat.sub_le _ _)
    exact_mod_cast h
  have hBands : ((2*radius/(2*w)+1 : ℕ) : ℝ) ≤ (2*(C : ℝ)+1)*J*z := by
    have H' := Nat.div_le_self (2*radius) (2*w)
    have H'' : ((2*radius/(2*w) : ℕ) : ℝ) ≤ 2*(radius : ℝ) := by exact_mod_cast H'
    have H''' : 1 ≤ J*z := one_le_mul_of_one_le_of_one_le hJ hz
    push_cast
    rw [hRad] at H''
    nlinarith only [H'',H''']
  have hD' : (((O-a)/L : ℕ) : ℝ) ≤ (b : ℝ)^4*z^2/J^2 := by
    rw [← hO,← hL]
    exact hDiv
  have hH' : ((H+1 : ℕ) : ℝ) ≤ ((b : ℝ)^2+2)*z^2 := by
    push_cast
    exact hH
  change (τ*Real.log 2*(((O-a)/L : ℕ) : ℝ)+Real.log 2*(L : ℝ)*
    (3+(k : ℝ)*(2*κ*(H+1 : ℕ)+((2*radius/(2*w)+1 : ℕ) : ℝ)*(d : ℝ)*(τ+1))))/a ≤ _
  rw [hL,hd,hτ]
  rw [hL] at hκ
  have hκ₀ : 0 ≤ κ := by
    unfold κ
    exact mul_nonneg (Nat.cast_nonneg _) (div_nonneg hA (Real.sqrt_nonneg _))
  exact selectorStageCharge_arithmetic (b : ℝ) (B : ℝ) (C : ℝ) (D : ℝ) (k : ℝ) A c J z
    (a : ℝ) (((O-a)/L : ℕ) : ℝ) κ ((H+1 : ℕ) : ℝ) ((2*radius/(2*w)+1 : ℕ) : ℝ)
    (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    hA hc hJ hz hκ₀ (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    hden hD' hκ hH' hBands

/-- The charge divided by the physical entrance tends to zero. -/
theorem selectorPhysicalStageCharge_zero (b B C D e k : ℕ) (hb : 2 ≤ b) (A : ℝ) (hA : 0 ≤ A) :
    Tendsto (fun j : ℕ => selectorPhysicalStageCharge b B C D e k j A/
      (corridorStageStart (b^2) (j+1) : ℝ)) atTop (𝓝 0) := by
  let c := (((e : ℝ)+2)*Real.log b+1)/Real.log 2
  have hc : 0 ≤ c := by
    have h₀ : 0 ≤ Real.log (b : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ b by omega))
    have h₁ : 0 < Real.log 2 := Real.log_pos (by norm_num)
    unfold c
    positivity
  let C₁ : ℝ := c*Real.log 2*(b : ℝ)^4
  let C₂ : ℝ := Real.log 2*((k : ℝ)*8*(2*(D : ℝ)+1)*A*((b : ℝ)^2+2))
  let C₃ : ℝ := Real.log 2*(3+(k : ℝ)*(2*(C : ℝ)+1)*(B : ℝ)*(c+1))
  have h1 : Tendsto (fun j : ℕ => C₁/((j : ℝ)+1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
  have h2 : Tendsto (fun j : ℕ => C₂/((j : ℝ)+1)^3) atTop (𝓝 0) := by
    apply tendsto_const_nhds.div_atTop
    have hmono (j : ℕ) : (j : ℝ)+1 ≤ ((j : ℝ)+1)^3 := by
      simpa only [pow_one] using (pow_le_pow_right₀ (show 1 ≤ (j : ℝ)+1 by linarith [Nat.cast_nonneg (α := ℝ) j]) (by decide : 1 ≤ 3))
    exact tendsto_atTop_mono hmono (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
  have h3 := (selectorStage_poly_div_root_zero b 18 hb).const_mul C₃
  rw [mul_zero] at h3
  have H := (h1.add h2).add h3
  simp only [add_zero] at H
  apply squeeze_zero (fun j => ?_) (fun j => ?_) H
  · have hτ : 0 ≤ selectorPhysicalStageExponent b e j := by
      have H' : selectorPhysicalStageExponent b e j = c*((j : ℝ)+1) := by unfold selectorPhysicalStageExponent c; ring
      rw [H']
      positivity
    unfold selectorPhysicalStageCharge
    have hl : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    positivity
  · exact selectorPhysicalStageCharge_le b B C D e k j hb A c hA hc rfl

end Agafonov.Algthermo.Heads
