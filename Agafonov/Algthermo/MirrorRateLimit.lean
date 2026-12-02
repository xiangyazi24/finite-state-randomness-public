-- Agafonov/Algthermo/MirrorRateLimit.lean
import Agafonov.Algthermo.CutMirrorSchedule
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Dyadic alignment and the limiting mirror rate

One alignment residue works for every subsequent stage. The cost
rate has one half of the push cost and one half of the pop cost.
-/

namespace Agafonov.Algthermo.Storage

open Filter Topology
noncomputable section

/-- The dyadic alignment of a late stage persists over any number of
subsequent complete stages. -/
theorem cutHorizon_dyadic_difference (t J : ℕ) (hJ : 2^(2^t)≤J) :
    ∀ k : ℕ,∃ q : ℕ,cutHorizon (J+k)=cutHorizon J+2^t*q := by
  intro k
  induction k with
  | zero => exact ⟨0,by simp⟩
  | succ k ih =>
      obtain ⟨q,hq⟩ := ih
      have hj : 2^(2^t)≤J+k+1 := hJ.trans (by omega)
      obtain ⟨v,hv⟩ := cutSize_dyadic_dvd t (J+k+1) hj
      refine ⟨q+2*v,?_⟩
      rw [Nat.add_succ,cutHorizon_succ,hq,hv]
      ring

/-- A single finite alignment phase serves the whole dyadic tail. -/
theorem cutHorizon_dyadic_residue (t J : ℕ) (hJ : 2^(2^t)≤J) (k : ℕ) :
    cutHorizon (J+k)%2^t=cutHorizon J%2^t := by
  obtain ⟨q,hq⟩ := cutHorizon_dyadic_difference t J hJ k
  rw [hq]
  calc
    _=(cutHorizon J%2^t+(2^t*q)%2^t)%2^t := Nat.add_mod _ _ _
    _=_ := by
      have hz : (2^t*q)%2^t=0 := Nat.mod_eq_zero_of_dvd ⟨q,rfl⟩
      rw [hz,Nat.add_zero,Nat.mod_mod]

/-- The per-read rate of a matched pair of macro words, using the
error probability one over the macro length. -/
def mirrorDyadicRate (l : ℝ) : ℝ :=
  (1+logBits l/l+logBits (1/(1-1/l)))/2

theorem mirrorDyadicRate_nonneg {l : ℝ} (hl : 1<l) :
    0≤mirrorDyadicRate l := by
  have hp : 0<l := zero_lt_one.trans hl
  have hlog : 0<Real.log 2 := Real.log_pos (by norm_num)
  have hsmall : 1/l<1 := (div_lt_one hp).mpr hl
  have hd : 0<1-1/l := sub_pos.mpr hsmall
  have hdle : 1-1/l≤1 := sub_le_self _ (div_nonneg zero_le_one hp.le)
  have hinv : 1≤1/(1-1/l) := by
    apply (le_div_iff₀ hd).mpr
    rw [one_mul]
    exact hdle
  have hA : 0≤logBits l/l :=
    div_nonneg (div_nonneg (Real.log_nonneg hl.le) hlog.le) hp.le
  have hB : 0≤logBits (1/(1-1/l)) :=
    div_nonneg (Real.log_nonneg hinv) hlog.le
  unfold mirrorDyadicRate
  exact div_nonneg (add_nonneg (add_nonneg zero_le_one hA) hB) (by norm_num)

/-- The limiting rate is one half as the macro length tends to infinity. -/
theorem mirrorDyadicRate_tendsto :
    Tendsto mirrorDyadicRate atTop (𝓝 (1/2:ℝ)) := by
  have hlog := Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 (by norm_num)
  have hA : Tendsto (fun l : ℝ => Real.log l/l) atTop (𝓝 0) := by
    simpa only [pow_one,one_mul,add_zero] using hlog
  have hA' : Tendsto (fun l : ℝ => logBits l/l) atTop (𝓝 0) := by
    have H : Tendsto (fun l : ℝ => (Real.log l/l)/Real.log 2) atTop (𝓝 0) := by
      simpa only [zero_div] using hA.div_const (Real.log 2)
    apply H.congr
    intro l
    unfold logBits
    ring
  have hInv : Tendsto (fun l : ℝ => 1/l) atTop (𝓝 0) := by
    simpa only [one_div] using (tendsto_inv_atTop_zero : Tendsto
      (fun l : ℝ => l⁻¹) atTop (𝓝 0))
  have hDen : Tendsto (fun l : ℝ => 1-1/l) atTop (𝓝 1) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x:=(1:ℝ))).sub hInv
  have hRec : Tendsto (fun l : ℝ => 1/(1-1/l)) atTop (𝓝 1) := by
    have H := (tendsto_const_nhds (x:=(1:ℝ))).div hDen one_ne_zero
    change Tendsto (fun l : ℝ => 1/(1-1/l)) atTop (𝓝 ((1:ℝ)/1)) at H
    simpa only [div_one] using H
  have hLog : Tendsto (fun l : ℝ => Real.log (1/(1-1/l))) atTop (𝓝 0) := by
    have H := (Real.continuousAt_log (show (1:ℝ)≠0 from one_ne_zero)).tendsto.comp hRec
    change Tendsto (fun l : ℝ => Real.log (1/(1-1/l))) atTop
      (𝓝 (Real.log (1:ℝ))) at H
    simpa only [Real.log_one] using H
  have hB : Tendsto (fun l : ℝ => logBits (1/(1-1/l))) atTop (𝓝 0) := by
    simpa only [logBits,zero_div] using hLog.div_const (Real.log 2)
  have H := (((tendsto_const_nhds (x:=(1:ℝ))).add hA').add hB).div_const (2:ℝ)
  unfold mirrorDyadicRate
  simpa only [add_zero] using H

/-- Dyadic integer macro lengths suffice for the limiting rate. -/
theorem mirrorDyadicRate_pow_tendsto :
    Tendsto (fun t : ℕ => mirrorDyadicRate ((2:ℝ)^t)) atTop (𝓝 (1/2:ℝ)) :=
  mirrorDyadicRate_tendsto.comp
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<2))

end
end Agafonov.Algthermo.Storage

#print axioms Agafonov.Algthermo.Storage.cutHorizon_dyadic_difference
#print axioms Agafonov.Algthermo.Storage.cutHorizon_dyadic_residue
#print axioms Agafonov.Algthermo.Storage.mirrorDyadicRate_nonneg
#print axioms Agafonov.Algthermo.Storage.mirrorDyadicRate_tendsto
#print axioms Agafonov.Algthermo.Storage.mirrorDyadicRate_pow_tendsto
