import Agafonov.Algthermo.NormalPressureEquilibria
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Ring

/-!
# Wordwise deficits and negative temperatures

A uniform lower bound on each word energy implies the entire negative
normal ray and uniqueness of its equilibrium. A single word below
the uniform mean gives a quantitative pressure excess for sufficiently
negative inverse temperature, by repeating that word.
-/

namespace Agafonov.Algthermo

open Filter Topology
open scoped BigOperators Classical
noncomputable section

private theorem deficitLog_mono {a c : ℝ} (ha : 0<a) (hac : a≤c) :
    logBits a≤logBits c :=
  div_le_div_of_nonneg_right (Real.log_le_log ha hac)
    (Real.log_pos (by norm_num : (1 : ℝ)<2)).le

private theorem deficitLog_mul {a c : ℝ} (ha : 0<a) (hc : 0<c) :
    logBits (a*c)=logBits a+logBits c := by
  unfold logBits
  rw [Real.log_mul ha.ne' hc.ne',add_div]

private theorem deficitLog_pow (a : ℝ) (n : ℕ) :
    logBits (a^n)=(n : ℝ)*logBits a := by
  unfold logBits
  rw [Real.log_pow,mul_div_assoc]

private theorem deficitLog_rpow (a : ℝ) : logBits ((2 : ℝ)^a)=a := by
  unfold logBits
  rw [Real.log_rpow (by norm_num : (0 : ℝ)<2),
    mul_div_cancel_right₀ _ (Real.log_pos (by norm_num : (1 : ℝ)<2)).ne']

private theorem wordPartition_positive {b : ℕ} (hb : 2≤b)
    (A : List (Fin b) → ℝ) (β : ℝ) (n : ℕ) :
    0<wordPartition A β n := by
  let w : Fin n → Fin b := fun _ => ⟨0,by omega⟩
  unfold wordPartition
  exact (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ)<2) _).trans_le
    (Finset.single_le_sum (f:=fun v : Fin n→Fin b =>
      (2 : ℝ)^(β*A (List.ofFn v)))
      (fun _ _ => Real.rpow_nonneg (by norm_num) _) (Finset.mem_univ w))

/-- A wordwise lower bound by the uniform mean implies the normal
pressure identity at every nonpositive temperature. -/
theorem negativeNormal_of_wordBound {b : ℕ} (hb : 2≤b)
    (A : List (Fin b) → ℝ) (hA : IsWordEnergy A)
    (hword : ∀ w : List (Fin b), uniformMeanEnergy A*(w.length : ℝ)≤A w)
    (β : ℝ) (hβ : β≤0) : β∈normalTemperatures A := by
  let m := uniformMeanEnergy A
  have hbR : (0 : ℝ)<b := Nat.cast_pos.mpr (by omega)
  have hpart (n : ℕ) :
      wordPartition A β n≤(b : ℝ)^n*(2 : ℝ)^(β*m*(n : ℝ)) := by
    unfold wordPartition
    calc
      _ ≤ ∑ _w : Fin n→Fin b,(2 : ℝ)^(β*m*(n : ℝ)) := by
        apply Finset.sum_le_sum
        intro w _
        apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
        rw [mul_assoc]
        apply mul_le_mul_of_nonpos_left _ hβ
        simpa only [List.length_ofFn] using hword (List.ofFn w)
      _ = _ := by simp [nsmul_eq_mul]
  have hlen : ∀ᶠ n : ℕ in atTop,
      pressureAtLength A β n≤logBits b+β*m := by
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    have hnR : (0 : ℝ)<n := Nat.cast_pos.mpr (by omega)
    have hlog := deficitLog_mono (wordPartition_positive hb A β n) (hpart n)
    rw [deficitLog_mul (pow_pos hbR _) (Real.rpow_pos_of_pos (by norm_num) _),
      deficitLog_pow,deficitLog_rpow] at hlog
    unfold pressureAtLength
    apply (div_le_iff₀ hnR).2
    calc
      _ ≤ (n : ℝ)*logBits b+β*m*(n : ℝ) := hlog
      _ = _ := by ring
  have hp := (energyPressure b hb A hA).1 β
  have hup : wordPressure A β≤logBits b+β*m :=
    le_of_tendsto hp hlen
  exact le_antisymm hup ((energyPressure b hb A hA).2.2.2.1 β)

/-- The wordwise lower bound passes to every stationary energy rate. -/
theorem lawMeanEnergy_ge_uniform_of_wordBound {b : ℕ}
    (A : List (Fin b) → ℝ) (hA : IsWordEnergy A)
    (hword : ∀ w : List (Fin b), uniformMeanEnergy A*(w.length : ℝ)≤A w)
    (μ : BlockFamily (Fin b)) :
    uniformMeanEnergy A≤lawMeanEnergy A μ := by
  let m := uniformMeanEnergy A
  let F (n : ℕ) : ℝ := ∑ w : Fin n→Fin b,μ.law n w*A (List.ofFn w)
  have ht : Tendsto (fun n : ℕ => F n/(n : ℝ)) atTop (𝓝 (lawMeanEnergy A μ)) :=
    stationaryWordEnergy_tendsto A hA μ
  apply ge_of_tendsto ht
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  have hnR : (0 : ℝ)<n := Nat.cast_pos.mpr (by omega)
  apply (le_div_iff₀ hnR).2
  calc
    m*(n : ℝ) = ∑ w : Fin n→Fin b,μ.law n w*(m*(n : ℝ)) := by
      rw [← Finset.sum_mul,μ.normalized n,one_mul]
    _ ≤ F n := by
      apply Finset.sum_le_sum
      intro w _
      apply mul_le_mul_of_nonneg_left _ (μ.nonneg n w)
      simpa only [List.length_ofFn] using hword (List.ofFn w)

/-- Under the intrinsic wordwise condition, the uniform law is the
unique equilibrium at every strictly negative temperature. -/
theorem negativeUnique_of_wordBound {b : ℕ} (hb : 2≤b)
    (A : List (Fin b) → ℝ) (hA : IsWordEnergy A)
    (hword : ∀ w : List (Fin b), uniformMeanEnergy A*(w.length : ℝ)≤A w)
    (β : ℝ) (hβ : β<0) : UniformUniqueEquilibrium A β := by
  let μ := uniformCylinders b (by omega)
  have hN := negativeNormal_of_wordBound hb A hA hword β hβ.le
  refine ⟨μ,uniformCylinders_uniform _ _,
    (uniformCylinders_equilibrium_iff hb A hA β).2 hN,?_⟩
  intro ν hν
  by_cases hU : IsUniformCylinderLaw ν
  · exact uniformCylinders_unique (by omega) ν hU
  · have hstrict : ν.entropyRate/Real.log 2<logBits b :=
      div_lt_div_of_pos_right
        (entropyRate_lt_uniform_of_not_uniform (by omega) ν hU)
        (Real.log_pos (by norm_num))
    have he := lawMeanEnergy_ge_uniform_of_wordBound A hA hword ν
    have H := add_lt_add_of_lt_of_le hstrict
      (mul_le_mul_of_nonpos_left he hβ.le)
    have heq : ν.entropyRate/Real.log 2+β*lawMeanEnergy A ν =
        logBits b+β*uniformMeanEnergy A := by
      calc
        _ = wordPressure A β := hν
        _ = _ := hN
    rw [heq] at H
    exact (lt_irrefl _ H).elim

/-- Concatenate finitely many copies of a word. -/
def repeatedEnergyWord {b : ℕ} (u : List (Fin b)) : ℕ → List (Fin b)
  | 0 => []
  | n+1 => repeatedEnergyWord u n++u

theorem repeatedEnergyWord_length {b : ℕ} (u : List (Fin b)) (n : ℕ) :
    (repeatedEnergyWord u n).length=n*u.length := by
  induction n with
  | zero => simp [repeatedEnergyWord]
  | succ n ih =>
      rw [repeatedEnergyWord,List.length_append,ih,Nat.succ_mul]

/-- Subadditivity bounds the energy of the repeated word by the
number of repetitions times the original energy. -/
theorem repeatedEnergyWord_energy_le {b : ℕ} (A : List (Fin b) → ℝ)
    (hA : IsWordEnergy A) (u : List (Fin b)) (n : ℕ) :
    A (repeatedEnergyWord u n)≤(n : ℝ)*A u := by
  induction n with
  | zero => simp [repeatedEnergyWord,hA.1]
  | succ n ih =>
      calc
        _ ≤ A (repeatedEnergyWord u n)+A u := hA.2.1 _ _
        _ ≤ (n : ℝ)*A u+A u := add_le_add ih (le_refl (A u))
        _ = _ := by push_cast; ring

/-- Every particular word contributes its Boltzmann weight to its
finite-length partition sum. -/
theorem wordPartition_ge_word {b : ℕ} (A : List (Fin b) → ℝ)
    (β : ℝ) (u : List (Fin b)) :
    (2 : ℝ)^(β*A u)≤wordPartition A β u.length := by
  let w : Fin u.length → Fin b := u.get
  have hword : List.ofFn w=u := List.ofFn_get u
  have h := Finset.single_le_sum (f:=fun v : Fin u.length→Fin b =>
    (2 : ℝ)^(β*A (List.ofFn v)))
    (fun _ _ => Real.rpow_nonneg (by norm_num) _) (Finset.mem_univ w)
  rw [hword] at h
  exact h

/-- At nonpositive inverse temperature, repetition gives the lower
pressure bound from any nonempty word. -/
theorem negativePressure_ge_wordRate {b : ℕ} (hb : 2≤b)
    (A : List (Fin b) → ℝ) (hA : IsWordEnergy A)
    (β : ℝ) (hβ : β≤0) (u : List (Fin b)) (hu : 0<u.length) :
    β*A u/(u.length : ℝ)≤wordPressure A β := by
  have hsub : Tendsto (fun n : ℕ => n*u.length) atTop atTop := by
    apply tendsto_atTop.mpr
    intro N
    filter_upwards [eventually_ge_atTop N] with n hn
    exact hn.trans (Nat.le_mul_of_pos_right n hu)
  have ht := ((energyPressure b hb A hA).1 β).comp hsub
  apply ge_of_tendsto ht
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  let v := repeatedEnergyWord u n
  have hlen : v.length=n*u.length := repeatedEnergyWord_length u n
  have huR : (0 : ℝ)<u.length := Nat.cast_pos.mpr hu
  have hpos : (0 : ℝ)<((n*u.length : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.mul_pos (by omega) hu)
  have hpow := wordPartition_ge_word A β v
  have hlog := deficitLog_mono (Real.rpow_pos_of_pos (by norm_num) _) hpow
  rw [deficitLog_rpow,hlen] at hlog
  have hmul := mul_le_mul_of_nonpos_left (repeatedEnergyWord_energy_le A hA u n) hβ
  change β*A u/(u.length : ℝ)≤pressureAtLength A β (n*u.length)
  unfold pressureAtLength
  apply (le_div_iff₀ hpos).2
  calc
    _ = β*((n : ℝ)*A u) := by
      push_cast
      rw [show (β*A u/(u.length : ℝ))*((n : ℝ)*(u.length : ℝ)) =
        (β*A u/(u.length : ℝ)*(u.length : ℝ))*(n : ℝ) by ring,
        div_mul_cancel₀ _ huR.ne']
      ring
    _ ≤ β*A v := hmul
    _ ≤ _ := hlog

/-- A word whose mean energy is strictly below the uniform mean
forces a quantitative excess over the normal line at every negative
temperature, once the deficit is sufficiently amplified. -/
theorem negativePressure_deficit_bound {b : ℕ} (hb : 2≤b)
    (A : List (Fin b) → ℝ) (hA : IsWordEnergy A)
    (β : ℝ) (hβ : β<0) (u : List (Fin b)) (hu : 0<u.length) :
    (-β)*(uniformMeanEnergy A-A u/(u.length : ℝ))-logBits b≤
      wordPressure A β-(logBits b+β*uniformMeanEnergy A) := by
  have h := negativePressure_ge_wordRate hb A hA β hβ.le u hu
  calc
    _ = β*A u/(u.length : ℝ)-(logBits b+β*uniformMeanEnergy A) := by ring
    _ ≤ _ := sub_le_sub_right h _

/-- If all negative temperatures are normal, the wordwise lower bound
is necessary. A violating nonempty word would make the pressure
strictly larger than the normal line at a sufficiently negative value. -/
theorem wordBound_of_allNegativeNormal {b : ℕ} (hb : 2≤b)
    (A : List (Fin b) → ℝ) (hA : IsWordEnergy A)
    (h : ∀ β : ℝ, β<0 → β∈normalTemperatures A) :
    ∀ u : List (Fin b), uniformMeanEnergy A*(u.length : ℝ)≤A u := by
  intro u
  by_cases hu : 0<u.length
  · apply le_of_not_gt
    intro hbad
    have huR : (0 : ℝ)<u.length := Nat.cast_pos.mpr hu
    let δ := uniformMeanEnergy A-A u/(u.length : ℝ)
    have hδ : 0<δ := sub_pos.mpr ((div_lt_iff₀ huR).2 hbad)
    have hL : 0≤logBits b := by
      unfold logBits
      exact div_nonneg (Real.log_nonneg (by exact_mod_cast (show 1≤b by omega)))
        (Real.log_pos (by norm_num)).le
    let β := -((logBits b+1)/δ)
    have hβ : β<0 := neg_neg_of_pos (div_pos (add_pos_of_nonneg_of_pos hL zero_lt_one) hδ)
    have hline : wordPressure A β=logBits b+β*uniformMeanEnergy A := h β hβ
    have H := negativePressure_deficit_bound hb A hA β hβ u hu
    change (-β)*δ-logBits b≤_ at H
    rw [hline,sub_self] at H
    have H' : (-β)*δ-logBits b=1 := by
      dsimp [β]
      rw [neg_neg,div_mul_cancel₀ _ hδ.ne']
      ring
    rw [H'] at H
    exact (not_le_of_gt zero_lt_one) H
  · have hnil : u=[] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_not_pos hu)
    subst u
    simp [hA.1]

/-- The all-negative normality condition and the intrinsic word
lower bound are equivalent for every linearly bounded subadditive
energy, without a finite-state restriction. -/
theorem allNegativeNormal_iff_wordBound {b : ℕ} (hb : 2≤b)
    (A : List (Fin b) → ℝ) (hA : IsWordEnergy A) :
    (∀ β : ℝ, β<0 → β∈normalTemperatures A) ↔
      ∀ u : List (Fin b), uniformMeanEnergy A*(u.length : ℝ)≤A u :=
  ⟨wordBound_of_allNegativeNormal hb A hA,
    fun h β hβ => negativeNormal_of_wordBound hb A hA h β hβ.le⟩

end
end Agafonov.Algthermo

#print axioms Agafonov.Algthermo.negativeNormal_of_wordBound
#print axioms Agafonov.Algthermo.lawMeanEnergy_ge_uniform_of_wordBound
#print axioms Agafonov.Algthermo.negativeUnique_of_wordBound
#print axioms Agafonov.Algthermo.repeatedEnergyWord_length
#print axioms Agafonov.Algthermo.repeatedEnergyWord_energy_le
#print axioms Agafonov.Algthermo.wordPartition_ge_word
#print axioms Agafonov.Algthermo.negativePressure_ge_wordRate
#print axioms Agafonov.Algthermo.negativePressure_deficit_bound
#print axioms Agafonov.Algthermo.wordBound_of_allNegativeNormal
#print axioms Agafonov.Algthermo.allNegativeNormal_iff_wordBound
