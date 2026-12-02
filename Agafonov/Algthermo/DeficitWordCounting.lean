import Agafonov.Algthermo.PressureWordDeficits
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Ring

/-!
# Pressure estimates from large families of low-energy words

At negative inverse temperature, an exponentially large family
of low-energy words gives a lower bound on pressure. The entropy
loss in counting and the energy advantage appear with coefficient
one, in the same bit normalization as the pressure.
-/

namespace Agafonov.Algthermo

open Filter Topology
open scoped BigOperators Classical
noncomputable section

/-- A finite sample of words with a uniform energy upper bound and
an exponential cardinality lower bound certifies a finite-pressure
lower bound at that length. -/
theorem negativePressureAtLength_ge_of_wordFamily {b : ℕ}
    (A : List (Fin b)→ℝ) (β h E : ℝ) (hβ : β≤0)
    (n : ℕ) (hn : 0<n) (S : Finset (Fin n→Fin b))
    (hcard : (2 : ℝ)^((n : ℝ)*h)≤(S.card : ℝ))
    (henergy : ∀ w∈S,A (List.ofFn w)≤(n : ℝ)*E) :
    h+β*E≤pressureAtLength A β n := by
  have hnR : (0 : ℝ)<n := Nat.cast_pos.mpr hn
  have hp : 0<(2 : ℝ)^((n : ℝ)*(h+β*E)) :=
    Real.rpow_pos_of_pos (by norm_num) _
  have hsum : (2 : ℝ)^((n : ℝ)*(h+β*E))≤wordPartition A β n := by
    calc
      _ = (2 : ℝ)^((n : ℝ)*h)*(2 : ℝ)^(β*((n : ℝ)*E)) := by
        rw [← Real.rpow_add (by norm_num : (0 : ℝ)<2)]
        congr 1
        ring
      _ ≤ (S.card : ℝ)*(2 : ℝ)^(β*((n : ℝ)*E)) :=
        mul_le_mul_of_nonneg_right hcard (Real.rpow_nonneg (by norm_num) _)
      _ = ∑ _w∈S,(2 : ℝ)^(β*((n : ℝ)*E)) := by
        simp only [Finset.sum_const,nsmul_eq_mul]
      _ ≤ ∑ w∈S,(2 : ℝ)^(β*A (List.ofFn w)) := by
        apply Finset.sum_le_sum
        intro w hw
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
          (mul_le_mul_of_nonpos_left (henergy w hw) hβ)
      _ ≤ wordPartition A β n := by
        unfold wordPartition
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
          (fun w _ _ => Real.rpow_nonneg (by norm_num) _)
  have hl := Real.log_le_log hp hsum
  rw [Real.log_rpow (by norm_num : (0 : ℝ)<2)] at hl
  have ht : (0 : ℝ)<Real.log 2 := Real.log_pos (by norm_num)
  unfold pressureAtLength logBits
  apply (le_div_iff₀ hnR).2
  apply (le_div_iff₀ ht).2
  calc
    _ = (n : ℝ)*(h+β*E)*Real.log 2 := by ring
    _ ≤ _ := hl

/-- Cofinal finite samples with those same uniform exponents imply
the corresponding asymptotic pressure lower bound. No limit law
for the samples is needed. -/
theorem negativePressure_ge_of_cofinalWordFamilies {b : ℕ} (hb : 2≤b)
    (A : List (Fin b)→ℝ) (hA : IsWordEnergy A)
    (β h E : ℝ) (hβ : β≤0)
    (hs : ∀ N : ℕ,∃ n≥N,0<n ∧ ∃ S : Finset (Fin n→Fin b),
      (2 : ℝ)^((n : ℝ)*h)≤(S.card : ℝ) ∧
      ∀ w∈S,A (List.ofFn w)≤(n : ℝ)*E) :
    h+β*E≤wordPressure A β := by
  have hfreq : ∃ᶠ n : ℕ in atTop,h+β*E≤pressureAtLength A β n := by
    rw [frequently_atTop]
    intro N
    obtain ⟨n,hn,hnpos,S,hcard,henergy⟩ := hs N
    exact ⟨n,hn,negativePressureAtLength_ge_of_wordFamily A β h E hβ
      n hnpos S hcard henergy⟩
  exact ge_of_tendsto_of_frequently ((energyPressure b hb A hA).1 β) hfreq

/-- The pressure line is exceeded if the entropy loss of a family of
deficit words is smaller than the negative-temperature energy gain. -/
theorem negativeNormal_excluded_of_deficitFamilies {b : ℕ} (hb : 2≤b)
    (A : List (Fin b)→ℝ) (hA : IsWordEnergy A)
    (β ε δ : ℝ) (hβ : β<0) (hgap : ε<(-β)*δ)
    (hs : ∀ N : ℕ,∃ n≥N,0<n ∧ ∃ S : Finset (Fin n→Fin b),
      (2 : ℝ)^((n : ℝ)*(logBits b-ε))≤(S.card : ℝ) ∧
      ∀ w∈S,A (List.ofFn w)≤(n : ℝ)*(uniformMeanEnergy A-δ)) :
    β∉normalTemperatures A := by
  have hp := negativePressure_ge_of_cofinalWordFamilies hb A hA
    β (logBits b-ε) (uniformMeanEnergy A-δ) hβ.le hs
  have hstrict : logBits b+β*uniformMeanEnergy A<
      (logBits b-ε)+β*(uniformMeanEnergy A-δ) := by
    calc
      _ = logBits b+β*uniformMeanEnergy A+0 := by ring
      _ < logBits b+β*uniformMeanEnergy A+((-β)*δ-ε) :=
        add_lt_add_of_le_of_lt (le_refl _) (sub_pos.mpr hgap)
      _ = _ := by ring
  intro h
  have he : wordPressure A β=logBits b+β*uniformMeanEnergy A := h
  exact (not_lt_of_ge he.le) (hstrict.trans_le hp)

end
end Agafonov.Algthermo

#print axioms Agafonov.Algthermo.negativePressureAtLength_ge_of_wordFamily
#print axioms Agafonov.Algthermo.negativePressure_ge_of_cofinalWordFamilies
#print axioms Agafonov.Algthermo.negativeNormal_excluded_of_deficitFamilies
