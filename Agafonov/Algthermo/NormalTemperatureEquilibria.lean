import Agafonov.Algthermo.EquilibriumDimension
import Agafonov.Kamae1973.BlockEntropyRatios
import Agafonov.Kamae1973.FiniteEntropy
import Mathlib.Topology.Order.Monotone

/-!
# The normal interval and its uniform equilibrium

These consequences of the pressure and stationary variational bounds
hold for arbitrary word energies. At a point strictly between two
normal temperatures, the equilibrium supporting slope must be the
uniform mean energy. Maximal entropy then identifies every cylinder.
-/

namespace Agafonov.Algthermo

open Filter Topology
open scoped BigOperators Classical

noncomputable section

/-- A closed order-connected normal set containing zero has only
the three possible positive halves. -/
theorem normalTemperatures_positive_shape {b : ℕ} (hb : 2 ≤ b)
    (A : List (Fin b) → ℝ) (hA : IsWordEnergy A) :
    normalTemperatures A ∩ Set.Ioi 0 = ∅ ∨
      (∃ c : ℝ, 0 < c ∧
        normalTemperatures A ∩ Set.Ioi 0 = Set.Ioc 0 c) ∨
      normalTemperatures A ∩ Set.Ioi 0 = Set.Ioi 0 := by
  let N := normalTemperatures A
  have hp := energyPressure b hb A hA
  have hz : (0 : ℝ) ∈ N := hp.2.2.2.2.1
  have hc : IsClosed N := hp.2.2.2.2.2.1
  have hconn : Set.OrdConnected N := hp.2.2.2.2.2.2
  change N ∩ Set.Ioi 0 = ∅ ∨
      (∃ c : ℝ, 0 < c ∧ N ∩ Set.Ioi 0 = Set.Ioc 0 c) ∨
      N ∩ Set.Ioi 0 = Set.Ioi 0
  by_cases hpos : ∃ x ∈ N, (0 : ℝ) < x
  · obtain ⟨x, hx, hxpos⟩ := hpos
    by_cases hbound : BddAbove N
    · let c := sSup N
      have hcmem : c ∈ N := hc.csSup_mem ⟨0, hz⟩ hbound
      have hcpos : 0 < c := hxpos.trans_le (le_csSup hbound hx)
      right
      left
      refine ⟨c, hcpos, ?_⟩
      ext y
      constructor
      · intro hy
        exact ⟨hy.2, le_csSup hbound hy.1⟩
      · intro hy
        exact ⟨hconn.out hz hcmem ⟨hy.1.le, hy.2⟩, hy.1⟩
    · right
      right
      ext y
      constructor
      · exact fun hy => hy.2
      · intro hy
        have he : ∃ z ∈ N, y < z := by
          by_cases H : ∃ z ∈ N, y < z
          · exact H
          · exfalso
            apply hbound
            refine ⟨y, ?_⟩
            intro z hz'
            exact le_of_not_gt (fun h => H ⟨z, hz', h⟩)
        obtain ⟨z, hz', hyz⟩ := he
        exact ⟨hconn.out hz hz' ⟨hy.le, hyz.le⟩, hy⟩
  · left
    ext y
    constructor
    · intro hy
      exact (hpos ⟨y, hy.1, hy.2⟩).elim
    · intro hy
      exact (Set.notMem_empty y hy).elim

/-- A wordwise lower bound on energy forces the entire nonpositive
temperature ray onto the normal line. -/
theorem normalTemperatures_of_wordBound {b : ℕ} (hb : 2 ≤ b)
    (A : List (Fin b) → ℝ) (hA : IsWordEnergy A)
    (hword : ∀ w, uniformMeanEnergy A * (w.length : ℝ) ≤ A w)
    (β : ℝ) (hβ : β ≤ 0) : β ∈ normalTemperatures A := by
  have hbpos : 0 < b := by omega
  have hbR : (0 : ℝ) < b := Nat.cast_pos.mpr hbpos
  let m := uniformMeanEnergy A
  have hpartition (n : ℕ) :
      wordPartition A β n ≤ (b : ℝ)^n * (2 : ℝ)^(β*m*(n : ℝ)) := by
    unfold wordPartition
    calc
      _ ≤ ∑ _w : Fin n → Fin b, (2 : ℝ)^(β*m*(n : ℝ)) := by
        apply Finset.sum_le_sum
        intro w _
        apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
        have H : m * (n : ℝ) ≤ A (List.ofFn w) := by
          simpa only [List.length_ofFn] using hword (List.ofFn w)
        calc
          β * A (List.ofFn w) ≤ β * (m * (n : ℝ)) :=
            mul_le_mul_of_nonpos_left H hβ
          _ = _ := by ring
      _ = _ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun,
          Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow]
  have hpos (n : ℕ) : 0 < wordPartition A β n := by
    let w : Fin n → Fin b := fun _ => ⟨0, hbpos⟩
    have hterm : (0 : ℝ) < (2 : ℝ)^(β * A (List.ofFn w)) :=
      Real.rpow_pos_of_pos (by norm_num) _
    apply hterm.trans_le
    unfold wordPartition
    exact Finset.single_le_sum
      (fun u _ => (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2)
        (β * A (List.ofFn u))).le) (Finset.mem_univ w)
  have hlog : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hfinite : ∀ᶠ n : ℕ in atTop,
      pressureAtLength A β n ≤ logBits b + β*m := by
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    have hnR : (0 : ℝ) < n := by exact_mod_cast (Nat.succ_le_iff.mp hn)
    have hle := Real.log_le_log (hpos n) (hpartition n)
    have hlogid :
        logBits ((b : ℝ)^n * (2 : ℝ)^(β*m*(n : ℝ))) =
          (logBits b + β*m) * (n : ℝ) := by
      unfold logBits
      rw [Real.log_mul (pow_ne_zero n hbR.ne')
        (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) _).ne',
        Real.log_pow, Real.log_rpow (by norm_num : (0 : ℝ) < 2)]
      field_simp [hlog.ne']
    apply (div_le_iff₀ hnR).2
    calc
      logBits (wordPartition A β n) ≤
          logBits ((b : ℝ)^n * (2 : ℝ)^(β*m*(n : ℝ))) :=
        div_le_div_of_nonneg_right hle hlog.le
      _ = _ := hlogid
  have hp := energyPressure b hb A hA
  have hu : wordPressure A β ≤ logBits b + β*m :=
    le_of_tendsto (hp.1 β) hfinite
  change wordPressure A β = logBits b + β * m
  exact le_antisymm hu (hp.2.2.2.1 β)

/-- The uniform stationary cylinder family exists on every nonempty
finite alphabet and has its exact normalized word probabilities. -/
def uniformCylinderFamily (b : ℕ) (hb : 0 < b) : BlockFamily (Fin b) where
  law n _ := ((b : ℝ)^n)⁻¹
  nonneg n _ := inv_nonneg.mpr (pow_nonneg (Nat.cast_nonneg b) n)
  normalized n := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow]
    exact mul_inv_cancel₀ (pow_ne_zero n (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hb)))
  prefix_consistent n _ := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [pow_succ, mul_inv_rev, ← mul_assoc,
      mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hb)), one_mul]
  shift_invariant n _ := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [pow_succ, mul_inv_rev, ← mul_assoc,
      mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hb)), one_mul]

/-- Two stationary laws with equal cylinder coordinates are equal. -/
theorem cylinderFamily_eq_of_law {b : ℕ} (μ ν : BlockFamily (Fin b))
    (h : ∀ n w, μ.law n w = ν.law n w) : μ = ν := by
  have he : μ.law = ν.law := funext (fun n => funext (h n))
  cases μ
  cases ν
  cases he
  rfl

/-- The finite Gibbs gap against the uniform law is exactly the
difference between maximum block entropy and actual block entropy. -/
private theorem uniform_block_gap {b : ℕ} (hb : 0 < b)
    (μ : BlockFamily (Fin b)) (n : ℕ) :
    (∑ w : Fin n → Fin b,
      (μ.law n w * (Real.log (μ.law n w) -
        Real.log (((b : ℝ)^n)⁻¹)) -
        (μ.law n w - ((b : ℝ)^n)⁻¹))) =
      (n : ℝ) * Real.log b - μ.blockEntropy n := by
  have hnorm : (∑ _w : Fin n → Fin b, ((b : ℝ)^n)⁻¹) = 1 :=
    (uniformCylinderFamily b hb).normalized n
  have hneg : μ.blockEntropy n =
      -(∑ w : Fin n → Fin b, μ.law n w * Real.log (μ.law n w)) := by
    unfold BlockFamily.blockEntropy finiteLawEntropy
    calc
      _ = ∑ w : Fin n → Fin b, -(μ.law n w * Real.log (μ.law n w)) := by
        apply Finset.sum_congr rfl
        intro w _
        unfold Real.negMulLog
        ring
      _ = _ := Finset.sum_neg_distrib
        (fun w : Fin n → Fin b => μ.law n w * Real.log (μ.law n w))
  rw [Real.log_inv, Real.log_pow]
  have hconst :
      (∑ w : Fin n → Fin b, μ.law n w * (-((n : ℝ) * Real.log b))) =
        -((n : ℝ) * Real.log b) := by
    rw [← Finset.sum_mul, μ.normalized n, one_mul]
  have hdiff :
      (∑ w : Fin n → Fin b, (μ.law n w - ((b : ℝ)^n)⁻¹)) = 0 := by
    rw [Finset.sum_sub_distrib, μ.normalized n, hnorm, sub_self]
  calc
    _ = ((∑ w : Fin n → Fin b, μ.law n w * Real.log (μ.law n w)) -
          ∑ w : Fin n → Fin b, μ.law n w * (-((n : ℝ) * Real.log b))) -
          ∑ w : Fin n → Fin b, (μ.law n w - ((b : ℝ)^n)⁻¹) := by
      simp only [Finset.sum_sub_distrib, mul_sub]
    _ = _ := by rw [hconst, hdiff, hneg]; ring

/-- Block entropy is bounded above by the uniform value, with
equality only at the uniform cylinder probabilities. -/
theorem blockEntropy_uniform_bound {b : ℕ} (hb : 0 < b)
    (μ : BlockFamily (Fin b)) (n : ℕ) :
    μ.blockEntropy n ≤ (n : ℝ) * Real.log b ∧
      (μ.blockEntropy n = (n : ℝ) * Real.log b →
        ∀ w, μ.law n w = ((b : ℝ)^n)⁻¹) := by
  let u : ℝ := ((b : ℝ)^n)⁻¹
  have hu : 0 < u := inv_pos.mpr (pow_pos (Nat.cast_pos.mpr hb) n)
  let g : (Fin n → Fin b) → ℝ := fun w =>
    μ.law n w * (Real.log (μ.law n w) - Real.log u) - (μ.law n w - u)
  have hg (w : Fin n → Fin b) : 0 ≤ g w :=
    gibbsGap_nonneg (μ.nonneg n w) hu.le (fun _ => hu)
  have he : (∑ w, g w) = (n : ℝ) * Real.log b - μ.blockEntropy n :=
    uniform_block_gap hb μ n
  constructor
  · apply sub_nonneg.mp
    rw [← he]
    exact Finset.sum_nonneg (fun w _ => hg w)
  · intro h w
    have hzero : (∑ v, g v) = 0 := by rw [he, h, sub_self]
    have hz := (Finset.sum_eq_zero_iff_of_nonneg
      (fun v _ => hg v)).mp hzero w (Finset.mem_univ w)
    exact (gibbsGap_eq_zero_iff (μ.nonneg n w) hu.le (fun _ => hu)).mp hz

/-- Maximal entropy rate forces every cylinder to be uniform,
including the unique empty word. -/
theorem uniformCylinder_of_entropyRate {b : ℕ} (hb : 0 < b)
    (μ : BlockFamily (Fin b)) (h : μ.entropyRate = Real.log b) :
    IsUniformCylinderLaw μ := by
  intro n w
  by_cases hn : n = 0
  · subst n
    have hs : (∑ v : Fin 0 → Fin b, μ.law 0 v) = μ.law 0 w := by
      apply Finset.sum_eq_single w
      · intro v _ hv
        exact (hv (Subsingleton.elim v w)).elim
      · intro hw
        exact (hw (Finset.mem_univ w)).elim
    rw [μ.normalized 0] at hs
    simpa only [pow_zero, inv_one] using hs.symm
  · have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    have hl := Agafonov.Kamae1973.entropyRate_le_blockRatio μ (Nat.pos_of_ne_zero hn)
    rw [h] at hl
    have hl' : (n : ℝ) * Real.log b ≤ μ.blockEntropy n := by
      rw [mul_comm]
      exact (le_div_iff₀ hnR).1 hl
    exact (blockEntropy_uniform_bound hb μ n).2
      (le_antisymm (blockEntropy_uniform_bound hb μ n).1 hl') w

/-- The entropy rate of a uniform cylinder law equals the natural
logarithm of the alphabet size. -/
theorem uniformCylinder_entropyRate {b : ℕ} (μ : BlockFamily (Fin b))
    (hμ : IsUniformCylinderLaw μ) : μ.entropyRate = Real.log b := by
  have hblock (n : ℕ) : μ.blockEntropy n = (n : ℝ) * Real.log b := by
    have hterm (w : Fin n → Fin b) :
        Real.negMulLog (μ.law n w) =
          μ.law n w * ((n : ℝ) * Real.log b) := by
      have hlog : Real.log (μ.law n w) = -((n : ℝ) * Real.log b) := by
        rw [hμ n w, Real.log_inv, Real.log_pow]
      unfold Real.negMulLog
      rw [hlog]
      ring
    unfold BlockFamily.blockEntropy finiteLawEntropy
    simp_rw [hterm]
    rw [← Finset.sum_mul, μ.normalized n, one_mul]
  have heq : (fun k : ℕ => μ.blockEntropy (k + 1) / ((k + 1 : ℕ) : ℝ)) =
      fun _ : ℕ => Real.log (b : ℝ) := by
    funext k
    rw [hblock]
    have hk : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp [hk]
  have ht := Agafonov.Kamae1973.entropyRate_tendsto μ
  rw [heq] at ht
  exact tendsto_nhds_unique ht tendsto_const_nhds

/-- The stationary mean of a uniform cylinder law is the uniform
mean of the word energy. -/
theorem uniformCylinder_meanEnergy {b : ℕ} (hb : 2 ≤ b)
    (A : List (Fin b) → ℝ) (hA : IsWordEnergy A)
    (μ : BlockFamily (Fin b)) (hμ : IsUniformCylinderLaw μ) :
    lawMeanEnergy A μ = uniformMeanEnergy A := by
  have he := stationaryWordEnergy_tendsto A hA μ
  change Tendsto (fun n : ℕ =>
      (∑ w : Fin n → Fin b, μ.law n w * A (List.ofFn w)) / (n : ℝ))
    atTop (𝓝 (lawMeanEnergy A μ)) at he
  have heq : (fun n : ℕ =>
      (∑ w : Fin n → Fin b, μ.law n w * A (List.ofFn w)) / (n : ℝ)) =
      uniformEnergyAtLength A := by
    funext n
    unfold uniformEnergyAtLength
    simp_rw [hμ n]
    rw [← Finset.mul_sum]
    simp only [div_eq_mul_inv]
    ring
  rw [heq] at he
  exact tendsto_nhds_unique he (energyPressure b hb A hA).2.1

/-- At every normal temperature, the uniform cylinder family
attains the stationary variational bound. -/
theorem uniformCylinder_equilibrium {b : ℕ} (hb : 2 ≤ b)
    (A : List (Fin b) → ℝ) (hA : IsWordEnergy A)
    (β : ℝ) (hβ : β ∈ normalTemperatures A) :
    ∃ μ, IsUniformCylinderLaw μ ∧ IsEnergyEquilibrium A β μ := by
  let μ := uniformCylinderFamily b (by omega)
  have hu : IsUniformCylinderLaw μ := fun _ _ => rfl
  refine ⟨μ, hu, ?_⟩
  change μ.entropyRate / Real.log 2 + β * lawMeanEnergy A μ = wordPressure A β
  rw [uniformCylinder_entropyRate μ hu,
    uniformCylinder_meanEnergy hb A hA μ hu]
  exact hβ.symm

/-- An equilibrium at a temperature strictly between two normal
temperatures must have the normal supporting slope. -/
theorem equilibrium_mean_between_normal {b : ℕ} (hb : 2 ≤ b)
    (A : List (Fin b) → ℝ) (hA : IsWordEnergy A)
    (l β r : ℝ) (hl : l < β) (hr : β < r)
    (hlN : l ∈ normalTemperatures A) (hrN : r ∈ normalTemperatures A)
    (μ : BlockFamily (Fin b)) (hμ : IsEnergyEquilibrium A β μ) :
    lawMeanEnergy A μ = uniformMeanEnergy A := by
  let m := uniformMeanEnergy A
  let e := lawMeanEnergy A μ
  have hc := (energyPressure b hb A hA).2.2.2.2.2.2
  have hβN : β ∈ normalTemperatures A := hc.out hlN hrN ⟨hl.le, hr.le⟩
  have hlP : wordPressure A l = logBits b + l*m := hlN
  have hrP : wordPressure A r = logBits b + r*m := hrN
  have hβP : wordPressure A β = logBits b + β*m := hβN
  have hsub := stationaryEquilibrium_subgradient hb A hA β μ hμ
  have hlo : (β-l)*m ≤ (β-l)*e := by
    calc
      (β-l)*m = wordPressure A β - wordPressure A l := by
        rw [hβP, hlP]
        ring
      _ ≤ wordPressure A β - (wordPressure A β + (l-β)*e) :=
        sub_le_sub_left (hsub l) _
      _ = _ := by ring
  have hhi : (r-β)*e ≤ (r-β)*m := by
    calc
      (r-β)*e = wordPressure A β + (r-β)*e - wordPressure A β := by ring
      _ ≤ wordPressure A r - wordPressure A β := sub_le_sub_right (hsub r) _
      _ = _ := by rw [hrP, hβP]; ring
  exact le_antisymm (le_of_mul_le_mul_left hhi (sub_pos.mpr hr))
    (le_of_mul_le_mul_left hlo (sub_pos.mpr hl))

/-- The uniform law is the unique equilibrium at every temperature
strictly between two normal temperatures. -/
theorem uniformUniqueEquilibrium_between_normal {b : ℕ} (hb : 2 ≤ b)
    (A : List (Fin b) → ℝ) (hA : IsWordEnergy A)
    (l β r : ℝ) (hl : l < β) (hr : β < r)
    (hlN : l ∈ normalTemperatures A) (hrN : r ∈ normalTemperatures A) :
    UniformUniqueEquilibrium A β := by
  have hc := (energyPressure b hb A hA).2.2.2.2.2.2
  have hβN : β ∈ normalTemperatures A := hc.out hlN hrN ⟨hl.le, hr.le⟩
  obtain ⟨μ, hu, heq⟩ := uniformCylinder_equilibrium hb A hA β hβN
  refine ⟨μ, hu, heq, ?_⟩
  intro ν hν
  have hm := equilibrium_mean_between_normal hb A hA l β r hl hr hlN hrN ν hν
  change ν.entropyRate / Real.log 2 + β * lawMeanEnergy A ν = wordPressure A β at hν
  have hline : wordPressure A β = logBits b + β * uniformMeanEnergy A := hβN
  rw [hm, hline] at hν
  have hent : ν.entropyRate / Real.log 2 = logBits b := add_right_cancel hν
  have hlog : Real.log (2 : ℝ) ≠ 0 :=
    (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne'
  have hent' : ν.entropyRate = Real.log b := by
    unfold logBits at hent
    have hmul := congrArg (fun x : ℝ => x * Real.log 2) hent
    change (ν.entropyRate / Real.log 2) * Real.log 2 =
      (Real.log b / Real.log 2) * Real.log 2 at hmul
    calc
      ν.entropyRate = (ν.entropyRate / Real.log 2) * Real.log 2 :=
        (div_mul_cancel₀ _ hlog).symm
      _ = (Real.log b / Real.log 2) * Real.log 2 := hmul
      _ = Real.log b := div_mul_cancel₀ _ hlog
  have hνu := uniformCylinder_of_entropyRate (by omega : 0 < b) ν hent'
  exact cylinderFamily_eq_of_law ν μ (fun n w => (hνu n w).trans (hu n w).symm)

/-- The interior positive-temperature uniqueness clause of the
finite-state transition contract follows from the general result. -/
theorem normalPositive_unique {b : ℕ} (hb : 2 ≤ b)
    (A : List (Fin b) → ℝ) (hA : IsWordEnergy A)
    (t : ℝ) (ht : 0 < t) (hc : ∃ c ∈ normalTemperatures A, t < c) :
    UniformUniqueEquilibrium A t := by
  obtain ⟨c, hcN, htc⟩ := hc
  exact uniformUniqueEquilibrium_between_normal hb A hA 0 t c ht htc
    (energyPressure b hb A hA).2.2.2.2.1 hcN

/-- If every negative temperature is normal, each has the uniform
law as its unique equilibrium. -/
theorem normalNegative_unique {b : ℕ} (hb : 2 ≤ b)
    (A : List (Fin b) → ℝ) (hA : IsWordEnergy A)
    (hneg : ∀ t : ℝ, t < 0 → t ∈ normalTemperatures A)
    (t : ℝ) (ht : t < 0) : UniformUniqueEquilibrium A t := by
  have hlt : t - 1 < t := sub_lt_self _ zero_lt_one
  exact uniformUniqueEquilibrium_between_normal hb A hA (t-1) t 0 hlt ht
    (hneg _ (hlt.trans ht)) (energyPressure b hb A hA).2.2.2.2.1

end
end Agafonov.Algthermo

#print axioms Agafonov.Algthermo.normalTemperatures_positive_shape
#print axioms Agafonov.Algthermo.normalTemperatures_of_wordBound
#print axioms Agafonov.Algthermo.cylinderFamily_eq_of_law
#print axioms Agafonov.Algthermo.blockEntropy_uniform_bound
#print axioms Agafonov.Algthermo.uniformCylinder_of_entropyRate
#print axioms Agafonov.Algthermo.uniformCylinder_entropyRate
#print axioms Agafonov.Algthermo.uniformCylinder_meanEnergy
#print axioms Agafonov.Algthermo.uniformCylinder_equilibrium
#print axioms Agafonov.Algthermo.equilibrium_mean_between_normal
#print axioms Agafonov.Algthermo.uniformUniqueEquilibrium_between_normal
#print axioms Agafonov.Algthermo.normalPositive_unique
#print axioms Agafonov.Algthermo.normalNegative_unique
