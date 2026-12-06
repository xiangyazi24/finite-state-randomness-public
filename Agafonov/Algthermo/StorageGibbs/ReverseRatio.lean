module
public import Agafonov.Algthermo.StorageGibbs.PrependCylinderIdentity
@[expose] public section

/-!
# Limits of reverse cylinder ratios

The reverse comparison in *Gibbs-generic likelihood ratios*, §2,
uses the averages of a continuous positive prepend weight over
nested cylinders. These averages have positive limits along every tape.
-/

namespace Agafonov.Algthermo.StorageGibbs

open Algthermo Filter MeasureTheory Topology

noncomputable section

private theorem coord_eq_of_prefix_eq {b : ℕ} {x y : ℕ → Fin b}
    {n i : ℕ} (hi : i < n) (h : prefixList x n = prefixList y n) : x i = y i :=
  congrFun (List.ofFn_injective h) (⟨i,hi⟩ : Fin n)

/-- The oscillation of a continuous observable around a specified tape
vanishes over its nested cylinders. -/
theorem continuous_prefix_eventually_close {b : ℕ} {F : (ℕ → Fin b) → ℝ}
    (hF : Continuous F) (z : ℕ → Fin b) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ y, prefixList y n = prefixList z n → dist (F y) (F z) < ε := by
  by_contra h
  rw [eventually_atTop] at h
  push Not at h
  choose n hn y hy using h
  have ht : Tendsto y atTop (𝓝 z) := by
    apply tendsto_pi_nhds.mpr
    intro i
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop (i+1)] with m hm
    exact (coord_eq_of_prefix_eq (by have := hn m; omega) (hy m).1).symm
  have htest := (hF.continuousAt.tendsto.comp ht).eventually
    (Metric.ball_mem_nhds (F z) hε)
  obtain ⟨m,hm⟩ := htest.exists
  exact (not_lt_of_ge (hy m).2) hm

/-- Continuous integrands have the same limit at a fixed tape as
their probability averages over its nested prefix cylinders. -/
theorem cylinderIntegral_ratio_tendsto {b : ℕ} (ν : Measure (ℕ → Fin b)) [IsProbabilityMeasure ν]
    (hpos : ∀ w, 0 < cylinderProbability ν w)
    (F : (ℕ → Fin b) → ℝ) (hF : Continuous F) (z : ℕ → Fin b) :
    Tendsto (fun n : ℕ => (∫ y in wordCylinder (prefixList z n), F y ∂ν) /
      cylinderProbability ν (prefixList z n)) atTop (𝓝 (F z)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [continuous_prefix_eventually_close hF z (ε/2) (by positivity)] with n hn
  let u := prefixList z n
  let W := wordCylinder u
  have hm : MeasurableSet W := measurableSet_wordCylinder _
  have hInt : IntegrableOn F W ν :=
    (hF.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace F)).integrableOn
  have hbounds (y : ℕ → Fin b) (hy : y ∈ W) : F z - ε/2 ≤ F y ∧ F y ≤ F z + ε/2 := by
    have he : prefixList y n = prefixList z n := by
      simpa only [W, u, wordCylinder, Set.mem_ofPred_eq, prefix_length] using hy
    have hc := hn y he
    rw [Real.dist_eq, abs_lt] at hc
    exact ⟨by linarith only [hc.1], by linarith only [hc.2]⟩
  have hlo := setIntegral_mono_on (integrable_const (F z - ε/2)).integrableOn hInt hm
    (fun y hy => (hbounds y hy).1)
  have hhi := setIntegral_mono_on hInt (integrable_const (F z + ε/2)).integrableOn hm
    (fun y hy => (hbounds y hy).2)
  simp only [setIntegral_const, smul_eq_mul] at hlo hhi
  change cylinderProbability ν u * (F z - ε/2) ≤ _ at hlo
  change _ ≤ cylinderProbability ν u * (F z + ε/2) at hhi
  have hleft : F z - ε/2 ≤ (∫ y in W, F y ∂ν) / cylinderProbability ν u :=
    (le_div_iff₀ (hpos u)).mpr (by rwa [mul_comm])
  have hright : (∫ y in W, F y ∂ν) / cylinderProbability ν u ≤ F z + ε/2 :=
    (div_le_iff₀ (hpos u)).mpr (by rwa [mul_comm])
  change dist ((∫ y in W, F y ∂ν) / cylinderProbability ν u) (F z) < ε
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith only [hleft,hright,hε]

/-- Stationarity of the continuous reverse weights gives the positive
limit of the ratio of a fixed prepended cylinder to its tail cylinder. -/
theorem reverse_cylinderRatio_tendsto {b : ℕ} (ν : Measure (ℕ → Fin b)) [IsProbabilityMeasure ν]
    (hpos : ∀ w, 0 < cylinderProbability ν w)
    (φ h : (ℕ → Fin b) → ℝ) (p : ℝ)
    (hφ : Continuous φ) (hh : Continuous h) (hp : ∀ x, 0 < h x)
    (hstat : ∀ f : (ℕ → Fin b) → ℝ, Continuous f →
      (∫ y, normalizedPrependOperator φ h p f y ∂ν) = ∫ y, f y ∂ν)
    (u : List (Fin b)) (z : ℕ → Fin b) :
    ∃ l : ℝ, 0 < l ∧ Tendsto (fun n : ℕ =>
      cylinderProbability ν (u++prefixList z n) / cylinderProbability ν (prefixList z n)) atTop (𝓝 l) := by
  let F := normalizedPrependWeight φ h p u
  have hF : Continuous F := normalizedPrependWeight_continuous φ h p hφ hh hp u
  refine ⟨F z,normalizedPrependWeight_pos φ h p hp u z, ?_⟩
  exact (cylinderIntegral_ratio_tendsto ν hpos F hF z).congr (fun n => by
    simp only [F, stationary_prepend_cylinderProbability φ h p hφ hh hp ν hstat u])

end

end Agafonov.Algthermo.StorageGibbs
