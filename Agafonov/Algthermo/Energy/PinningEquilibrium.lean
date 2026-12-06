module
public import Agafonov.Algthermo.CounterPinningPressure
public import Agafonov.Algthermo.GibbsBlockApproximation
public import Agafonov.Algthermo.NormalTemperatureEquilibria
public import Agafonov.Kamae1973.ShiftedNormalProfiles
@[expose] public section

/-!
# Free-start pinning equilibria

For the free-start pinning energy in §6 of *Partition functions of finite-state
energies and loss of normality*, differentiability also treats the critical
temperature. Stationary maximizers and their stochastic realizations give
localized equilibrium tapes.
-/

namespace Agafonov.Algthermo.Energy

open Filter Topology Algthermo

/-- A differentiable word pressure determines the mean energy of each
stationary maximizer by the supporting-line inequality. -/
theorem equilibriumMean_eq_deriv {b : ℕ} (hb : 2 ≤ b)
    (A : List (Fin b) → ℝ) (hA : IsWordEnergy A) (β : ℝ)
    (μ : BlockFamily (Fin b)) (hμ : IsEnergyEquilibrium A β μ)
    (hd : DifferentiableAt ℝ (wordPressure A) β) :
    lawMeanEnergy A μ = deriv (wordPressure A) β := by
  let e := lawMeanEnergy A μ
  have hs := stationaryEquilibrium_subgradient hb A hA β μ hμ
  have hm : IsLocalMin (wordPressure A - fun t : ℝ => t * e) β := by
    change ∀ᶠ t in 𝓝 β, wordPressure A β - β * e ≤ wordPressure A t - t * e
    apply Eventually.of_forall
    intro t
    calc
      wordPressure A β - β * e = wordPressure A β + (t - β) * e - t * e := by ring
      _ ≤ wordPressure A t - t * e := sub_le_sub_right (hs t) _
  have hh := hd.hasDerivAt.sub ((hasDerivAt_id' β).mul_const e)
  have hz := hm.hasDerivAt_eq_zero hh
  rw [one_mul] at hz
  exact (sub_eq_zero.mp hz).symm

/-- The free-start pressure has zero derivative throughout its flat region,
including the right endpoint. -/
theorem pinningDeriv_eq_zero {ε β : ℝ} (hε : 0 < ε) (hβ : β ≤ 1 / ε) :
    deriv (wordPressure (pinningEnergy ε)) β = 0 := by
  obtain ⟨_, _, _, hformula, _, hsmooth, _⟩ := pinningPressure ε hε
  have hdiff : DifferentiableAt ℝ (wordPressure (pinningEnergy ε)) β :=
    (hsmooth.differentiable (by norm_num)).differentiableAt
  have hflat : HasDerivWithinAt (wordPressure (pinningEnergy ε)) 0 (Set.Iic β) β := by
    apply (hasDerivWithinAt_const β (Set.Iic β) (1 : ℝ)).congr
    · intro t ht
      exact (hformula t).1.trans (ite_eq_left (le_trans (show t ≤ β from ht) hβ))
    · exact (hformula β).1.trans (ite_eq_left hβ)
  have hu := uniqueDiffWithinAt_Iic β
  exact (hdiff.hasDerivAt.hasDerivWithinAt.derivWithin hu).symm.trans
    (hflat.derivWithin hu)

/-- Normality of a tape is equivalent to uniformity of all its empirical
limit profiles. -/
theorem normal_iff_uniformProfiles {b : ℕ} (hb : 2 ≤ b) (x : ℕ → Fin b) :
    IsNormal x ↔ ∀ S μ, IsLimitProfile x S μ → IsUniformCylinderLaw μ := by
  have hbpos : 0 < b := by omega
  constructor
  · intro hn S μ hμ n w
    have hu := Kamae1973.limitProfile_of_weightedNormal
      ((isWeightedNormal_uniform_iff hbpos x).2 hn) hμ n
    simpa [LetterDistribution.uniform, inv_pow] using congrFun hu w
  · intro hu
    let rates : Set ℝ := {r | ∃ S μ, IsLimitProfile x S μ ∧ r = μ.entropyRate / Real.log b}
    have hrate (S : Set ℕ) (μ : BlockFamily (Fin b)) (hμ : IsLimitProfile x S μ) :
        μ.entropyRate / Real.log b = 1 := by
      rw [entropyRate_eq_uniform hbpos μ (hu S μ hμ)]
      exact div_self (Real.log_pos (by exact_mod_cast (show 1 < b by omega))).ne'
    have hset : rates = {1} := by
      ext r
      constructor
      · rintro ⟨S, μ, hμ, rfl⟩
        exact Set.mem_singleton_iff.mpr (hrate S μ hμ)
      · intro hr
        obtain ⟨S, _, μ, hμ⟩ := exists_isLimitProfile_subset x Set.univ Set.infinite_univ
        exact ⟨S, μ, hμ, (Set.mem_singleton_iff.mp hr).trans (hrate S μ hμ).symm⟩
    apply (finiteStateDimension_uniform_eq_one_iff_normal hb x).1
    have hdim : finiteStateDimension (LetterDistribution.uniform b hbpos) x = sInf rates :=
      (empiricalDimension b hb x).1
    simpa [hset] using hdim

end Agafonov.Algthermo.Energy

namespace Agafonov.Algthermo

open Filter Topology
open Agafonov.Algthermo.Energy

/-- The uniform law is the unique free-start pinning equilibrium through the
critical point. Above it, equilibrium tapes exist with the dimension given
by pressure and its derivative. -/
theorem PinningEquilibrium_holds : PinningEquilibriumStatement := by
  intro ε hε
  let A := pinningEnergy ε
  let P := wordPressure A
  let c := 1 / ε
  let α := LetterDistribution.uniform 2 (by decide)
  change (∀ β ≤ c, UniformUniqueEquilibrium A β ∧
      ∀ x, IsEquilibriumSequence A β x ↔ IsNormal x) ∧
    (∀ β > c, (∃ x, IsEquilibriumSequence A β x) ∧
      ∀ x, IsEquilibriumSequence A β x →
        finiteStateDimension α x = P β - β * deriv P β ∧
        finiteStateStrongDimension α x = P β - β * deriv P β ∧
        P β - β * deriv P β < 1) ∧
    Tendsto (fun β => P β - β * deriv P β) (nhdsWithin c (Set.Ioi c)) (𝓝 1)
  obtain ⟨hA, _, _, hformula, hN, hsmooth, _⟩ := pinningPressure ε hε
  have hb : 2 ≤ 2 := le_rfl
  have hdiff (β : ℝ) : DifferentiableAt ℝ P β :=
    (hsmooth.differentiable (by norm_num)).differentiableAt
  have hflat (β : ℝ) (hβ : β ≤ c) : P β = 1 := (hformula β).1.trans (ite_eq_left hβ)
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hbits : logBits (2 : ℝ) = 1 := div_self hlog.ne'
  refine ⟨?_, ?_, ?_⟩
  · intro β hβ
    have hmem : β ∈ normalTemperatures A := by
      rw [hN]
      exact hβ
    obtain ⟨μ, hu, hμ⟩ := uniformCylinder_equilibrium hb A hA β hmem
    have uniformMax (ν : BlockFamily (Fin 2)) (hν : IsEnergyEquilibrium A β ν) :
        IsUniformCylinderLaw ν := by
      have hz := (equilibriumMean_eq_deriv hb A hA β ν hν (hdiff β)).trans
        (pinningDeriv_eq_zero hε hβ)
      change ν.entropyRate / Real.log 2 + β * lawMeanEnergy A ν = P β at hν
      rw [hz, mul_zero, add_zero, hflat β hβ] at hν
      apply uniformCylinder_of_entropyRate (by decide)
      simpa only [one_mul, Nat.cast_ofNat] using (div_eq_iff hlog.ne').mp hν
    have huniq (ν : BlockFamily (Fin 2)) (hν : IsEnergyEquilibrium A β ν) : ν = μ :=
      cylinderFamily_eq_of_law ν μ (fun n w => (uniformMax ν hν n w).trans (hu n w).symm)
    refine ⟨⟨μ, hu, hμ, huniq⟩, ?_⟩
    intro x
    rw [normal_iff_uniformProfiles hb x]
    constructor
    · intro hx S ν hν
      exact uniformMax ν (hx S ν hν)
    · intro hx S ν hν
      have heq := cylinderFamily_eq_of_law ν μ
        (fun n w => (hx S ν hν n w).trans (hu n w).symm)
      exact heq ▸ hμ
  · intro β hβ
    have hpos := (one_div_pos.mpr hε).trans hβ
    obtain ⟨μ, hμ⟩ := positiveWordEnergy_equilibrium hb A hA β hpos.le
    refine ⟨equilibriumLaw_realized A β μ hμ, ?_⟩
    intro x hx
    obtain ⟨_, _, hdim, _, hn⟩ := equilibriumDimension 2 hb A hA β x hx
    have hout : β ∉ normalTemperatures A := by
      rw [hN]
      exact not_le_of_gt hβ
    have hd := hdim (hdiff β)
    have hd' : finiteStateDimension α x = P β - β * deriv P β := by
      simpa [hbits] using hd.1
    refine ⟨hd', hd.2.trans hd', ?_⟩
    rw [← hd']
    apply lt_of_le_of_ne (finiteStateDimension_le_one hb α ?_ x)
    · intro he
      exact hn hout ((finiteStateDimension_binary_eq_one_iff_normal x).1 he)
    · intro a
      change 0 < (2 : ℝ)⁻¹
      positivity
  · have hcont : Continuous (fun β => P β - β * deriv P β) :=
      hsmooth.continuous.sub (continuous_id.mul (hsmooth.continuous_deriv (by norm_num)))
    have hval : P c - c * deriv P c = 1 := by
      rw [hflat c le_rfl, pinningDeriv_eq_zero hε (β := c) le_rfl, mul_zero, sub_zero]
    have ht : Tendsto (fun β => P β - β * deriv P β) (nhdsWithin c (Set.Ioi c))
        (𝓝 (P c - c * deriv P c)) := hcont.continuousWithinAt
    rwa [hval] at ht

end Agafonov.Algthermo
