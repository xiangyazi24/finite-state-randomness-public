import Agafonov.Algthermo.WallDensityBounds
import Agafonov.NormalityDimension
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.ContDiff.Defs

/-!
# Pointwise wall microcanonical characterization

The entropy rates of marked empirical profiles have exactly the same
extrema as the rates of projected profiles. At a prescribed return
density the pressure inequality bounds every such rate. At a
subcritical or critical temperature a maximizing profile has zero
mark probability, since the pressure has derivative zero there.
-/

namespace Agafonov.Algthermo

open Filter Topology
open scoped BigOperators Classical

noncomputable section

/-- The normalized entropy rates of the marked empirical limit profiles. -/
def wallProfileRates (x : ℕ → Fin 2) : Set ℝ :=
  {r | ∃ S μ, IsLimitProfile (wallLift x) S μ ∧
    r = μ.entropyRate / Real.log 2}

theorem wallProfileRates_nonempty (x : ℕ → Fin 2) :
    (wallProfileRates x).Nonempty := by
  obtain ⟨S,_,μ,hμ⟩ := exists_isLimitProfile_subset (wallLift x)
    Set.univ Set.infinite_univ
  exact ⟨_, S, μ, hμ, rfl⟩

theorem wallProfileRates_bddBelow (x : ℕ → Fin 2) :
    BddBelow (wallProfileRates x) := by
  refine ⟨0,?_⟩
  rintro _ ⟨_,μ,_,rfl⟩
  exact wallRate_nonneg μ

theorem wallProfileRates_bddAbove (x : ℕ → Fin 2) (hx : StaysAboveWall x) :
    BddAbove (wallProfileRates x) := by
  refine ⟨1,?_⟩
  rintro _ ⟨S,μ,hμ,rfl⟩
  exact wallProfile_entropy_le_one x hx S μ hμ

/-- The rate sets of the projected tape and of the marked tape
coincide. In the difficult direction, take a further empirical
subsequence of the marked tape along the specified projected profile. -/
theorem wallProfileRates_eq_projected (x : ℕ → Fin 2) (hx : StaysAboveWall x) :
    wallProfileRates x =
      {r : ℝ | ∃ S ν, IsLimitProfile x S ν ∧ r = ν.entropyRate / Real.log 2} := by
  ext r
  constructor
  · rintro ⟨S,μ,hμ,hr⟩
    refine ⟨S,Kamae1973.firstMarginal μ,wallProfile_firstMarginal x S μ hμ,?_⟩
    exact hr.trans (congrArg (fun t : ℝ => t / Real.log 2)
      (wallProfile_entropyRate x hx S μ hμ))
  · rintro ⟨S,ν,hν,hr⟩
    obtain ⟨T,hT,μ,hμ⟩ := exists_isLimitProfile_subset (wallLift x) S hν.1
    have hνT := isLimitProfile_of_subset x ν hν hT hμ.1
    have hproj := wallProfile_firstMarginal x T μ hμ
    letI : NeBot (atTop ⊓ Filter.principal T) := by
      rw [← Nat.cofinite_eq_atTop]
      exact hμ.1.cofinite_inf_principal_neBot
    have hlaw : ν.law = (Kamae1973.firstMarginal μ).law := by
      funext n w
      exact tendsto_nhds_unique (hνT.2 n w) (hproj.2 n w)
    have he : ν.entropyRate = (Kamae1973.firstMarginal μ).entropyRate := by
      unfold BlockFamily.entropyRate BlockFamily.blockEntropy
      rw [hlaw]
    refine ⟨T,μ,hμ,?_⟩
    rw [wallProfile_entropyRate x hx T μ hμ, ← he]
    exact hr

/-- Ordinary and strong finite-state dimensions are respectively the
infimum and supremum of the marked normalized entropy rates. -/
theorem wallDimensions_profileRates (x : ℕ → Fin 2) (hx : StaysAboveWall x) :
    finiteStateDimension (LetterDistribution.uniform 2 (by decide)) x =
        sInf (wallProfileRates x) ∧
      finiteStateStrongDimension (LetterDistribution.uniform 2 (by decide)) x =
        sSup (wallProfileRates x) := by
  rw [wallProfileRates_eq_projected x hx]
  have h := empiricalDimension 2 (by decide) x
  dsimp only at h
  simpa only [Nat.cast_ofNat] using h

/-- The ordinary dimension is at most the rate of each marked limit profile. -/
theorem wallDimension_le_profile (x : ℕ → Fin 2) (hx : StaysAboveWall x)
    (S : Set ℕ) (μ : BlockFamily (Fin 2 × Bool))
    (hμ : IsLimitProfile (wallLift x) S μ) :
    finiteStateDimension (LetterDistribution.uniform 2 (by decide)) x ≤
      μ.entropyRate / Real.log 2 := by
  rw [(wallDimensions_profileRates x hx).1]
  exact csInf_le (wallProfileRates_bddBelow x) ⟨S,μ,hμ,rfl⟩

/-- If all marked profiles have one normalized entropy rate, both
finite-state dimensions equal that rate. -/
theorem wallDimensions_of_constantRate (x : ℕ → Fin 2) (hx : StaysAboveWall x)
    (r : ℝ)
    (h : ∀ S μ, IsLimitProfile (wallLift x) S μ → μ.entropyRate / Real.log 2 = r) :
    finiteStateDimension (LetterDistribution.uniform 2 (by decide)) x = r ∧
      finiteStateStrongDimension (LetterDistribution.uniform 2 (by decide)) x = r := by
  have he : wallProfileRates x = {r} := by
    ext t
    constructor
    · rintro ⟨S,μ,hμ,rfl⟩
      exact Set.mem_singleton_iff.mpr (h S μ hμ)
    · intro ht
      have ht' := Set.mem_singleton_iff.mp ht
      obtain ⟨u,hu⟩ := wallProfileRates_nonempty x
      obtain ⟨S,μ,hμ,_⟩ := hu
      exact ⟨S,μ,hμ,ht'.trans (h S μ hμ).symm⟩
  obtain ⟨hD,hU⟩ := wallDimensions_profileRates x hx
  rw [he, csInf_singleton] at hD
  rw [he, csSup_singleton] at hU
  exact ⟨hD,hU⟩

/-- The upper dimension uses the lower return-density extremum and
the ordinary dimension uses the upper extremum. -/
theorem wallDimensions_densityBounds (ε : ℝ) (hε : 0 < ε)
    (x : ℕ → Fin 2) (hx : StaysAboveWall x) :
    finiteStateStrongDimension (LetterDistribution.uniform 2 (by decide)) x ≤
        wallEntropy (liminf (returnDensity x) atTop) ∧
      finiteStateDimension (LetterDistribution.uniform 2 (by decide)) x ≤
        wallEntropy (limsup (returnDensity x) atTop) := by
  obtain ⟨⟨S,μ,hμ,hlo⟩,⟨T,ν,hν,hhi⟩⟩ := wallDensity_extrema_profiles x
  have hmin : liminf (returnDensity x) atTop ∈ Set.Icc 0 (1/2) := by
    rw [← hlo]
    exact ⟨wallMarkMass_nonneg μ,wallProfile_mass_le_half ε hε x hx S μ hμ⟩
  have hmax : limsup (returnDensity x) atTop ∈ Set.Icc 0 (1/2) := by
    rw [← hhi]
    exact ⟨wallMarkMass_nonneg ν,wallProfile_mass_le_half ε hε x hx T ν hν⟩
  constructor
  · rw [(wallDimensions_profileRates x hx).2]
    apply csSup_le (wallProfileRates_nonempty x)
    rintro _ ⟨R,κ,hκ,rfl⟩
    exact wallProfile_entropy_bound ε hε x hx R κ hκ _ hmin
      (wallProfile_density_between x R κ hκ).1
  · exact (wallDimension_le_profile x hx T ν hν).trans
      (wallProfile_entropy_bound ε hε x hx T ν hν _ hmax hhi.symm.le)

/-- Convergence of the return density identifies the mark mass of
every marked profile with the prescribed density. -/
theorem wallProfile_mass_of_densityLimit (x : ℕ → Fin 2)
    (r : ℝ) (hr : Tendsto (returnDensity x) atTop (𝓝 r))
    (S : Set ℕ) (μ : BlockFamily (Fin 2 × Bool))
    (hμ : IsLimitProfile (wallLift x) S μ) :
    wallMarkMass μ = r := by
  letI : NeBot (atTop ⊓ Filter.principal S) := by
    rw [← Nat.cofinite_eq_atTop]
    exact hμ.1.cofinite_inf_principal_neBot
  exact tendsto_nhds_unique (wallProfile_returnDensity x S μ hμ)
    (hr.mono_left inf_le_left)

/-- At an interior limiting density, ordinary dimension attains the
entropy bound exactly when every marked profile attains pressure.
In that case strong dimension has the same value. -/
theorem wallLocalized_characterization (ε : ℝ) (hε : 0 < ε)
    (x : ℕ → Fin 2) (hx : StaysAboveWall x)
    (r : ℝ) (hr : r ∈ Set.Ioo 0 (1/2))
    (hd : Tendsto (returnDensity x) atTop (𝓝 r)) :
    let β := logBits (2 * (1 - r) / (1 - 2 * r)) / ε
    (finiteStateDimension (LetterDistribution.uniform 2 (by decide)) x = wallEntropy r ↔
      WallEquilibrium ε β x) ∧
    (WallEquilibrium ε β x →
      finiteStateStrongDimension (LetterDistribution.uniform 2 (by decide)) x = wallEntropy r) := by
  let β := logBits (2 * (1 - r) / (1 - 2 * r)) / ε
  change (_ = wallEntropy r ↔ WallEquilibrium ε β x) ∧
    (WallEquilibrium ε β x → _ = wallEntropy r)
  have hp : pinningFreePressure ε β - β * ε * r = wallEntropy r :=
    wallEntropy_localized_value ε r hε hr
  have he (h : WallEquilibrium ε β x) :
      ∀ S μ, IsLimitProfile (wallLift x) S μ →
        μ.entropyRate / Real.log 2 = wallEntropy r := by
    intro S μ hμ
    have hm := wallProfile_mass_of_densityLimit x r hd S μ hμ
    have hfree := h.2 S μ hμ
    change μ.entropyRate / Real.log 2 + β * ε * wallMarkMass μ =
      pinningFreePressure ε β at hfree
    rw [hm] at hfree
    exact (eq_sub_iff_add_eq.mpr hfree).trans hp
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro hD
    refine ⟨hx,?_⟩
    intro S μ hμ
    have hm := wallProfile_mass_of_densityLimit x r hd S μ hμ
    have hlo := wallDimension_le_profile x hx S μ hμ
    rw [hD] at hlo
    have hhi := wallProfile_entropy_interior ε hε x hx S μ hμ r hr hm.symm.le
    have hrate := le_antisymm hhi hlo
    change μ.entropyRate / Real.log 2 + β * ε * wallMarkMass μ =
      pinningFreePressure ε β
    rw [hm, hrate, ← hp]
    ring
  · intro h
    exact (wallDimensions_of_constantRate x hx (wallEntropy r) (he h)).1
  · intro h
    exact (wallDimensions_of_constantRate x hx (wallEntropy r) (he h)).2

/-- The pressure is at least one at every real temperature. -/
theorem wallPressure_ge_one (ε : ℝ) (hε : 0 < ε) (β : ℝ) :
    1 ≤ pinningFreePressure ε β := by
  by_cases hb : β ≤ 1 / ε
  · rw [pinningFreePressure, if_pos hb]
  · exact (pinningFreePressure_gt_one hε (lt_of_not_ge hb)).le

/-- Every maximizing affine support at a subcritical or critical
temperature has slope zero. This uses the proved C¹ pressure,
rather than a uniqueness theorem for a renewal process. -/
theorem wallCritical_supportingSlope_zero (ε : ℝ) (hε : 0 < ε)
    (β e : ℝ) (hβ : β ≤ 1 / ε)
    (he : ∀ t : ℝ, pinningFreePressure ε β + (t-β)*e ≤ pinningFreePressure ε t) :
    e = 0 := by
  let P := pinningFreePressure ε
  obtain ⟨_,_,_,_,_,hC,_⟩ := pinningPressure ε hε
  have hP : wordPressure (pinningEnergy ε) = P :=
    funext (PinningEstimate.free_pinning_pressure_eq hε)
  have hcont : ContDiff ℝ 1 P := by
    rw [← hP]
    exact hC
  have hdiff : DifferentiableAt ℝ P β := hcont.differentiable_one β
  have hmin : IsLocalMin P β := by
    change ∀ᶠ t in 𝓝 β, P β ≤ P t
    apply Eventually.of_forall
    intro t
    have hbase : P β = 1 := if_pos hβ
    rw [hbase]
    exact wallPressure_ge_one ε hε t
  have hderiv : deriv P β = 0 := hmin.hasDerivAt_eq_zero hdiff.hasDerivAt
  have hmin' : IsLocalMin (P - (fun t : ℝ => t*e)) β := by
    change ∀ᶠ t in 𝓝 β, P β - β*e ≤ P t - t*e
    apply Eventually.of_forall
    intro t
    calc
      P β - β*e = P β + (t-β)*e - t*e := by ring
      _ ≤ P t - t*e := sub_le_sub_right (he t) _
  have hid : HasDerivAt (fun t : ℝ => t) 1 β := hasDerivAt_id' β
  have hD : HasDerivAt (P - (fun t : ℝ => t*e)) (deriv P β-e) β := by
    simpa only [one_mul] using hdiff.hasDerivAt.sub (hid.mul_const e)
  have hzero := hmin'.hasDerivAt_eq_zero hD
  rw [hderiv] at hzero
  exact (sub_eq_zero.mp hzero).symm

/-- Normality forces both maximal projected entropy and zero mark mass
in every marked empirical profile. -/
theorem wallNormal_profile (x : ℕ → Fin 2) (hx : StaysAboveWall x)
    (hn : IsNormal x) (S : Set ℕ) (μ : BlockFamily (Fin 2 × Bool))
    (hμ : IsLimitProfile (wallLift x) S μ) :
    μ.entropyRate / Real.log 2 = 1 ∧ wallMarkMass μ = 0 := by
  have hD := (finiteStateDimension_binary_eq_one_iff_normal x).2 hn
  have hlo := wallDimension_le_profile x hx S μ hμ
  rw [hD] at hlo
  have hrate := le_antisymm (wallProfile_entropy_le_one x hx S μ hμ) hlo
  have h := wallProfile_variational 1 zero_lt_one x hx S μ hμ 1
  have hp : pinningFreePressure 1 1 = 1 := by
    unfold pinningFreePressure
    rw [if_pos (by norm_num : (1 : ℝ) ≤ 1/1)]
  rw [hp, hrate] at h
  simp only [one_mul] at h
  have hm : wallMarkMass μ ≤ 0 := by
    calc
      wallMarkMass μ = (1 + wallMarkMass μ) - 1 := by ring
      _ ≤ 1 - 1 := sub_le_sub_right h _
      _ = 0 := sub_self _
  exact ⟨hrate, le_antisymm hm (wallMarkMass_nonneg μ)⟩

/-- Any equilibrium at a subcritical or critical temperature has
maximal entropy: its supporting slope is zero, hence its mark mass
vanishes, including when the temperature is zero or negative. -/
theorem wallColdEquilibrium_profile (ε : ℝ) (hε : 0 < ε)
    (β : ℝ) (hβ : β ≤ 1 / ε) (x : ℕ → Fin 2)
    (h : WallEquilibrium ε β x) (S : Set ℕ) (μ : BlockFamily (Fin 2 × Bool))
    (hμ : IsLimitProfile (wallLift x) S μ) :
    μ.entropyRate / Real.log 2 = 1 ∧ wallMarkMass μ = 0 := by
  have he := h.2 S μ hμ
  change μ.entropyRate / Real.log 2 + β * ε * wallMarkMass μ =
    pinningFreePressure ε β at he
  have hs (t : ℝ) : pinningFreePressure ε β + (t-β)*(ε*wallMarkMass μ) ≤
      pinningFreePressure ε t := by
    rw [← he]
    calc
      _ = μ.entropyRate / Real.log 2 + t * ε * wallMarkMass μ := by ring
      _ ≤ _ := wallProfile_variational ε hε x h.1 S μ hμ t
  have hz := wallCritical_supportingSlope_zero ε hε β _ hβ hs
  have hm := (mul_eq_zero.mp hz).resolve_left hε.ne'
  rw [hm, mul_zero, add_zero, pinningFreePressure, if_pos hβ] at he
  exact ⟨he,hm⟩

/-- Normal wall tapes are precisely the equilibrium tapes for any
subcritical or critical temperature. -/
theorem wallColdEquilibrium_iff_normal (ε : ℝ) (hε : 0 < ε)
    (x : ℕ → Fin 2) (hx : StaysAboveWall x) (β : ℝ) (hβ : β ≤ 1 / ε) :
    IsNormal x ↔ WallEquilibrium ε β x := by
  constructor
  · intro hn
    refine ⟨hx,?_⟩
    intro S μ hμ
    obtain ⟨hr,hm⟩ := wallNormal_profile x hx hn S μ hμ
    change μ.entropyRate / Real.log 2 + β * ε * wallMarkMass μ =
      pinningFreePressure ε β
    rw [hr, hm, mul_zero, add_zero, pinningFreePressure, if_pos hβ]
  · intro h
    apply (finiteStateDimension_binary_eq_one_iff_normal x).1
    exact (wallDimensions_of_constantRate x hx 1
      (fun S μ hμ => (wallColdEquilibrium_profile ε hε β hβ x h S μ hμ).1)).1

/-- Normality on a wall tape implies that its physical return
density converges to zero. -/
theorem wallNormal_returnDensity (x : ℕ → Fin 2) (hx : StaysAboveWall x)
    (hn : IsNormal x) : Tendsto (returnDensity x) atTop (𝓝 0) := by
  have h := Kamae1973.empiricalObservable_tendsto_of_all_limitProfiles
    (wallLift x) 1 wallMarkObservable 0 (fun S μ hμ => by
      rw [wallMarkMass_expectation]
      exact (wallNormal_profile x hx hn S μ hμ).2)
  simpa only [wallReturnDensity_observable] using h

/-- The pointwise hard-wall microcanonical spectrum, with the
ordinary and strong dimensions at their respective density extrema. -/
theorem wallMicrocanonical : WallMicrocanonicalStatement := by
  intro ε hε x hx
  dsimp only
  obtain ⟨hU,hD⟩ := wallDimensions_densityBounds ε hε x hx
  refine ⟨hU,hD,?_,?_,?_,wallNormal_returnDensity x hx⟩
  · intro r hr hd
    exact wallLocalized_characterization ε hε x hx r hr hd
  · constructor
    · intro hn β hβ
      exact (wallColdEquilibrium_iff_normal ε hε x hx β hβ).1 hn
    · intro h
      exact (wallColdEquilibrium_iff_normal ε hε x hx (1/ε) le_rfl).2
        (h _ le_rfl)
  · constructor
    · intro hn
      exact ⟨1/ε,le_rfl,
        (wallColdEquilibrium_iff_normal ε hε x hx (1/ε) le_rfl).1 hn⟩
    · rintro ⟨β,hβ,h⟩
      exact (wallColdEquilibrium_iff_normal ε hε x hx β hβ).2 h

end
end Agafonov.Algthermo

#print axioms Agafonov.Algthermo.wallProfileRates_nonempty
#print axioms Agafonov.Algthermo.wallProfileRates_bddBelow
#print axioms Agafonov.Algthermo.wallProfileRates_bddAbove
#print axioms Agafonov.Algthermo.wallProfileRates_eq_projected
#print axioms Agafonov.Algthermo.wallDimensions_profileRates
#print axioms Agafonov.Algthermo.wallDimension_le_profile
#print axioms Agafonov.Algthermo.wallDimensions_of_constantRate
#print axioms Agafonov.Algthermo.wallDimensions_densityBounds
#print axioms Agafonov.Algthermo.wallProfile_mass_of_densityLimit
#print axioms Agafonov.Algthermo.wallLocalized_characterization
#print axioms Agafonov.Algthermo.wallPressure_ge_one
#print axioms Agafonov.Algthermo.wallCritical_supportingSlope_zero
#print axioms Agafonov.Algthermo.wallNormal_profile
#print axioms Agafonov.Algthermo.wallColdEquilibrium_profile
#print axioms Agafonov.Algthermo.wallColdEquilibrium_iff_normal
#print axioms Agafonov.Algthermo.wallNormal_returnDensity
#print axioms Agafonov.Algthermo.wallMicrocanonical
