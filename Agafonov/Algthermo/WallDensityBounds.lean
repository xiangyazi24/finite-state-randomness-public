import Agafonov.Algthermo.WallVariational
import Agafonov.Algthermo.WallEntropyFormula
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Topology.Order.LiminfLimsup

/-!
# Entropy bounds at all return densities

The marked pressure inequality gives the interior entropy bound.
The elementary large-reward estimate bounds the return density by
one half. Continuity of negative x log x handles the closed endpoint
without evaluating the inverse temperature there.
-/

namespace Agafonov.Algthermo

open Filter Topology
open scoped BigOperators Classical

noncomputable section

theorem wallRate_nonneg (μ : BlockFamily (Fin 2 × Bool)) :
    0 ≤ μ.entropyRate / Real.log 2 := by
  apply div_nonneg _ (Real.log_pos (by norm_num)).le
  unfold BlockFamily.entropyRate
  apply le_ciInf
  intro k
  exact div_nonneg
    (finiteLawEntropy_nonneg (μ.law (k+1)) (μ.nonneg (k+1)) (μ.normalized (k+1)))
    (Nat.cast_nonneg _)

/-- Above the critical temperature the free pressure is at most
one half the reward exponent plus one half. -/
theorem wallPressure_halfBound (ε β : ℝ) (hε : 0 < ε)
    (hβ : 1 / ε < β) :
    pinningFreePressure ε β ≤ β * ε / 2 + 1 / 2 := by
  let u := (2 : ℝ) ^ (β * ε)
  have he : 1 < β * ε := (div_lt_iff₀ hε).1 hβ
  have hu : 2 < u := by
    calc
      (2 : ℝ) = (2 : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ < u := Real.rpow_lt_rpow_of_exponent_lt (by norm_num) he
  have hu0 : 0 < u := (by norm_num : (0 : ℝ) < 2).trans hu
  have hh : 1 ≤ u / 2 := (le_div_iff₀ (by norm_num : (0 : ℝ) < 2)).2
    (by simpa only [one_mul] using hu.le)
  have hle : u / 2 ≤ u - 1 := by
    calc
      u / 2 = u - u / 2 := by ring
      _ ≤ u - 1 := sub_le_sub_left hh _
  have hlog : logBits (u / 2) = β * ε - 1 := by
    unfold logBits
    have hlu : Real.log u = (β * ε) * Real.log 2 :=
      Real.log_rpow (by norm_num : (0 : ℝ) < 2) _
    have hL : Real.log (2 : ℝ) ≠ 0 := (Real.log_pos (by norm_num)).ne'
    rw [Real.log_div hu0.ne' (by norm_num : (2 : ℝ) ≠ 0), hlu,
      sub_div, mul_div_cancel_right₀ _ hL, div_self hL]
  have hl : β * ε - 1 ≤ logBits (u - 1) := by
    rw [← hlog]
    exact div_le_div_of_nonneg_right
      (Real.log_le_log (div_pos hu0 (by norm_num)) hle)
      (Real.log_pos (by norm_num)).le
  rw [pinningFreePressure, if_neg (not_le_of_gt hβ)]
  change β * ε - logBits (u - 1) / 2 ≤ β * ε / 2 + 1 / 2
  calc
    _ ≤ β * ε - (β * ε - 1) / 2 :=
      sub_le_sub_left (div_le_div_of_nonneg_right hl (by norm_num)) _
    _ = _ := by ring

/-- No marked wall limit law has more than one return per two steps.
The large-reward pressure bound proves this without a parity count. -/
theorem wallProfile_mass_le_half (ε : ℝ) (hε : 0 < ε)
    (x : ℕ → Fin 2) (hx : StaysAboveWall x)
    (S : Set ℕ) (μ : BlockFamily (Fin 2 × Bool))
    (hμ : IsLimitProfile (wallLift x) S μ) :
    wallMarkMass μ ≤ 1 / 2 := by
  by_cases hm : wallMarkMass μ ≤ 1 / 2
  · exact hm
  · exfalso
    let d := ε * (wallMarkMass μ - 1 / 2)
    have hd : 0 < d := mul_pos hε (sub_pos.mpr (lt_of_not_ge hm))
    let β := max (1 / ε + 1) (1 / d)
    have hβ : 1 / ε < β :=
      (lt_add_of_pos_right _ zero_lt_one).trans_le (le_max_left _ _)
    have hp : 1 ≤ β * d := by
      calc
        (1 : ℝ) = (1 / d) * d := (div_mul_cancel₀ _ hd.ne').symm
        _ ≤ β * d := mul_le_mul_of_nonneg_right (le_max_right _ _) hd.le
    have hv := wallProfile_variational ε hε x hx S μ hμ β
    have hq : β * d ≤ 1 / 2 := by
      calc
        β * d = β * ε * wallMarkMass μ - β * ε / 2 := by dsimp [d]; ring
        _ ≤ (μ.entropyRate / Real.log 2 + β * ε * wallMarkMass μ) -
            β * ε / 2 :=
          sub_le_sub_right (le_add_of_nonneg_left (wallRate_nonneg μ)) _
        _ ≤ (β * ε / 2 + 1 / 2) - β * ε / 2 :=
          sub_le_sub_right (hv.trans (wallPressure_halfBound ε β hε hβ)) _
        _ = 1 / 2 := by ring
    exact (not_le_of_gt (by norm_num : (1 / 2 : ℝ) < 1)) (hp.trans hq)

/-- At any strictly interior density below the profile's mark mass,
the corresponding positive temperature bounds the profile entropy. -/
theorem wallProfile_entropy_interior (ε : ℝ) (hε : 0 < ε)
    (x : ℕ → Fin 2) (hx : StaysAboveWall x)
    (S : Set ℕ) (μ : BlockFamily (Fin 2 × Bool))
    (hμ : IsLimitProfile (wallLift x) S μ)
    (r : ℝ) (hr : r ∈ Set.Ioo 0 (1 / 2)) (hm : r ≤ wallMarkMass μ) :
    μ.entropyRate / Real.log 2 ≤ wallEntropy r := by
  let β := logBits (2 * (1 - r) / (1 - 2 * r)) / ε
  have hβ : 0 < β :=
    (one_div_pos.mpr hε).trans (wallInverse_supercritical ε r hε hr)
  calc
    _ ≤ pinningFreePressure ε β - β * ε * wallMarkMass μ :=
      (le_sub_iff_add_le).2 (wallProfile_variational ε hε x hx S μ hμ β)
    _ ≤ pinningFreePressure ε β - β * ε * r :=
      sub_le_sub_left (mul_le_mul_of_nonneg_left hm (mul_nonneg hβ.le hε.le)) _
    _ = wallEntropy r := wallEntropy_localized_value ε r hε hr

/-- The apparent logarithmic singularity at one half is removable:
both logarithmic terms are negative-x-log-x expressions. -/
theorem wallEntropy_continuous : Continuous wallEntropy := by
  have h : wallEntropy = fun r : ℝ =>
      (1-r) - Real.negMulLog (1-r) / Real.log 2 +
        (Real.negMulLog (1-2*r) / Real.log 2) / 2 := by
    funext r
    unfold wallEntropy logBits Real.negMulLog
    ring
  rw [h]
  fun_prop

/-- The entropy bound holds on the entire closed density interval,
including zero and one half, and needs only a lower bound on the
profile's return mass. -/
theorem wallProfile_entropy_bound (ε : ℝ) (hε : 0 < ε)
    (x : ℕ → Fin 2) (hx : StaysAboveWall x)
    (S : Set ℕ) (μ : BlockFamily (Fin 2 × Bool))
    (hμ : IsLimitProfile (wallLift x) S μ)
    (r : ℝ) (hr : r ∈ Set.Icc 0 (1 / 2)) (hm : r ≤ wallMarkMass μ) :
    μ.entropyRate / Real.log 2 ≤ wallEntropy r := by
  rcases eq_or_lt_of_le hr.1 with hz | hpos
  · rw [← hz, wallEntropy_zero]
    exact wallProfile_entropy_le_one x hx S μ hμ
  · rcases lt_or_eq_of_le hr.2 with hlt | he
    · exact wallProfile_entropy_interior ε hε x hx S μ hμ r ⟨hpos,hlt⟩ hm
    · rw [he] at hm ⊢
      let v : ℕ → ℝ := fun n => 1 / 2 - 1 / ((n+3 : ℕ) : ℝ)
      have hden : Tendsto (fun n : ℕ => ((n+3 : ℕ) : ℝ)) atTop atTop :=
        tendsto_natCast_atTop_atTop.comp
          (tendsto_atTop_mono (fun n : ℕ => Nat.le_add_right n 3) tendsto_id)
      have hzero : Tendsto (fun n : ℕ => (1 : ℝ) / ((n+3 : ℕ) : ℝ))
          atTop (𝓝 0) := tendsto_const_nhds.div_atTop hden
      have hc : Tendsto (fun _ : ℕ => (1/2 : ℝ)) atTop (𝓝 (1/2)) :=
        tendsto_const_nhds
      have ht : Tendsto v atTop (𝓝 (1/2)) := by
        simpa only [v, sub_zero] using hc.sub hzero
      have hcont : Tendsto wallEntropy (𝓝 (1/2 : ℝ)) (𝓝 (wallEntropy (1/2))) :=
        wallEntropy_continuous.continuousAt
      have hv : Tendsto (fun n => wallEntropy (v n)) atTop (𝓝 (wallEntropy (1/2))) :=
        hcont.comp ht
      apply le_of_tendsto_of_tendsto' tendsto_const_nhds hv
      intro n
      have hlarge : (3 : ℝ) ≤ ((n+3 : ℕ) : ℝ) := by
        exact_mod_cast (show 3 ≤ n+3 by omega)
      have hdenpos : 0 < ((n+3 : ℕ) : ℝ) :=
        (by norm_num : (0 : ℝ) < 3).trans_le hlarge
      have hsmall : (1 : ℝ) / ((n+3 : ℕ) : ℝ) < 1/2 :=
        (div_lt_iff₀ hdenpos).2
          ((by norm_num : (1 : ℝ) < (1/2)*3).trans_le
            (mul_le_mul_of_nonneg_left hlarge (by norm_num)))
      have hvr : v n ∈ Set.Ioo 0 (1/2) :=
        ⟨sub_pos.mpr hsmall, sub_lt_self _ (one_div_pos.mpr hdenpos)⟩
      exact wallProfile_entropy_interior ε hε x hx S μ hμ (v n) hvr
        (hvr.2.le.trans hm)

/-- The physical density is bounded in the unit interval, without
any hypothesis on the tape. -/
theorem wallReturnDensity_unitInterval (x : ℕ → Fin 2) (n : ℕ) :
    returnDensity x n ∈ Set.Icc (0 : ℝ) 1 := by
  constructor
  · unfold returnDensity
    exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  · by_cases hn : n = 0
    · subst n
      simp [returnDensity]
    · unfold returnDensity
      apply (div_le_iff₀ (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn))).2
      rw [one_mul]
      have hc : ((Finset.range n).filter (fun t => (wallLift x t).2 = true)).card ≤ n := by
        calc
          _ ≤ (Finset.range n).card := Finset.card_le_card (Finset.filter_subset _ _)
          _ = n := Finset.card_range n
      exact_mod_cast hc

private theorem density_boundedAbove (x : ℕ → Fin 2) :
    (atTop : Filter ℕ).IsBoundedUnder (· ≤ ·) (returnDensity x) := by
  refine ⟨1, ?_⟩
  rw [Filter.eventually_map]
  exact Eventually.of_forall fun n => (wallReturnDensity_unitInterval x n).2

private theorem density_boundedBelow (x : ℕ → Fin 2) :
    (atTop : Filter ℕ).IsBoundedUnder (· ≥ ·) (returnDensity x) := by
  refine ⟨0, ?_⟩
  rw [Filter.eventually_map]
  exact Eventually.of_forall fun n => (wallReturnDensity_unitInterval x n).1

private theorem density_range_limit {f : ℕ → ℝ} {a : ℝ}
    {ψ : ℕ → ℕ} (hψ : StrictMono ψ)
    (hlim : Tendsto (fun k => f (ψ k)) atTop (𝓝 a)) :
    Tendsto f (atTop ⊓ Filter.principal (Set.range ψ)) (𝓝 a) := by
  rw [Filter.tendsto_def]
  intro U hU
  obtain ⟨K,hK⟩ := eventually_atTop.1 (hlim.eventually hU)
  have htail : Set.Ici (ψ K) ∈ atTop ⊓ Filter.principal (Set.range ψ) :=
    mem_inf_of_left (Ici_mem_atTop (ψ K))
  have hrange : Set.range ψ ∈ atTop ⊓ Filter.principal (Set.range ψ) :=
    mem_inf_of_right (Filter.mem_principal_self _)
  refine Filter.mem_of_superset (Filter.inter_mem htail hrange) ?_
  rintro N ⟨hN,⟨k,rfl⟩⟩
  exact hK k ((hψ.le_iff_le).mp hN)

/-- Each cluster value of the physical density is the return mass
of an actual marked empirical limit profile. -/
theorem wallProfile_of_densityCluster (x : ℕ → Fin 2) (r : ℝ)
    (h : MapClusterPt r atTop (returnDensity x)) :
    ∃ S μ, IsLimitProfile (wallLift x) S μ ∧ wallMarkMass μ = r := by
  obtain ⟨φ,hφ,hlim⟩ := h.tendsto_subseq
  obtain ⟨S,hS,μ,hμ⟩ := exists_isLimitProfile_subset (wallLift x)
    (Set.range φ) (Set.infinite_range_of_injective hφ.injective)
  have ht := (density_range_limit hφ hlim).mono_left
    (inf_le_inf le_rfl (Filter.principal_mono.mpr hS))
  letI : NeBot (atTop ⊓ Filter.principal S) := by
    rw [← Nat.cofinite_eq_atTop]
    exact hμ.1.cofinite_inf_principal_neBot
  exact ⟨S,μ,hμ,tendsto_nhds_unique (wallProfile_returnDensity x S μ hμ) ht⟩

/-- The two density extrema are attained by marked empirical profiles. -/
theorem wallDensity_extrema_profiles (x : ℕ → Fin 2) :
    (∃ S μ, IsLimitProfile (wallLift x) S μ ∧
      wallMarkMass μ = liminf (returnDensity x) atTop) ∧
    (∃ S μ, IsLimitProfile (wallLift x) S μ ∧
      wallMarkMass μ = limsup (returnDensity x) atTop) := by
  refine ⟨?_,?_⟩
  · exact wallProfile_of_densityCluster x _
      (MapClusterPt.liminf (density_boundedAbove x).isCobounded_flip (density_boundedBelow x))
  · exact wallProfile_of_densityCluster x _
      (MapClusterPt.limsup (density_boundedBelow x).isCobounded_flip (density_boundedAbove x))

/-- Every marked profile's mass lies between the two physical
return-density extrema. -/
theorem wallProfile_density_between (x : ℕ → Fin 2)
    (S : Set ℕ) (μ : BlockFamily (Fin 2 × Bool))
    (hμ : IsLimitProfile (wallLift x) S μ) :
    liminf (returnDensity x) atTop ≤ wallMarkMass μ ∧
      wallMarkMass μ ≤ limsup (returnDensity x) atTop := by
  letI : NeBot (atTop ⊓ Filter.principal S) := by
    rw [← Nat.cofinite_eq_atTop]
    exact hμ.1.cofinite_inf_principal_neBot
  have hc : MapClusterPt (wallMarkMass μ) atTop (returnDensity x) :=
    (wallProfile_returnDensity x S μ hμ).mapClusterPt.mono inf_le_left
  exact ⟨hc.liminf_le (density_boundedBelow x), hc.le_limsup (density_boundedAbove x)⟩

end
end Agafonov.Algthermo

#print axioms Agafonov.Algthermo.wallRate_nonneg
#print axioms Agafonov.Algthermo.wallPressure_halfBound
#print axioms Agafonov.Algthermo.wallProfile_mass_le_half
#print axioms Agafonov.Algthermo.wallProfile_entropy_interior
#print axioms Agafonov.Algthermo.wallEntropy_continuous
#print axioms Agafonov.Algthermo.wallProfile_entropy_bound
#print axioms Agafonov.Algthermo.wallReturnDensity_unitInterval
#print axioms Agafonov.Algthermo.wallProfile_of_densityCluster
#print axioms Agafonov.Algthermo.wallDensity_extrema_profiles
#print axioms Agafonov.Algthermo.wallProfile_density_between
