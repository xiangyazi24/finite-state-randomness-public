import Agafonov.Kamae1973.InducedProfileIdentification
import Agafonov.Kamae1973.LinearGrowthSpans

/-!
# Induced capped-return profiles under linear growth

An eventual linear upper bound on a strictly increasing selector forces
positive density at every stationary binary limit profile. The
positive-density induced-profile theorem then yields the original
growth-based formulation of Kamae (1973), Lemma 4.2, first clause.

The finite cutoff estimate follows P10 §4.1: choose a positive integer
D above the eventual linear constant, and inspect the selected point
at index N / (2 * D).
-/

namespace Agafonov.Kamae1973

open Filter Topology

/-- If the j-th selected position is below N, then at least j+1
selected positions occur below N. This is the strict-cutoff count in
Kamae (1973), Lemma 4.2, P10 §4.1. -/
private theorem returnSelectedCount_ge_succ
    (τ : ℕ → ℕ) (hτ : StrictMono τ)
    (j N : ℕ) (hjn : τ j < N) :
    j + 1 ≤ returnSelectedCount τ N := by
  have hmono :=
    countBelow_mono (Set.range τ)
      (show τ j + 1 ≤ N by omega)
  change returnSelectedCount τ (τ j + 1) ≤
    returnSelectedCount τ N at hmono
  rw [returnSelectedCount_eq_rangeOneCount τ (τ j + 1),
    rangeOneCount_succ_at_image τ hτ j] at hmono
  exact hmono

/-- An eventual integer linear bound gives the quantitative cutoff
estimate M(N) ≥ floor(N/(2D))+1; Kamae (1973), P10 §4.1. -/
private theorem returnSelectedCount_eventually_ge_quotient
    (τ : ℕ → ℕ) (hτ : StrictMono τ)
    (D J : ℕ) (hD : 0 < D)
    (hlinear : ∀ j, J ≤ j → τ j ≤ D * j) :
    ∀ᶠ N : ℕ in atTop,
      N / (2 * D) + 1 ≤ returnSelectedCount τ N := by
  have hE : 0 < 2 * D := by omega
  filter_upwards [eventually_ge_atTop (2 * D * (J + 1))]
    with N hN
  let j : ℕ := N / (2 * D)
  have hjlarge : J + 1 ≤ j := by
    change J + 1 ≤ N / (2 * D)
    apply (Nat.le_div_iff_mul_le hE).2
    calc
      (J + 1) * (2 * D) = 2 * D * (J + 1) := by ac_rfl
      _ ≤ N := hN
  have hjpos : 0 < j := by omega
  have hspan : (2 * D) * j ≤ N := by
    calc
      (2 * D) * j = j * (2 * D) := by ac_rfl
      _ ≤ N := Nat.div_mul_le_self N (2 * D)
  have hspan' : 2 * (D * j) ≤ N := by
    simpa only [Nat.mul_assoc] using hspan
  have hDpos : 0 < D * j := Nat.mul_pos hD hjpos
  have hjless : D * j < N := by omega
  have hτless : τ j < N :=
    lt_of_le_of_lt (hlinear j (by omega)) hjless
  exact returnSelectedCount_ge_succ τ hτ j N hτless

/-- The floor-plus-one cutoff estimate implies a real density bound
without an asymptotic floor theorem; Kamae (1973), P10 §4.1. -/
private theorem returnSelectedCount_ratio_ge_of_quotient
    (τ : ℕ → ℕ) (D N : ℕ) (hD : 0 < D)
    (hN : 0 < N)
    (hcount : N / (2 * D) + 1 ≤ returnSelectedCount τ N) :
    (1 : ℝ) / ((2 * D : ℕ) : ℝ) ≤
      (returnSelectedCount τ N : ℝ) / (N : ℝ) := by
  let E : ℕ := 2 * D
  have hE : 0 < E := by
    dsimp [E]
    omega
  have hEreal : (0 : ℝ) < (E : ℝ) :=
    Nat.cast_pos.mpr hE
  have hNreal : (0 : ℝ) < (N : ℝ) :=
    Nat.cast_pos.mpr hN
  have hupper : N < E * (N / E + 1) :=
    Nat.lt_mul_div_succ N hE
  have hupperReal :
      (N : ℝ) < (E : ℝ) * ((N / E + 1 : ℕ) : ℝ) := by
    exact_mod_cast hupper
  have hcountReal :
      ((N / E + 1 : ℕ) : ℝ) ≤
        (returnSelectedCount τ N : ℝ) :=
    Nat.cast_le.mpr hcount
  have hbound :
      (N : ℝ) ≤ (E : ℝ) * (returnSelectedCount τ N : ℝ) :=
    hupperReal.le.trans
      (mul_le_mul_of_nonneg_left hcountReal hEreal.le)
  change (1 : ℝ) / (E : ℝ) ≤
    (returnSelectedCount τ N : ℝ) / (N : ℝ)
  apply (div_le_div_iff₀ hEreal hNreal).mpr
  linarith [hbound]

/-- Eventual linear growth forces a strictly positive one-cylinder
mass in every binary stationary limit profile. This supplies the
positive-density hypothesis in Kamae (1973), Lemma 4.2; P10 §4.1. -/
theorem returnGapOneMass_pos_of_growth
    (τ : ℕ → ℕ) (hτ : StrictMono τ)
    (hgrowth : HasLinearGrowth τ)
    {S : Set ℕ} (μ : BlockFamily Bool)
    (hμ : IsLimitProfile (rangeIndicator τ) S μ) :
    0 < returnGapOneMass μ := by
  obtain ⟨C, hCpos, hlinear⟩ :=
    exists_positive_linear_bound τ hgrowth
  obtain ⟨D, hCD⟩ := exists_nat_gt C
  have hD : 0 < D :=
    Nat.cast_pos.mp (lt_trans hCpos hCD)
  have hlinearNat :
      ∀ᶠ j : ℕ in atTop, τ j ≤ D * j := by
    filter_upwards [hlinear] with j hj
    apply (Nat.cast_le (α := ℝ)).mp
    calc
      (τ j : ℝ) ≤ C * (j : ℝ) := hj
      _ ≤ (D : ℝ) * (j : ℝ) :=
        mul_le_mul_of_nonneg_right hCD.le (Nat.cast_nonneg j)
      _ = ((D * j : ℕ) : ℝ) := (Nat.cast_mul D j).symm
  obtain ⟨J, hJ⟩ := eventually_atTop.1 hlinearNat
  have hratio :
      ∀ᶠ N : ℕ in atTop,
        (1 : ℝ) / ((2 * D : ℕ) : ℝ) ≤
          (returnSelectedCount τ N : ℝ) / (N : ℝ) := by
    filter_upwards
      [returnSelectedCount_eventually_ge_quotient
        τ hτ D J hD hJ, eventually_ge_atTop 1]
      with N hcount hN
    exact returnSelectedCount_ratio_ge_of_quotient
      τ D N hD (by omega) hcount
  have hpositive :
      (0 : ℝ) < (1 : ℝ) / ((2 * D : ℕ) : ℝ) :=
    one_div_pos.mpr
      (Nat.cast_pos.mpr (show 0 < 2 * D by omega))
  by_contra hnot
  have hρle : returnGapOneMass μ ≤ 0 :=
    le_of_not_gt hnot
  have hsmall :
      ∀ᶠ N : ℕ in atTop ⊓ Filter.principal S,
        (returnSelectedCount τ N : ℝ) / (N : ℝ) <
          (1 : ℝ) / ((2 * D : ℕ) : ℝ) :=
    (returnSelectedCount_density_tendsto τ μ hμ).eventually
      (Iio_mem_nhds (lt_of_le_of_lt hρle hpositive))
  obtain ⟨Nlower, hNlower⟩ := eventually_atTop.1 hratio
  obtain ⟨Nsmall, hNsmall⟩ :=
    eventually_atTop.1 ((eventually_inf_principal).1 hsmall)
  obtain ⟨N, hNS, hNgt⟩ :=
    hμ.1.exists_gt (max Nlower Nsmall)
  have hlarge :
      (1 : ℝ) / ((2 * D : ℕ) : ℝ) ≤
        (returnSelectedCount τ N : ℝ) / (N : ℝ) :=
    hNlower N ((le_max_left Nlower Nsmall).trans hNgt.le)
  have hless :
      (returnSelectedCount τ N : ℝ) / (N : ℝ) <
        (1 : ℝ) / ((2 * D : ℕ) : ℝ) :=
    hNsmall N ((le_max_right Nlower Nsmall).trans hNgt.le) hNS
  exact (not_lt_of_ge hlarge) hless

/-- The first clause of Kamae (1973), Lemma 4.2, under the original
eventual linear-growth hypothesis. The positive-density version is
the stronger theorem of P10 §§3.1–3.5. -/
theorem cappedGap_induced_profile_of_growth
    (τ : ℕ → ℕ) (hτ : StrictMono τ)
    (hgrowth : HasLinearGrowth τ)
    {S : Set ℕ} (μ : BlockFamily Bool)
    (hμ : IsLimitProfile (rangeIndicator τ) S μ)
    (L : ℕ) :
    IsLimitProfile (cappedGap τ L)
      (returnSelectedCutoffs τ S)
      (inducedCappedLaw μ L
        (returnGapOneMass_pos_of_growth τ hτ hgrowth μ hμ)) := by
  exact cappedGap_induced_profile τ hτ μ hμ
    (returnGapOneMass_pos_of_growth τ hτ hgrowth μ hμ) L

end Agafonov.Kamae1973

#print axioms Agafonov.Kamae1973.returnGapOneMass_pos_of_growth
#print axioms Agafonov.Kamae1973.cappedGap_induced_profile_of_growth
