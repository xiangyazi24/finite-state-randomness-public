import Agafonov.Algthermo.EquilibriumDimension
import Agafonov.Kamae1973.BlockEntropyRatios
import Agafonov.Kamae1973.LimitProfiles
import Agafonov.Kamae1973.StochasticRealization

namespace Agafonov.Algthermo

open Filter Topology
open scoped BigOperators

noncomputable section

/-- Expected word energy divided by its word length. -/
def blockMeanEnergy {b : ℕ} (A : List (Fin b) → ℝ)
    (μ : BlockFamily (Fin b)) (n : ℕ) : ℝ :=
  (∑ w : Fin n → Fin b, μ.law n w * A (List.ofFn w)) / n

/-- Free energy computed from a fixed block of the stationary law. -/
def blockFreeEnergy {b : ℕ} (A : List (Fin b) → ℝ)
    (β : ℝ) (μ : BlockFamily (Fin b)) (n : ℕ) : ℝ :=
  (μ.blockEntropy n / (n : ℝ)) / Real.log 2 + β * blockMeanEnergy A μ n

/-- The energy rate is at most each positive block ratio. -/
theorem lawMeanEnergy_le_blockMean {b : ℕ}
    (A : List (Fin b) → ℝ) (hA : IsWordEnergy A)
    (μ : BlockFamily (Fin b)) {n : ℕ} (hn : 0 < n) :
    lawMeanEnergy A μ ≤ blockMeanEnergy A μ n := by
  obtain ⟨C, hC⟩ := hA.2.2
  let K := max C 0
  let u : ℕ → ℝ := fun m =>
    ∑ w : Fin m → Fin b, μ.law m w * A (List.ofFn w)
  have hK : 0 ≤ K := le_max_right _ _
  have hsub : Subadditive u := stationaryWordEnergy_add_le A hA μ
  have hbdd : BddBelow (Set.range (fun m : ℕ => u m / (m : ℝ))) := by
    refine ⟨-K, ?_⟩
    rintro _ ⟨m, rfl⟩
    by_cases hm : m = 0
    · subst m
      simp [neg_nonpos.mpr hK]
    · have hmR : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm)
      apply (le_div_iff₀ hmR).2
      calc
        -K * (m : ℝ) = (∑ w : Fin m → Fin b, μ.law m w) * (-K * (m : ℝ)) := by
          rw [μ.normalized, one_mul]
        _ = ∑ w : Fin m → Fin b, μ.law m w * (-K * (m : ℝ)) := by
          rw [Finset.sum_mul]
        _ ≤ u m := by
          apply Finset.sum_le_sum
          intro w _
          apply mul_le_mul_of_nonneg_left _ (μ.nonneg m w)
          have hw := (abs_le.mp (hC (List.ofFn w))).1
          rw [List.length_ofFn] at hw
          calc
            -K * (m : ℝ) = -(K * (m : ℝ)) := by ring
            _ ≤ -(C * (m : ℝ)) :=
              neg_le_neg (mul_le_mul_of_nonneg_right (le_max_left _ _) (Nat.cast_nonneg _))
            _ ≤ A (List.ofFn w) := hw
  have ht : Tendsto (fun m : ℕ => u m / (m : ℝ)) atTop
      (𝓝 (lawMeanEnergy A μ)) := stationaryWordEnergy_tendsto A hA μ
  have he := tendsto_nhds_unique ht (hsub.tendsto_lim hbdd)
  change lawMeanEnergy A μ ≤ u n / (n : ℝ)
  rw [he]
  exact hsub.lim_le_div hbdd hn.ne'

/-- Positive-temperature free energy is bounded by every positive
block free energy. -/
theorem lawFreeEnergy_le_blockFree {b : ℕ}
    (A : List (Fin b) → ℝ) (hA : IsWordEnergy A)
    (β : ℝ) (hβ : 0 ≤ β) (μ : BlockFamily (Fin b))
    {n : ℕ} (hn : 0 < n) :
    μ.entropyRate / Real.log 2 + β * lawMeanEnergy A μ ≤
      blockFreeEnergy A β μ n := by
  have hl : 0 ≤ Real.log (2 : ℝ) := (Real.log_pos (by norm_num)).le
  exact add_le_add
    (div_le_div_of_nonneg_right (Kamae1973.entropyRate_le_blockRatio μ hn) hl)
    (mul_le_mul_of_nonneg_left (lawMeanEnergy_le_blockMean A hA μ hn) hβ)

/-- The finite block free energies converge to the stationary free energy. -/
theorem blockFreeEnergy_tendsto {b : ℕ}
    (A : List (Fin b) → ℝ) (hA : IsWordEnergy A)
    (β : ℝ) (μ : BlockFamily (Fin b)) :
    Tendsto (blockFreeEnergy A β μ) atTop
      (𝓝 (μ.entropyRate / Real.log 2 + β * lawMeanEnergy A μ)) := by
  have hh : Tendsto (fun n : ℕ => μ.blockEntropy n / (n : ℝ))
      atTop (𝓝 μ.entropyRate) :=
    (tendsto_add_atTop_iff_nat 1).1 (Kamae1973.entropyRate_tendsto μ)
  have he : Tendsto (blockMeanEnergy A μ) atTop (𝓝 (lawMeanEnergy A μ)) :=
    stationaryWordEnergy_tendsto A hA μ
  exact (hh.div_const _).add (he.const_mul β)

/-- Finite block energy is continuous in the cylinder probabilities. -/
theorem blockMeanEnergy_lawLimit {b : ℕ}
    (A : List (Fin b) → ℝ) (ν : ℕ → BlockFamily (Fin b))
    (μ : BlockFamily (Fin b))
    (h : ∀ n w, Tendsto (fun k => (ν k).law n w) atTop (𝓝 (μ.law n w)))
    (n : ℕ) :
    Tendsto (fun k => blockMeanEnergy A (ν k) n) atTop
      (𝓝 (blockMeanEnergy A μ n)) := by
  unfold blockMeanEnergy
  exact (tendsto_finsetSum (Finset.univ : Finset (Fin n → Fin b))
    (fun w _ => (h n w).mul_const (A (List.ofFn w)))).div_const _

/-- Finite block free energy is continuous in the cylinder probabilities. -/
theorem blockFreeEnergy_lawLimit {b : ℕ}
    (A : List (Fin b) → ℝ) (β : ℝ) (ν : ℕ → BlockFamily (Fin b))
    (μ : BlockFamily (Fin b))
    (h : ∀ n w, Tendsto (fun k => (ν k).law n w) atTop (𝓝 (μ.law n w)))
    (n : ℕ) :
    Tendsto (fun k => blockFreeEnergy A β (ν k) n) atTop
      (𝓝 (blockFreeEnergy A β μ n)) := by
  have hh : Tendsto (fun k => (ν k).blockEntropy n) atTop
      (𝓝 (μ.blockEntropy n)) :=
    (Kamae1973.finiteLawEntropy_continuous (C := Fin b) n).continuousAt.tendsto.comp
      (tendsto_pi_nhds.2 (h n))
  exact ((hh.div_const _).div_const _).add
    ((blockMeanEnergy_lawLimit A ν μ h n).const_mul β)

/-- A common asymptotic lower bound on every positive finite-block
free energy produces a genuine maximizing stationary law. -/
theorem equilibrium_of_blockApproximation {b : ℕ} (hb : 2 ≤ b)
    (A : List (Fin b) → ℝ) (hA : IsWordEnergy A) (β : ℝ)
    (ν : ℕ → BlockFamily (Fin b))
    (happrox : ∀ n : ℕ, 0 < n → ∀ ε : ℝ, 0 < ε →
      ∀ᶠ k in atTop, wordPressure A β - ε ≤ blockFreeEnergy A β (ν k) n) :
    ∃ μ, IsEnergyEquilibrium A β μ := by
  obtain ⟨φ, hφ, μ, hlim⟩ := BlockFamily.exists_subseq_tendsto ν
  have hφlim : Tendsto φ atTop atTop := hφ.tendsto_atTop
  have hblock (n : ℕ) (hn : 0 < n) :
      wordPressure A β ≤ blockFreeEnergy A β μ n := by
    have ht := blockFreeEnergy_lawLimit A β (fun k => ν (φ k)) μ hlim n
    apply le_of_not_gt
    intro hbad
    let ε := (wordPressure A β - blockFreeEnergy A β μ n) / 2
    have hε : 0 < ε := half_pos (sub_pos.mpr hbad)
    have hnear := hφlim.eventually (happrox n hn ε hε)
    have hle := ge_of_tendsto ht hnear
    have hstrict : blockFreeEnergy A β μ n < wordPressure A β - ε := by
      calc
        blockFreeEnergy A β μ n <
            blockFreeEnergy A β μ n + ε := lt_add_of_pos_right _ hε
        _ = wordPressure A β - ε := by dsimp only [ε]; ring
    exact (not_lt_of_ge hle) hstrict
  refine ⟨μ, le_antisymm (stationaryVariational_bound hb A hA μ β) ?_⟩
  apply ge_of_tendsto (blockFreeEnergy_tendsto A hA β μ)
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  exact hblock n hn

/-- A stationary maximizer has a generic tape and all subsequential
profiles of that tape are the same maximizing law. -/
theorem equilibriumLaw_realized {b : ℕ}
    (A : List (Fin b) → ℝ) (β : ℝ) (μ : BlockFamily (Fin b))
    (hμ : IsEnergyEquilibrium A β μ) :
    ∃ x, IsEquilibriumSequence A β x := by
  obtain ⟨x, hx⟩ := Kamae1973.exists_stochastic_realization μ
  have hx' : IsLimitProfile x Set.univ μ := hx
  refine ⟨x, ?_⟩
  intro S ν hν
  letI : (atTop ⊓ Filter.principal S).NeBot := by
    rw [← Nat.cofinite_eq_atTop]
    exact hν.1.cofinite_inf_principal_neBot
  have he : ∀ n w, ν.law n w = μ.law n w := by
    intro n w
    have ht : Tendsto (fun N : ℕ => empiricalLaw x N n w)
        atTop (𝓝 (μ.law n w)) := by
      simpa only [Filter.principal_univ, inf_top_eq] using hx'.2 n w
    exact tendsto_nhds_unique (hν.2 n w) (ht.mono_left inf_le_left)
  have hEq : ν = μ := by
    cases ν
    cases μ
    congr
    funext n w
    exact he n w
  rw [hEq]
  exact hμ

end

end Agafonov.Algthermo

#print axioms Agafonov.Algthermo.lawMeanEnergy_le_blockMean
#print axioms Agafonov.Algthermo.lawFreeEnergy_le_blockFree
#print axioms Agafonov.Algthermo.blockFreeEnergy_tendsto
#print axioms Agafonov.Algthermo.blockMeanEnergy_lawLimit
#print axioms Agafonov.Algthermo.blockFreeEnergy_lawLimit
#print axioms Agafonov.Algthermo.equilibrium_of_blockApproximation
#print axioms Agafonov.Algthermo.equilibriumLaw_realized
