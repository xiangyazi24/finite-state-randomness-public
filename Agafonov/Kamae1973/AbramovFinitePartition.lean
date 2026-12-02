import Agafonov.Kamae1973.AbramovTailEntropy
import Agafonov.Kamae1973.AbramovPastDecoder
import Agafonov.Kamae1973.AbramovEntropyRateLimits
import Agafonov.Kamae1973.AbramovCapEntropy
import Mathlib.Order.Bounds.Basic

/-!
# Finite-partition form of Abramov's identity

The first inequality fixes the return-gap cap, sends the Palm-history
length to infinity, and then removes the finite star-atom cost.
The reverse inequality fixes a cap, compares it to a larger cap, and
uses the decoded finite binary past. Real least-upper-bound arguments
then assemble the entropy-rate identity. These are the finite-partition
steps of Kamae (1973), Lemma 4.2, formula (4.24), and the proof audit,
section 8.
-/

namespace Agafonov.Kamae1973

open Filter Topology

/-- For each fixed cap K greater than one, the binary entropy rate is
bounded by the corresponding capped return entropy rate times the one
mass, plus the finite star-atom cost. First let the history length tend
to infinity while K is fixed; Kamae (1973), (4.24), C12 §8. -/
theorem entropyRate_le_capped_with_tail
    (μ : BlockFamily Bool) (hρ : 0 < returnGapOneMass μ)
    (K : ℕ) (hK : 1 < K) :
    μ.entropyRate ≤
      returnGapOneMass μ *
        (inducedCappedLaw μ K hρ).entropyRate +
      returnTailEntropy μ (K - 1) := by
  let κ := inducedCappedLaw μ K hρ
  have hpred : K - 1 + 1 = K := by omega
  have hbound (p : ℕ) :
      μ.entropyRate ≤
        returnGapOneMass μ *
          (κ.blockEntropy (p + 1) - κ.blockEntropy p) +
        returnTailEntropy μ (K - 1) := by
    calc
      μ.entropyRate ≤
          returnAgeConditionalEntropy μ p K (K - 1) :=
        returnEntropyRate_le_ageConditionalEntropy μ p K (K - 1)
      _ = returnGapOneMass μ *
            (κ.blockEntropy (p + 1) - κ.blockEntropy p) +
          returnTailEntropy μ (K - 1) := by
        rw [returnAgeConditionalEntropy_identity μ hρ p K (K - 1),
          hpred, returnPalmConditionalIncrement_sameCap μ hρ p K]
  have hlimit :
      Tendsto
        (fun p : ℕ =>
          returnGapOneMass μ *
            (κ.blockEntropy (p + 1) - κ.blockEntropy p) +
          returnTailEntropy μ (K - 1))
        atTop
        (𝓝 (returnGapOneMass μ * κ.entropyRate +
          returnTailEntropy μ (K - 1))) :=
    (tendsto_const_nhds.mul
      (entropyRate_tendsto_increments κ)).add tendsto_const_nhds
  exact le_of_tendsto_of_tendsto'
    tendsto_const_nhds hlimit hbound

/-- For every n at least K, the decoder and the finite age identity
bound the cap-K entropy rate by the n-th binary entropy increment.
The cap comparison is made before sending n to infinity; Kamae
(1973), (4.24), C12 §8. -/
theorem cappedEntropy_le_binary_increment
    (μ : BlockFamily Bool) (hρ : 0 < returnGapOneMass μ)
    (K n : ℕ) (hKn : K ≤ n) :
    returnGapOneMass μ *
      (inducedCappedLaw μ K hρ).entropyRate ≤
      μ.blockEntropy (n + 1) - μ.blockEntropy n := by
  let κ := inducedCappedLaw μ K hρ
  let κbig := inducedCappedLaw μ (n + 1) hρ
  calc
    returnGapOneMass μ * κ.entropyRate ≤
        returnGapOneMass μ * κbig.entropyRate :=
      mul_le_mul_of_nonneg_left
        (inducedCappedLaw_entropyRate_mono μ hρ K (n + 1)
          (Nat.le_succ_of_le hKn)) hρ.le
    _ ≤ returnGapOneMass μ *
        (κbig.blockEntropy (n + 1) - κbig.blockEntropy n) :=
      mul_le_mul_of_nonneg_left
        (entropyRate_le_increment κbig n) hρ.le
    _ = returnGapOneMass μ *
        returnPalmConditionalIncrement μ hρ n (n + 1) (n + 1) := by
      rw [returnPalmConditionalIncrement_sameCap μ hρ n (n + 1)]
    _ ≤ returnGapOneMass μ *
          returnPalmConditionalIncrement μ hρ n (n + 1) (n + 1) +
        returnTailEntropy μ n :=
      le_add_of_nonneg_right (returnTailEntropy_nonneg μ n)
    _ = returnAgeConditionalEntropy μ n (n + 1) n :=
      (returnAgeConditionalEntropy_identity μ hρ n (n + 1) n).symm
    _ ≤ μ.blockEntropy (n + 1) - μ.blockEntropy n :=
      returnAgeEntropy_le_binaryIncrement μ n

/-- Every cap has entropy rate at most the binary entropy rate
divided by the one mass. Hold the cap fixed and pass to the limit of
binary entropy increments; Kamae (1973), (4.24), C12 §8. -/
theorem inducedCapped_entropyRate_le_binary
    (μ : BlockFamily Bool) (hρ : 0 < returnGapOneMass μ)
    (L : ℕ) :
    returnGapOneMass μ *
      (inducedCappedLaw μ L hρ).entropyRate ≤
      μ.entropyRate := by
  have hstep :
      ∀ᶠ n : ℕ in atTop,
        returnGapOneMass μ *
          (inducedCappedLaw μ L hρ).entropyRate ≤
          μ.blockEntropy (n + 1) - μ.blockEntropy n := by
    filter_upwards [eventually_ge_atTop L] with n hn
    exact cappedEntropy_le_binary_increment μ hρ L n hn
  exact le_of_tendsto_of_tendsto
    tendsto_const_nhds
    (entropyRate_tendsto_increments μ) hstep

/-- Every real upper bound on all positive-cap entropy rates bounds
the binary entropy rate after multiplication by the one mass. Fix a
cap and send the Palm-history length to infinity first, then send
that cap to infinity and remove the star cost; Kamae (1973),
(4.24), C12 §8. -/
theorem binary_entropyRate_le_of_capped_bounds
    (μ : BlockFamily Bool) (hρ : 0 < returnGapOneMass μ)
    (r : ℝ)
    (hr : ∀ L : ℕ, 0 < L →
      (inducedCappedLaw μ L hρ).entropyRate ≤ r) :
    μ.entropyRate ≤ returnGapOneMass μ * r := by
  have hbound (j : ℕ) :
      μ.entropyRate ≤
        returnGapOneMass μ * r + returnTailEntropy μ (j + 1) := by
    have hK : 1 < j + 2 := by omega
    have hcap := entropyRate_le_capped_with_tail μ hρ (j + 2) hK
    have htailIndex : j + 2 - 1 = j + 1 := by omega
    rw [htailIndex] at hcap
    have hrate :
        returnGapOneMass μ *
            (inducedCappedLaw μ (j + 2) hρ).entropyRate ≤
          returnGapOneMass μ * r :=
      mul_le_mul_of_nonneg_left
        (hr (j + 2) (by omega)) hρ.le
    exact hcap.trans (add_le_add hrate le_rfl)
  have hshift :
      Tendsto (fun j : ℕ => j + 1) atTop atTop := by
    apply tendsto_atTop.2
    intro M
    filter_upwards [eventually_ge_atTop M] with j hj
    omega
  have htail :
      Tendsto (fun j : ℕ => returnTailEntropy μ (j + 1))
        atTop (𝓝 0) :=
    (returnTailEntropy_tendsto_zero μ).comp hshift
  have hlimit :
      Tendsto
        (fun j : ℕ =>
          returnGapOneMass μ * r + returnTailEntropy μ (j + 1))
        atTop (𝓝 (returnGapOneMass μ * r)) := by
    simpa only [add_zero] using tendsto_const_nhds.add htail
  exact le_of_tendsto_of_tendsto'
    tendsto_const_nhds hlimit hbound

/-- The family of positive capped-return entropy rates has a real upper
bound, furnished by the binary entropy rate divided by the positive one
mass; Kamae (1973), (4.24), C12 §8. -/
theorem inducedCapped_entropyRates_bddAbove
    (μ : BlockFamily Bool) (hρ : 0 < returnGapOneMass μ) :
    BddAbove (Set.range (fun j : ℕ =>
      (inducedCappedLaw μ (j + 1) hρ).entropyRate)) := by
  refine ⟨μ.entropyRate / returnGapOneMass μ, ?_⟩
  rintro y ⟨j, rfl⟩
  apply (le_div_iff₀ hρ).2
  calc
    (inducedCappedLaw μ (j + 1) hρ).entropyRate *
        returnGapOneMass μ =
        returnGapOneMass μ *
          (inducedCappedLaw μ (j + 1) hρ).entropyRate :=
      mul_comm _ _
    _ ≤ μ.entropyRate :=
      inducedCapped_entropyRate_le_binary μ hρ (j + 1)

/-- Abramov's formula in real-supremum form: the least upper bound of
the positive-cap return entropy rates equals the binary entropy rate
divided by the mass of one. The two independent inequalities establish
both boundedness and the least-upper-bound property; Kamae (1973),
Lemma 4.2, (4.24), C12 §8. -/
theorem abramov_entropyRate_sSup
    (μ : BlockFamily Bool) (hρ : 0 < returnGapOneMass μ) :
    sSup (Set.range (fun j : ℕ =>
      (inducedCappedLaw μ (j + 1) hρ).entropyRate)) =
      μ.entropyRate / returnGapOneMass μ := by
  let S : Set ℝ := Set.range (fun j : ℕ =>
    (inducedCappedLaw μ (j + 1) hρ).entropyRate)
  have hnonempty : S.Nonempty :=
    ⟨(inducedCappedLaw μ 1 hρ).entropyRate, ⟨0, rfl⟩⟩
  have hbounded : BddAbove S :=
    inducedCapped_entropyRates_bddAbove μ hρ
  change sSup S = μ.entropyRate / returnGapOneMass μ
  apply le_antisymm
  · apply csSup_le hnonempty
    rintro y ⟨j, rfl⟩
    apply (le_div_iff₀ hρ).2
    calc
      (inducedCappedLaw μ (j + 1) hρ).entropyRate *
          returnGapOneMass μ =
          returnGapOneMass μ *
            (inducedCappedLaw μ (j + 1) hρ).entropyRate :=
        mul_comm _ _
      _ ≤ μ.entropyRate :=
        inducedCapped_entropyRate_le_binary μ hρ (j + 1)
  · apply (div_le_iff₀ hρ).2
    have hcommon :
        ∀ L : ℕ, 0 < L →
          (inducedCappedLaw μ L hρ).entropyRate ≤ sSup S := by
      intro L hL
      let j := L - 1
      have hj : j + 1 = L := by
        dsimp [j]
        omega
      rw [← hj]
      exact le_csSup hbounded (Set.mem_range_self j)
    have hresult :=
      binary_entropyRate_le_of_capped_bounds μ hρ (sSup S) hcommon
    calc
      μ.entropyRate ≤ returnGapOneMass μ * sSup S := hresult
      _ = sSup S * returnGapOneMass μ := mul_comm _ _

end Agafonov.Kamae1973

#print axioms Agafonov.Kamae1973.entropyRate_le_capped_with_tail
#print axioms Agafonov.Kamae1973.cappedEntropy_le_binary_increment
#print axioms Agafonov.Kamae1973.inducedCapped_entropyRate_le_binary
#print axioms Agafonov.Kamae1973.binary_entropyRate_le_of_capped_bounds
#print axioms Agafonov.Kamae1973.inducedCapped_entropyRates_bddAbove
#print axioms Agafonov.Kamae1973.abramov_entropyRate_sSup
