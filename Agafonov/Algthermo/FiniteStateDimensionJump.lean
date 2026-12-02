import Agafonov.Algthermo.EquilibriumSpectrum
import Agafonov.Algthermo.EndpointSupportingSlopes
import Mathlib.Analysis.SpecificLimits.Basic

namespace Agafonov.Algthermo

open Filter Topology

noncomputable section

private theorem alphabetLog_pos {b : ℕ} (hb : 2 ≤ b) :
    0 < logBits b := by
  have h : (1 : ℝ) < b := by exact_mod_cast (show 1 < b by omega)
  exact div_pos (Real.log_pos h) (Real.log_pos (by norm_num))

/-- The upper bound holds for every equilibrium tape, including tapes
with multiple empirical limit profiles. -/
theorem equilibriumDimension_endpoint_bound
    {b : ℕ} (hb : 2 ≤ b) (A : List (Fin b) → ℝ) (hA : IsWordEnergy A)
    (c r : ℝ) (hc : 0 < c)
    (hd : HasDerivWithinAt (wordPressure A) r (Set.Ici c) c)
    (β : ℝ) (hβ : c < β) (x : ℕ → Fin b)
    (hx : IsEquilibriumSequence A β x) :
    let α := LetterDistribution.uniform b (by omega)
    finiteStateDimension α x ≤ finiteStateStrongDimension α x ∧
      finiteStateStrongDimension α x ≤
        (wordPressure A c - c * r) / logBits b := by
  let α := LetterDistribution.uniform b (by omega)
  have hα : α.FullSupport := by
    intro a
    change 0 < (b : ℝ)⁻¹
    positivity
  have hP := (energyPressure b hb A hA).2.2.1
  obtain ⟨e, he, hU⟩ := (equilibriumDimension b hb A hA β x hx).2.1
  have hbound := supportingEntropy_endpoint_le (wordPressure A) c r β e
    hP hd hc hβ he
  refine ⟨finiteStateDimension_le_finiteStateStrongDimension hb α hα x, ?_⟩
  apply (le_div_iff₀ (alphabetLog_pos hb)).2
  change finiteStateStrongDimension α x * logBits b ≤ _
  rw [show finiteStateStrongDimension α x * logBits b =
    wordPressure A β - β * e from hU]
  exact hbound

/-- The infimum over actual equilibrium tapes has the endpoint limit.
Only nonemptiness at positive temperatures is required here. -/
theorem equilibriumDimension_endpoint_limit
    {b : ℕ} (hb : 2 ≤ b) (A : List (Fin b) → ℝ) (hA : IsWordEnergy A)
    (c r : ℝ) (hc : 0 < c)
    (hd : HasDerivWithinAt (wordPressure A) r (Set.Ici c) c)
    (hex : ∀ β : ℝ, 0 < β → ∃ x, IsEquilibriumSequence A β x) :
    let α := LetterDistribution.uniform b (by omega)
    let infDim := fun β => sInf {u : ℝ | ∃ x, IsEquilibriumSequence A β x ∧
      u = finiteStateDimension α x}
    Tendsto infDim (nhdsWithin c (Set.Ioi c))
      (𝓝 ((wordPressure A c - c * r) / logBits b)) := by
  let α := LetterDistribution.uniform b (by omega)
  let R : ℝ → Set ℝ := fun β =>
    {u | ∃ x, IsEquilibriumSequence A β x ∧ u = finiteStateDimension α x}
  let T := (wordPressure A c - c * r) / logBits b
  change Tendsto (fun β => sInf (R β)) (nhdsWithin c (Set.Ioi c)) (𝓝 T)
  have hP := (energyPressure b hb A hA).2.2.1
  have hL := alphabetLog_pos hb
  have hne (β : ℝ) (hβ : 0 < β) : (R β).Nonempty := by
    obtain ⟨x, hx⟩ := hex β hβ
    exact ⟨finiteStateDimension α x, x, hx, rfl⟩
  have hbelow (β : ℝ) : BddBelow (R β) := by
    refine ⟨0, ?_⟩
    rintro u ⟨x, _, rfl⟩
    exact finiteStateDimension_nonneg α x
  have hm : ∀ᶠ β in nhdsWithin c (Set.Ioi c), β ∈ Set.Ioi c :=
    self_mem_nhdsWithin
  apply tendsto_order.2
  constructor
  · intro z hz
    obtain ⟨w, hzw, hwT⟩ := exists_between hz
    have hwT' : w < (wordPressure A c - c * r) / logBits b := hwT
    have hnear := supportingEntropy_endpoint_eventually_gt
      (wordPressure A) c r (logBits b) w hP hd hc hL hwT'
    filter_upwards [hm, hnear] with β hβ hnearβ
    have hβpos : 0 < β := hc.trans hβ
    apply hzw.trans_le
    apply le_csInf (hne β hβpos)
    rintro u ⟨x, hx, rfl⟩
    obtain ⟨e, he, hD⟩ := (equilibriumDimension b hb A hA β x hx).1
    have hEq : finiteStateDimension α x =
        (wordPressure A β - β * e) / logBits b :=
      (eq_div_iff hL.ne').2 hD
    rw [hEq]
    exact (hnearβ e he).le
  · intro z hz
    filter_upwards [hm] with β hβ
    have hβ' : c < β := hβ
    obtain ⟨x, hx⟩ := hex β (hc.trans hβ')
    have hU := equilibriumDimension_endpoint_bound hb A hA c r hc hd β hβ' x hx
    have hbound : finiteStateDimension α x ≤ T := hU.1.trans hU.2
    exact ((csInf_le (hbelow β)
      (show finiteStateDimension α x ∈ R β from ⟨x, hx, rfl⟩)).trans hbound).trans_lt hz

/-- A positive endpoint with a right derivative has a stationary
equilibrium law whose entropy is the right endpoint entropy.
Compactness is taken in cylinder coordinates, not in entropy rate. -/
theorem equilibriumLaw_endpoint_entropy
    {b : ℕ} (hb : 2 ≤ b) (A : List (Fin b) → ℝ) (hA : IsWordEnergy A)
    (c r : ℝ) (hc : 0 < c)
    (hd : HasDerivWithinAt (wordPressure A) r (Set.Ici c) c)
    (hex : ∀ β : ℝ, 0 < β → ∃ μ, IsEnergyEquilibrium A β μ) :
    ∃ μ, IsEnergyEquilibrium A c μ ∧
      μ.entropyRate / Real.log 2 = wordPressure A c - c * r := by
  classical
  let P := wordPressure A
  have hP : ConvexOn ℝ Set.univ P := (energyPressure b hb A hA).2.2.1
  have hcont : Continuous P := continuousOn_univ.mp (hP.continuousOn isOpen_univ)
  let β : ℕ → ℝ := fun n => c + 1 / ((n : ℝ) + 1)
  have hβgt (n : ℕ) : c < β n := by
    dsimp only [β]
    exact lt_add_of_pos_right _ (by positivity)
  have hβlim : Tendsto β atTop (𝓝 c) := by
    simpa only [β, add_zero] using
      (tendsto_const_nhds (x := c)).add
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hβwithin : Tendsto β atTop (nhdsWithin c (Set.Ioi c)) := by
    rw [nhdsWithin, tendsto_inf]
    refine ⟨hβlim, tendsto_principal.2 ?_⟩
    exact Eventually.of_forall hβgt
  let ν : ℕ → BlockFamily (Fin b) :=
    fun n => Classical.choose (hex (β n) (hc.trans (hβgt n)))
  have hν (n : ℕ) : IsEnergyEquilibrium A (β n) (ν n) :=
    Classical.choose_spec (hex (β n) (hc.trans (hβgt n)))
  have heq (n : ℕ) :
      (ν n).entropyRate / Real.log 2 + β n * lawMeanEnergy A (ν n) = P (β n) :=
    hν n
  have henergy : Tendsto (fun n => lawMeanEnergy A (ν n)) atTop (𝓝 r) :=
    supportingSlope_endpoint_tendsto P c r β (fun n => lawMeanEnergy A (ν n))
      hP hd hβwithin (fun n => stationaryEquilibrium_subgradient hb A hA _ _ (hν n))
  have hfree : Tendsto (fun n => (ν n).entropyRate / Real.log 2 +
      c * lawMeanEnergy A (ν n)) atTop (𝓝 (P c)) := by
    have hPc : Tendsto (fun n => P (β n)) atTop (𝓝 (P c)) :=
      (hcont.continuousAt (x := c)).tendsto.comp hβlim
    have hdiff : Tendsto (fun n => c - β n) atTop (𝓝 0) := by
      simpa only [sub_self] using (tendsto_const_nhds (x := c)).sub hβlim
    have ht : Tendsto (fun n => P (β n) + (c - β n) * lawMeanEnergy A (ν n))
        atTop (𝓝 (P c)) := by
      simpa only [zero_mul, add_zero] using hPc.add (hdiff.mul henergy)
    have he : (fun n => (ν n).entropyRate / Real.log 2 +
        c * lawMeanEnergy A (ν n)) =
        fun n => P (β n) + (c - β n) * lawMeanEnergy A (ν n) := by
      funext n
      rw [← heq n]
      ring
    rw [he]
    exact ht
  obtain ⟨φ, hφ, μ, hlim⟩ := BlockFamily.exists_subseq_tendsto ν
  have hφlim : Tendsto φ atTop atTop := hφ.tendsto_atTop
  have hblockE (n : ℕ) (hn : 0 < n) :
      r ≤ blockMeanEnergy A μ n := by
    have ht := blockMeanEnergy_lawLimit A (fun k => ν (φ k)) μ hlim n
    exact le_of_tendsto_of_tendsto (henergy.comp hφlim) ht
      (Eventually.of_forall (fun k => lawMeanEnergy_le_blockMean A hA (ν (φ k)) hn))
  have hμE : r ≤ lawMeanEnergy A μ := by
    have ht : Tendsto (blockMeanEnergy A μ) atTop (𝓝 (lawMeanEnergy A μ)) :=
      stationaryWordEnergy_tendsto A hA μ
    apply ge_of_tendsto ht
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    exact hblockE n hn
  have hblockF (n : ℕ) (hn : 0 < n) : P c ≤ blockFreeEnergy A c μ n := by
    have ht := blockFreeEnergy_lawLimit A c (fun k => ν (φ k)) μ hlim n
    exact le_of_tendsto_of_tendsto (hfree.comp hφlim) ht
      (Eventually.of_forall (fun k => lawFreeEnergy_le_blockFree A hA c hc.le
        (ν (φ k)) hn))
  have hμF : P c ≤ μ.entropyRate / Real.log 2 + c * lawMeanEnergy A μ := by
    apply ge_of_tendsto (blockFreeEnergy_tendsto A hA c μ)
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    exact hblockF n hn
  have hμ : IsEnergyEquilibrium A c μ :=
    le_antisymm (stationaryVariational_bound hb A hA μ c) hμF
  have hsupport := stationaryEquilibrium_subgradient hb A hA c μ hμ
  have hright : Tendsto (slope P c) (nhdsWithin c (Set.Ioi c)) (𝓝 r) :=
    (hasDerivWithinAt_iff_tendsto_slope' (show c ∉ Set.Ioi c by simp)).1
      hd.Ioi_of_Ici
  have hμupper : lawMeanEnergy A μ ≤ r := by
    apply ge_of_tendsto hright
    have hm : ∀ᶠ t in nhdsWithin c (Set.Ioi c), t ∈ Set.Ioi c :=
      self_mem_nhdsWithin
    exact hm.mono (fun t ht => supportingSlope_rightSecant P c
      (lawMeanEnergy A μ) t ht hsupport)
  have he : lawMeanEnergy A μ = r := le_antisymm hμupper hμE
  refine ⟨μ, hμ, ?_⟩
  have hEq : μ.entropyRate / Real.log 2 + c * lawMeanEnergy A μ =
      wordPressure A c := hμ
  rw [he] at hEq
  exact eq_sub_of_add_eq hEq

/-- The finite-state dimension jump follows from the two transition
classifications and positive-temperature existence of stationary
maximizers. The latter is separated from the pressure classification. -/
theorem finiteStateDimensionJump_of_equilibriumExistence
    (hmatrix : MatrixPressureTransitionsStatement)
    (htropical : TropicalPressureTransitionsStatement)
    (hex : ∀ (b d : ℕ), 2 ≤ b → ∀ M : WeightedEdges b d, M.Complete →
      ∀ mode β, 0 < β → ∃ μ, IsEnergyEquilibrium (M.energy mode) β μ) :
    FiniteStateDimensionJumpStatement := by
  intro b d hb M hM mode
  let A := M.energy mode
  have htrans : FiniteStateTransitions A := by
    cases mode with
    | matrixProduct => exact hmatrix b d hb M hM
    | tropical => exact htropical b d hb M hM
  have hA : IsWordEnergy A := htrans.1
  have hLaw (β : ℝ) (hβ : 0 < β) : ∃ μ, IsEnergyEquilibrium A β μ :=
    hex b d hb M hM mode β hβ
  have hTape (β : ℝ) (hβ : 0 < β) : ∃ x, IsEquilibriumSequence A β x := by
    obtain ⟨μ, hμ⟩ := hLaw β hβ
    exact equilibriumLaw_realized A β μ hμ
  refine ⟨hTape, ?_⟩
  intro c hc hgreat
  obtain ⟨_, ⟨r, hr, hd⟩, _⟩ := htrans.2.2.2.1 c hc hgreat
  have hdEq : derivWithin (wordPressure A) (Set.Ici c) c = r :=
    hd.derivWithin (uniqueDiffWithinAt_Ici c)
  let δ := c * (r - uniformMeanEnergy A)
  have hδ : 0 < δ := mul_pos hc (sub_pos.mpr hr)
  have hline : wordPressure A c = logBits b + c * uniformMeanEnergy A :=
    hgreat.1
  have hnum : wordPressure A c - c * r = logBits b - δ := by
    rw [hline]
    dsimp only [δ]
    ring
  have hratio : (wordPressure A c - c * r) / logBits b =
      1 - δ / logBits b := by
    rw [hnum, sub_div, div_self (alphabetLog_pos hb).ne']
  dsimp only
  rw [hdEq]
  change 0 < δ ∧ _
  refine ⟨hδ, ?_, ?_, ?_⟩
  · intro β hβ x hx
    have h := equilibriumDimension_endpoint_bound hb A hA c r hc hd β hβ x hx
    dsimp only at h
    rw [hratio] at h
    exact h
  · have h := equilibriumDimension_endpoint_limit hb A hA c r hc hd hTape
    dsimp only at h
    rw [hratio] at h
    exact h
  · obtain ⟨μ, hμ, hμent⟩ := equilibriumLaw_endpoint_entropy hb A hA c r hc hd hLaw
    exact ⟨μ, hμ, hμent.trans hnum⟩

/-- A finite-block variational approximation suffices to supply the
existence premise in the dimension corollary. -/
theorem finiteStateDimensionJump_of_blockApproximation
    (hmatrix : MatrixPressureTransitionsStatement)
    (htropical : TropicalPressureTransitionsStatement)
    (happrox : ∀ (b d : ℕ), 2 ≤ b → ∀ M : WeightedEdges b d, M.Complete →
      ∀ mode (β : ℝ), 0 < β →
        ∃ ν : ℕ → BlockFamily (Fin b),
          ∀ n : ℕ, 0 < n → ∀ ε : ℝ, 0 < ε →
            ∀ᶠ k in atTop, wordPressure (M.energy mode) β - ε ≤
              blockFreeEnergy (M.energy mode) β (ν k) n) :
    FiniteStateDimensionJumpStatement := by
  apply finiteStateDimensionJump_of_equilibriumExistence hmatrix htropical
  intro b d hb M hM mode β hβ
  have htrans : FiniteStateTransitions (M.energy mode) := by
    cases mode with
    | matrixProduct => exact hmatrix b d hb M hM
    | tropical => exact htropical b d hb M hM
  obtain ⟨ν, hν⟩ := happrox b d hb M hM mode β hβ
  exact equilibrium_of_blockApproximation hb (M.energy mode) htrans.1 β ν hν

end

end Agafonov.Algthermo

#print axioms Agafonov.Algthermo.equilibriumDimension_endpoint_bound
#print axioms Agafonov.Algthermo.equilibriumDimension_endpoint_limit
#print axioms Agafonov.Algthermo.equilibriumLaw_endpoint_entropy
#print axioms Agafonov.Algthermo.finiteStateDimensionJump_of_equilibriumExistence
#print axioms Agafonov.Algthermo.finiteStateDimensionJump_of_blockApproximation
