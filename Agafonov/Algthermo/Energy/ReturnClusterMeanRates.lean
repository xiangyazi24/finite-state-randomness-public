module
public import Agafonov.Algthermo.Energy.ReturnClusterEnergy
public import Agafonov.Algthermo.Energy.ChannelMeanCuts
public import Agafonov.Algthermo.Energy.ChannelMeanRates
public import Agafonov.Algthermo.Energy.ExpectedChannelRates
public import Mathlib.Tactic.Ring
@[expose] public section

/-!
# Mean rates of grouped return channels

This gives the expected-rate and cut estimates in the skew-product lemma and Lemma Rates(a).

The expected orbit energy has a limiting rate and a uniform cut error.
For a fixed initial cluster, exposing a prefix changes the expected
continuation only by the prefix length cost and the cut error. Mixing
the prefix action therefore gives the same asymptotic rate for every
initial cluster.
-/

namespace Agafonov.Algthermo.Energy

open Algthermo Filter Topology
open scoped BigOperators Classical

noncomputable section

variable {b d p : ℕ} (M : WeightedEdges b d) (mode : EnergyAggregation)
    {J : Finset (Fin d)} {v : List (Fin b)}

/-- Total letter length of a macro of first-return slots. -/
def returnMacroLength (x : Fin p → ReturnLetter v) : ℝ :=
  (((List.ofFn x).map Subtype.val).flatten.length : ℝ)

/-- Energy of a macro word from a prescribed return cluster. -/
def groupedReturnClusterEnergy (J D : Finset (Fin d))
    (X : List (Fin p → ReturnLetter v)) : ℝ :=
  returnClusterEnergy M mode J D ((X.map List.ofFn).flatten)

/-- Orbit average energy of a macro word. -/
def groupedReturnOrbitEnergy (J : Finset (Fin d)) (C : ↥(M.columnClusters J v))
    (X : List (Fin p → ReturnLetter v)) : ℝ :=
  M.orbitEnergy mode J (M.returnOrbit J v C.val) (((X.map List.ofFn).flatten).map Subtype.val).flatten

private theorem groupedReturn_length_eq (X : List (Fin p → ReturnLetter v)) :
    ((((X.map List.ofFn).flatten).map Subtype.val).flatten.length : ℝ) =
      (X.map returnMacroLength).sum := by
  induction X with
  | nil => simp only [List.map_nil,List.flatten_nil,List.length_nil,Nat.cast_zero,List.sum_nil]
  | cons x X ih =>
    simp only [List.map_cons, List.flatten_cons, List.map_append, List.flatten_append,
      List.length_append, Nat.cast_add, List.sum_cons, returnMacroLength, ih]

private theorem groupedReturn_firstReturn (X : List (Fin p → ReturnLetter v)) (w : List (Fin b))
    (hw : w ∈ ((X.map List.ofFn).flatten).map Subtype.val) : FirstReturnWord v w := by
  obtain ⟨y, _, rfl⟩ := List.mem_map.mp hw
  exact y.property

/-- The grouped energy from every initial orbit cluster is bounded by a
common constant times the total letter length. -/
theorem exists_groupedReturnClusterEnergy_lengthBound (hM : M.Complete)
    (hJ : M.CompleteComponent J) (hv : M.ReturnMarker v) (C : ↥(M.columnClusters J v)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (X : List (Fin p → ReturnLetter v)) (D : ↥(M.returnOrbit J v C.val)),
      |groupedReturnClusterEnergy M mode J D.val X| ≤ B * (X.map returnMacroLength).sum := by
  obtain ⟨B, hB, hbound⟩ := exists_runSize_abs_lengthBound M hM
  refine ⟨B, hB, ?_⟩
  intro X D
  let Y := (X.map List.ofFn).flatten
  let w := (Y.map Subtype.val).flatten
  have hlen : (w.length : ℝ) = (X.map returnMacroLength).sum := groupedReturn_length_eq X
  change |if w = [] then 0 else M.runSize mode w (fun q => q 0 ∈ D.val ∧ ∀ t, q t ∈ J)| ≤ _
  rw [← hlen]
  by_cases hw : w = []
  · rw [ite_eq_left hw]
    simp [hw]
  · rw [ite_eq_right hw]
    have hdst := (returnOrbitWordAction M hJ hv C Y D).property
    have hdst' : (returnOrbitWordAction M hJ hv C Y D).val ∈ M.columnClusters J v :=
      (Finset.mem_filter.mp hdst).1
    obtain ⟨j, hj⟩ := columnCluster_nonempty M hdst'
    obtain ⟨i, hi, q, hq, hstay, hqi, _⟩ :=
      (returnOrbitWordAction_supports M hJ hv C Y D j).2 hj
    exact hbound mode w hw _ ⟨q, hq, hqi.symm ▸ hi, hstay⟩

/-- Taking the expected orbit average commutes with averaging over the
initial cluster. -/
theorem plantingWeightedExpect_groupedReturnOrbitEnergy_eq_mean
    (hv : v ≠ []) (C : ↥(M.columnClusters J v))
    (s : List (PlantingLaw (Fin p → ReturnLetter v) returnMacroLength))
    (hA : ∀ D : ↥(M.returnOrbit J v C.val), PlantingLengthBound returnMacroLength
      (fun X : List (Fin p → ReturnLetter v) => groupedReturnClusterEnergy M mode J D.val X)) :
    plantingWeightedExpect s (groupedReturnOrbitEnergy M mode J C) =
      (∑ D : ↥(M.returnOrbit J v C.val),
        plantingWeightedExpect s (fun X => groupedReturnClusterEnergy M mode J D.val X)) /
          ((M.returnOrbit J v C.val).card : ℝ) := by
  let O := M.returnOrbit J v C.val
  let A (D : ↥O) (X : List (Fin p → ReturnLetter v)) := groupedReturnClusterEnergy M mode J D.val X
  let c : ℝ := O.card
  have he (X : List (Fin p → ReturnLetter v)) :
      groupedReturnOrbitEnergy M mode J C X = c⁻¹ * ∑ D : ↥O, A D X := by
    unfold groupedReturnOrbitEnergy
    rw [orbitEnergy_eq_mean_returnClusterEnergy M mode J O hv, div_eq_inv_mul]
    rfl
  calc
    _ = plantingWeightedExpect s (fun X => c⁻¹ * ∑ D : ↥O, A D X) :=
      congrArg (plantingWeightedExpect s) (funext he)
    _ = c⁻¹ * plantingWeightedExpect s (fun X => ∑ D : ↥O, A D X) :=
      plantingWeightedExpect_const_mul s _ _
    _ = _ := by
      rw [plantingWeightedExpect_finsetSum s Finset.univ A hA]
      exact (div_eq_inv_mul _ _).symm

private theorem finiteActionExpectation_eq_iterate {I Ω : Type*} [Fintype I] {ℓ : Ω → ℝ}
    (μ : PlantingLaw Ω ℓ) (hℓ : ∀ x, 0 ≤ ℓ x) (σ : Ω → Equiv.Perm I)
    (f : I → ℝ) (n : ℕ) (i : I) :
    plantingWeightedExpect (List.replicate n μ) (fun X => f (permutationWordAction σ X i)) =
      channelKernelIterate (permutationKernel μ.mass σ) n f i := by
  let F (X : List Ω) := f (permutationWordAction σ X i)
  have hF : PlantingLengthBound ℓ F := by
    refine ⟨∑ j, |f j|, 0, fun X => ?_⟩
    simp only [zero_mul, add_zero, F]
    exact Finset.single_le_sum (fun j _ => abs_nonneg (f j))
      (Finset.mem_univ (permutationWordAction σ X i))
  rw [channelKernelIterate_eq_permutationIIDKernel μ hℓ σ f n i]
  change plantingWeightedExpect (List.replicate n μ) F =
    channelKernelApply (permutationKernel (plantingIIDTupleLaw μ hℓ n).mass
      (fun x => permutationWordAction σ (List.ofFn x))) f i
  rw [channelKernelApply_permutationKernel]
  exact (plantingWeightedExpect_iid_hasSum μ n F hF).2.tsum_eq.symm

private theorem channelKernelIterate_add_apply {I : Type*} [Fintype I]
    (P : I → I → ℝ) (a b : ℕ) (f : I → ℝ) (i : I) :
    channelKernelIterate P (a + b) f i =
      channelKernelIterate P a (channelKernelIterate P b f) i := by
  induction a generalizing i with
  | zero => simp only [Nat.zero_add, channelKernelIterate]
  | succ a ih =>
    rw [Nat.succ_add]
    change channelKernelApply P (channelKernelIterate P (a + b) f) i =
      channelKernelApply P (channelKernelIterate P a (channelKernelIterate P b f)) i
    rw [funext ih]

private theorem iterate_permutationIIDKernel_eq_mul {I Ω : Type*} [Fintype I] {ℓ : Ω → ℝ}
    (μ : PlantingLaw Ω ℓ) (hℓ : ∀ x, 0 ≤ ℓ x) (σ : Ω → Equiv.Perm I)
    (f : I → ℝ) (L t : ℕ) (i : I) :
    channelKernelIterate (permutationIIDKernel μ hℓ σ L) t f i =
      channelKernelIterate (permutationKernel μ.mass σ) (t * L) f i := by
  induction t generalizing i with
  | zero => simp only [Nat.zero_mul, channelKernelIterate]
  | succ t ih =>
    let P := permutationKernel μ.mass σ
    change channelKernelApply (permutationIIDKernel μ hℓ σ L)
      (channelKernelIterate (permutationIIDKernel μ hℓ σ L) t f) i =
        channelKernelIterate P ((t + 1) * L) f i
    rw [funext ih, ← channelKernelIterate_eq_permutationIIDKernel μ hℓ σ _ L i,
      ← channelKernelIterate_add_apply P L (t * L), Nat.succ_mul, Nat.add_comm L (t * L)]

private theorem groupedReturnClusterExpectation_bound
    (C : ↥(M.columnClusters J v)) (μ : PlantingLaw (Fin p → ReturnLetter v) returnMacroLength)
    (B : ℝ) (hB : ∀ (X : List (Fin p → ReturnLetter v)) (D : ↥(M.returnOrbit J v C.val)),
      |groupedReturnClusterEnergy M mode J D.val X| ≤ B * (X.map returnMacroLength).sum)
    (n : ℕ) (D : ↥(M.returnOrbit J v C.val)) :
    |plantingWeightedExpect (List.replicate n μ)
      (fun X => groupedReturnClusterEnergy M mode J D.val X)| ≤
        (B * μ.meanLength) * (n : ℝ) := by
  have h := plantingWeightedExpect_abs_le (List.replicate n μ)
    (fun X => groupedReturnClusterEnergy M mode J D.val X) (C := 0)
    (fun X => by simpa only [zero_add] using hB X D)
  simp only [zero_add, List.map_replicate, List.sum_replicate, nsmul_eq_mul] at h
  exact h.trans_eq (by ring)

/-- For any full-support law on positive-size return macros, the
expected energies at all starting clusters have the same limiting
rate as the expected orbit energy. The orbit also has bounded
finite-length error. -/
theorem groupedReturnClusterMeanRates (hM : M.Complete)
    (hJ : M.CompleteComponent J) (hv : M.ReturnMarker v)
    (C : ↥(M.columnClusters J v)) (hp : 0 < p)
    (μ : PlantingLaw (Fin p → ReturnLetter v) returnMacroLength)
    (hfull : ∀ x, 0 < μ.mass x) :
    let u := fun (n : ℕ) (D : ↥(M.returnOrbit J v C.val)) =>
      plantingWeightedExpect (List.replicate n μ) (fun X => groupedReturnClusterEnergy M mode J D.val X)
    let a := fun n : ℕ => plantingWeightedExpect (List.replicate n μ) (groupedReturnOrbitEnergy M mode J C)
    ∃ θ K : ℝ, 0 ≤ K ∧ (∀ D, Tendsto (fun n : ℕ => u n D / n) atTop (𝓝 θ)) ∧
      Tendsto (fun n : ℕ => a n / n) atTop (𝓝 θ) ∧
      ∀ n : ℕ, (n : ℝ) * θ ≤ a n ∧ a n ≤ (n : ℝ) * θ + K := by
  let Ω := Fin p → ReturnLetter v
  let O := M.returnOrbit J v C.val
  let I := ↥O
  let A (X : List Ω) (D : I) := groupedReturnClusterEnergy M mode J D.val X
  let F (X : List Ω) := groupedReturnOrbitEnergy M mode J C X
  let u (n : ℕ) (D : I) := plantingWeightedExpect (List.replicate n μ) (fun X => A X D)
  let a (n : ℕ) := plantingWeightedExpect (List.replicate n μ) F
  let σ (x : Ω) := returnMacroAction M hJ hv C x
  let move (X : List Ω) (D : I) := permutationWordAction σ X D
  let : Nonempty I := ⟨⟨C.val, returnOrbit_self_mem M hJ hv C⟩⟩
  have hℓ (x : Ω) : 0 ≤ returnMacroLength x := Nat.cast_nonneg _
  obtain ⟨B, _, hA⟩ := exists_groupedReturnClusterEnergy_lengthBound M mode hM hJ hv C
  obtain ⟨B', _, hOrbitLength⟩ := exists_returnOrbitEnergy_abs_lengthBound M hM
  have hFbound (X : List Ω) : |F X| ≤ B' * (X.map returnMacroLength).sum := by
    rw [← groupedReturn_length_eq X]
    exact hOrbitLength mode J v hJ hv C _ (groupedReturn_firstReturn X)
  have hAint (D : I) : PlantingLengthBound returnMacroLength (fun X => A X D) :=
    ⟨0, B, fun X => by simpa only [zero_add] using hA X D⟩
  have hFint : PlantingLengthBound returnMacroLength F :=
    ⟨0, B', fun X => by simpa only [zero_add] using hFbound X⟩
  obtain ⟨K, _, hClusterCut⟩ := exists_returnClusterEnergy_cut M mode hJ hv
  have hcut (U W : List Ω) (D : I) :
      A (U ++ W) D ≤ A U D + A W (move U D) ∧
        A U D + A W (move U D) ≤ A (U ++ W) D + K := by
    have h := hClusterCut C (U.map List.ofFn).flatten (W.map List.ofFn).flatten D
    have hmove : move U D = returnOrbitWordAction M hJ hv C (U.map List.ofFn).flatten D :=
      congrArg (fun e : Equiv.Perm I => e D) (returnMacroWordAction_eq_flatten M hJ hv C U)
    rw [hmove]
    simpa only [A, groupedReturnClusterEnergy, List.map_append, List.flatten_append] using h
  obtain ⟨K', hK', hOrbitCut⟩ := exists_returnOrbitEnergy_cut M mode hJ hv
  have hFcut (U W : List Ω) : F (U ++ W) ≤ F U + F W ∧ F U + F W ≤ F (U ++ W) + K' := by
    have h := hOrbitCut C ((U.map List.ofFn).flatten.map Subtype.val)
      ((W.map List.ofFn).flatten.map Subtype.val) (groupedReturn_firstReturn U)
        (groupedReturn_firstReturn W)
    simpa only [F, groupedReturnOrbitEnergy, List.map_append, List.flatten_append] using h
  obtain ⟨θ, hθ, habound⟩ := expectedChannelRate_bounds μ F hFint rfl K' hFcut
  refine ⟨θ, K', hK', ?_, hθ, habound⟩
  intro D
  have hc : 0 < (O.card : ℝ) :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨C.val, returnOrbit_self_mem M hJ hv C⟩)
  have hmean (n : ℕ) : (∑ E : I, u n E) = (Fintype.card I : ℝ) * a n := by
    have he := plantingWeightedExpect_groupedReturnOrbitEnergy_eq_mean M mode hv.1 C
      (List.replicate n μ) hAint
    change a n = (∑ E : I, u n E) / (O.card : ℝ) at he
    have hcard : Fintype.card I = O.card := Fintype.card_coe _
    rw [hcard, he, mul_comm (O.card : ℝ), div_mul_cancel₀ _ hc.ne']
  have huAbs (n : ℕ) (E : I) : |u n E| ≤ (B * μ.meanLength) * (n : ℝ) :=
    groupedReturnClusterExpectation_bound M mode C μ B hA n E
  have haAbs (n : ℕ) : |a n| ≤ (B' * μ.meanLength) * (n : ℝ) := by
    have h := plantingWeightedExpect_abs_le (List.replicate n μ) F (C := 0)
      (fun X => by simpa only [zero_add] using hFbound X)
    change |a n| ≤ _ at h
    simp only [zero_add, List.map_replicate, List.sum_replicate, nsmul_eq_mul] at h
    exact h.trans_eq (by ring)
  have hB (n : ℕ) (E : I) : |u n E - a n| ≤ ((B + B') * μ.meanLength) * (n : ℝ) := by
    calc
      _ ≤ |u n E| + |a n| := by
        simpa only [sub_eq_add_neg, abs_neg] using abs_add_le (u n E) (-a n)
      _ ≤ (B * μ.meanLength) * (n : ℝ) + (B' * μ.meanLength) * (n : ℝ) :=
        add_le_add (huAbs n E) (haAbs n)
      _ = _ := by ring
  obtain ⟨L, _, δ, hδ, hfloor⟩ := exists_returnMacroKernel_uniformFloor M hJ hv C hp μ hℓ hfull
  let P := permutationIIDKernel μ hℓ σ L
  obtain ⟨hrow, hcol⟩ := permutationIIDKernel_stochastic μ hℓ σ L
  let err (t : ℕ) := K + B * ((List.replicate (t * L) μ).map PlantingLaw.meanLength).sum
  have hmix (t n : ℕ) (E : I) : |u n E - channelKernelIterate P t (u n) E| ≤ err t + err t := by
    let m := t * L
    have hpre := channelMean_prefixCut μ A move B K hA hcut m n E
    change |u (m + n) E - plantingWeightedExpect (List.replicate m μ)
      (fun X => u n (permutationWordAction σ X E))| ≤ err t at hpre
    rw [finiteActionExpectation_eq_iterate μ hℓ σ (u n) m E] at hpre
    have hpost := channelMean_suffixCut μ A move B K hA hcut n m E
    change |u (n + m) E - u n E| ≤ err t at hpost
    rw [Nat.add_comm n m] at hpost
    change |u n E - channelKernelIterate (permutationIIDKernel μ hℓ σ L) t (u n) E| ≤ _
    rw [iterate_permutationIIDKernel_eq_mul μ hℓ σ (u n) L t E]
    calc
      _ ≤ |u n E - u (m + n) E| +
          |u (m + n) E - channelKernelIterate (permutationKernel μ.mass σ) m (u n) E| := by
        simpa only [sub_add_sub_cancel] using abs_add_le (u n E - u (m + n) E)
          (u (m + n) E - channelKernelIterate (permutationKernel μ.mass σ) m (u n) E)
      _ ≤ err t + err t := add_le_add (by rwa [abs_sub_comm]) hpre
  exact channelMeanRate_of_mixing P δ hδ hrow hcol hfloor u a θ
    ((B + B') * μ.meanLength) hmean hB (fun t => err t + err t) hmix hθ D

end
end Agafonov.Algthermo.Energy
