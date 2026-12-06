module
public import Agafonov.Algthermo.Energy.PlantingDeficits
public import Agafonov.Algthermo.Energy.ChannelSeparation
public import Agafonov.Algthermo.Energy.EqualReturnCounts
@[expose] public section

/-!
# A nonnegative active mixture from the word bound

This is the finite separation step in the proof of Theorem C, together
with the common return counts needed by the planting law.

The active simplex separates from a finite strictly negative mixture
when the intrinsic word bound holds. A strictly negative mixture can
be amplified at a common return count, planted in the uniform return
law, and used to produce a word that violates the bound.
-/

namespace Agafonov.Algthermo.Energy

open Algthermo
open scoped BigOperators Classical

noncomputable section

private theorem returnCenteredOrbit_subadditive {b d : ℕ} (M : WeightedEdges b d)
    (mode : EnergyAggregation) {v : List (Fin b)} (hv : M.ReturnMarker v)
    (c : Finset (Fin d) × Finset (Finset (Fin d))) (hc : M.ActiveOrbit mode v c)
    (m : ℝ) :
    let F := fun Y : List (ReturnLetter v) =>
      let w := (Y.map Subtype.val).flatten
      M.orbitEnergy mode c.1 c.2 w - m * (w.length : ℝ)
    ∀ U W, F (U ++ W) ≤ F U + F W := by
  obtain ⟨C, hC, hO⟩ := hc.2.1
  let C' : ↥(M.columnClusters c.1 v) := ⟨C, hC⟩
  obtain ⟨_, _, hcut⟩ := exists_returnOrbitEnergy_cut M mode hc.1 hv
  have hfirst (Y : List (ReturnLetter v)) (y : List (Fin b))
      (hy : y ∈ Y.map Subtype.val) : FirstReturnWord v y := by
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp hy
    exact x.property
  change ∀ U W : List (ReturnLetter v),
    M.orbitEnergy mode c.1 c.2 (((U ++ W).map Subtype.val).flatten) -
      m * (((U ++ W).map Subtype.val).flatten.length : ℝ) ≤
      (M.orbitEnergy mode c.1 c.2 (U.map Subtype.val).flatten - m * ((U.map Subtype.val).flatten.length : ℝ)) +
      (M.orbitEnergy mode c.1 c.2 (W.map Subtype.val).flatten - m * ((W.map Subtype.val).flatten.length : ℝ))
  intro U W
  have h : M.orbitEnergy mode c.1 (M.returnOrbit c.1 v C'.val)
      ((U.map Subtype.val ++ W.map Subtype.val).flatten) ≤
      M.orbitEnergy mode c.1 (M.returnOrbit c.1 v C'.val) (U.map Subtype.val).flatten +
      M.orbitEnergy mode c.1 (M.returnOrbit c.1 v C'.val) (W.map Subtype.val).flatten :=
    (hcut C' (U.map Subtype.val) (W.map Subtype.val) (hfirst U) (hfirst W)).1
  rw [show M.returnOrbit c.1 v C'.val = c.2 from hO.symm, List.flatten_append] at h
  rw [List.map_append, List.flatten_append, List.length_append, Nat.cast_add, mul_add]
  linarith only [h]

private theorem finiteWeightedAtoms_sum {ι Ω : Type*} [Fintype ι] [DecidableEq Ω]
    (X : ι → Ω) (a : ι → ℝ) (g : Ω → ℝ) :
    (∑ x ∈ Finset.univ.image X, (∑ i, if X i = x then a i else 0) * g x) =
      ∑ i, a i * g (X i) := by
  let S := Finset.univ.image X
  let r := fun x : Ω => ∑ i, if X i = x then a i else 0
  have hS (i : ι) : X i ∈ S := Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
  change (∑ x ∈ S, r x * g x) = _
  calc
    _ = ∑ x ∈ S, ∑ i : ι, if X i = x then a i * g x else 0 := by
      apply Finset.sum_congr rfl
      intro x _
      change (∑ i : ι, if X i = x then a i else 0) * g x = _
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      by_cases h : X i = x
      · simp only [ite_eq_left h]
      · simp only [ite_eq_right h, zero_mul]
    _ = ∑ i : ι, ∑ x ∈ S, if X i = x then a i * g x else 0 := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      exact Finset.sum_ite_eq_of_mem S (X i) (fun x => a i * g x) (hS i)

private theorem activeNegativeCombination_contradicts_wordBound {b d : ℕ} (M : WeightedEdges b d)
    (mode : EnergyAggregation) (hb : 2 ≤ b) (hM : M.Complete)
    {v : List (Fin b)} (hv : M.ReturnMarker v)
    (hword : ∀ w : List (Fin b), uniformMeanEnergy (M.energy mode) * w.length ≤ M.energy mode w)
    {ι : Type*} [Fintype ι] (U : ι → List (ReturnLetter v)) (hU : ∀ i, U i ≠ [])
    (weights : ι → ℝ) (hweights : ∀ i, 0 ≤ weights i) (hnorm : ∑ i, weights i = 1)
    (hneg : ∀ c : ↥(Finset.univ.filter (M.ActiveOrbit mode v)),
      (∑ i, weights i *
        (M.orbitEnergy mode c.val.1 c.val.2 ((U i).map Subtype.val).flatten -
          uniformMeanEnergy (M.energy mode) * (((U i).map Subtype.val).flatten.length : ℝ))) < 0) :
    False := by
  classical
  let A := M.energy mode
  let m := uniformMeanEnergy A
  let I := ↥(Finset.univ.filter (M.ActiveOrbit mode v))
  let F (c : I) (Y : List (ReturnLetter v)) :=
    let w := (Y.map Subtype.val).flatten
    M.orbitEnergy mode c.val.1 c.val.2 w - m * (w.length : ℝ)
  obtain ⟨a, K, hK, _, ha, hactive, hbase⟩ := baseOrbitRates M mode hb hM hv
  have hsub (c : I) (U V : List (ReturnLetter v)) : F c (U ++ V) ≤ F c U + F c V :=
    returnCenteredOrbit_subadditive M mode hv c.val (Finset.mem_filter.mp c.property).2 m U V
  have hzero (c : I) : F c [] = 0 := by simp [F, WeightedEdges.orbitEnergy]
  obtain ⟨p, W, ω, hp, _, hlen, _, _, hω, hωsum, hdef⟩ :=
    exists_equalReturnCounts_deficit F hsub hzero
      U hU weights hweights hnorm hneg K
  let X (i : ι) (j : Fin p) := (W i).get (Fin.cast (hlen i).symm j)
  have hX (i : ι) : List.ofFn (X i) = W i := by
    calc
      _ = List.ofFn (W i).get := (List.ofFn_congr (hlen i) (W i).get).symm
      _ = _ := List.ofFn_get (W i)
  have hXword (i : ι) : returnMacroLetterWord (X i) = ((W i).map Subtype.val).flatten := by
    change ((List.ofFn (X i)).map Subtype.val).flatten = _
    rw [hX i]
  let S : Finset (Fin p → ReturnLetter v) := Finset.univ.image X
  let r (Y : Fin p → ReturnLetter v) := ∑ i, if X i = Y then ω i else 0
  have hr (Y : Fin p → ReturnLetter v) : 0 ≤ r Y := by
    change 0 ≤ ∑ i : ι, if X i = Y then ω i else 0
    apply Finset.sum_nonneg
    intro i _
    split_ifs <;> first | exact hω i | exact le_rfl
  have hS (Y : Fin p → ReturnLetter v) (hY : Y ∉ S) : r Y = 0 := by
    change (∑ i : ι, if X i = Y then ω i else 0) = 0
    apply Finset.sum_eq_zero
    intro i _
    exact ite_eq_right fun h => hY (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, h⟩)
  have hr1 : ∑ Y ∈ S, r Y = 1 := by
    have he : (∑ Y ∈ S, r Y) = ∑ i, ω i := by
      have hh : (∑ Y ∈ S, r Y * 1) = ∑ i, ω i * 1 :=
        finiteWeightedAtoms_sum X ω (fun _ => (1 : ℝ))
      simpa only [mul_one] using hh
    exact he.trans hωsum
  let R : PlantingLaw (Fin p → ReturnLetter v) returnMacroLength := supportedPlantingLaw S r hr hS hr1
  have hRS (x : Fin p → ReturnLetter v) (hx : x ∉ S) : R.mass x = 0 := hS x hx
  have hpull (g : (Fin p → ReturnLetter v) → ℝ) :
      (∑' x, R.mass x * g x) = ∑ i, ω i * g (X i) := by
    change (∑' x, r x * g x) = _
    have hs : HasSum (fun x => r x * g x) (∑ x ∈ S, r x * g x) :=
      hasSum_sum_of_ne_finset_zero (fun x hx => by rw [hS x hx, zero_mul])
    exact hs.tsum_eq.trans (finiteWeightedAtoms_sum X ω g)
  have hplant (c : ↥(returnClasses M v)) (hc : a c = 0) :
      (∑' x, R.mass x *
        (M.orbitEnergy mode c.val.1 c.val.2 (returnMacroLetterWord x) -
          uniformMeanEnergy (M.energy mode) * (returnMacroLetterWord x).length)) < -K := by
    let c' : I := ⟨c.val, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hactive c).2 hc⟩⟩
    let g (x : Fin p → ReturnLetter v) := M.orbitEnergy mode c.val.1 c.val.2 (returnMacroLetterWord x) -
      uniformMeanEnergy (M.energy mode) * (returnMacroLetterWord x).length
    change (∑' x, R.mass x * g x) < -K
    rw [hpull g]
    have hg (i : ι) : g (X i) = F c' (W i) := by
      change M.orbitEnergy mode c.val.1 c.val.2 (returnMacroLetterWord (X i)) -
          uniformMeanEnergy (M.energy mode) * (returnMacroLetterWord (X i)).length =
        M.orbitEnergy mode c.val.1 c.val.2 ((W i).map Subtype.val).flatten -
          uniformMeanEnergy (M.energy mode) * ((W i).map Subtype.val).flatten.length
      rw [hXword i]
    calc
      _ = ∑ i, ω i * F c' (W i) := Finset.sum_congr rfl
        (fun i _ => congrArg (ω i * ·) (hg i))
      _ < -K := hdef c'
  obtain ⟨δ, ρ, hδ, hρ, hμ⟩ := plantingFullRate_negative M hM mode hb hv hp
    R S hRS K hK a ha (fun c n => (hbase c n).2) hplant
  let η := min (ρ / 2) (1 / 2)
  have hη0 : 0 < η := lt_min (div_pos hρ (by norm_num)) (by norm_num)
  have hηρ : η < ρ := (min_le_left _ _).trans_lt (half_lt_self hρ)
  have hη1 : η < 1 := (min_le_right _ _).trans_lt (by norm_num)
  let μ := (baseReturnMacroLaw hb hv.1 p).mix R hη0.le hη1.le
  obtain ⟨θ, hθ, htyp⟩ := hμ η hη0 hηρ hη1
  have hθ' : θ - uniformMeanEnergy A * μ.meanLength ≤ -(δ * η) := by
    simpa only [neg_mul] using hθ
  obtain ⟨_, hdeficit⟩ := exists_planting_deficit A μ θ (δ * η) (mul_pos hδ hη0) hθ' htyp
  obtain ⟨n, _, hn, T, hmass, hgood⟩ := hdeficit 0
  have hT : T.Nonempty := by
    by_contra hnT
    have he : T = ∅ := Finset.not_nonempty_iff_eq_empty.mp hnT
    rw [he, Finset.sum_empty] at hmass
    linarith only [hmass]
  obtain ⟨Y, hY⟩ := hT
  let w := ((List.ofFn Y).map returnMacroLetterWord).flatten
  have hgoodY : A w ≤ uniformMeanEnergy A * w.length - (δ * η / 2) * (n : ℝ) :=
    (hgood Y hY).2
  have hgap : 0 < (δ * η / 2) * (n : ℝ) :=
    mul_pos (div_pos (mul_pos hδ hη0) (by norm_num)) (Nat.cast_pos.mpr hn)
  exact (not_lt_of_ge (hword w)) (hgoodY.trans_lt (sub_lt_self _ hgap))

/-- The intrinsic word bound yields one probability vector on the exact
active return classes whose centered orbit energy is nonnegative on
every concatenation of first returns. -/
theorem exists_activeSimplex_of_wordBound {b d : ℕ} (M : WeightedEdges b d)
    (mode : EnergyAggregation) (hb : 2 ≤ b) (hM : M.Complete)
    {v : List (Fin b)} (hv : M.ReturnMarker v)
    (hword : ∀ w : List (Fin b), uniformMeanEnergy (M.energy mode) * w.length ≤ M.energy mode w) :
    ∃ τ : ↥(Finset.univ.filter (M.ActiveOrbit mode v)) → ℝ,
      (∀ c, 0 ≤ τ c) ∧ (∑ c, τ c) = 1 ∧
      ∀ Y : List (ReturnLetter v),
        let w := (Y.map Subtype.val).flatten
        0 ≤ ∑ c, τ c * (M.orbitEnergy mode c.val.1 c.val.2 w -
          uniformMeanEnergy (M.energy mode) * (w.length : ℝ)) := by
  classical
  let I := ↥(Finset.univ.filter (M.ActiveOrbit mode v))
  obtain ⟨a, _, _, hzero, _, hactive, _⟩ := baseOrbitRates M mode hb hM hv
  obtain ⟨c, hc⟩ := hzero
  let : Nonempty I := ⟨⟨c.val, Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, (hactive c).2 hc⟩⟩⟩
  let Ω := {Y : List (ReturnLetter v) // Y ≠ []}
  let : Nonempty Ω := ⟨⟨[returnMarkerLetter v], List.cons_ne_nil _ _⟩⟩
  let F (Y : List (ReturnLetter v)) (c : I) :=
    let w := (Y.map Subtype.val).flatten
    M.orbitEnergy mode c.val.1 c.val.2 w -
      uniformMeanEnergy (M.energy mode) * (w.length : ℝ)
  rcases channelSimplex_alternative (I := I) (Ω := Ω) (fun Y : Ω => F Y.val) with hpos | hneg
  · obtain ⟨τ, hτ, hsum, hnonneg⟩ := hpos
    refine ⟨τ, hτ, hsum, fun Y => ?_⟩
    change 0 ≤ ∑ c, τ c * F Y c
    by_cases hY : Y = []
    · subst Y
      have hF (c : I) : F [] c = 0 := by simp [F,WeightedEdges.orbitEnergy]
      simp only [hF, mul_zero, Finset.sum_const_zero, le_refl]
    · exact hnonneg ⟨Y, hY⟩
  · obtain ⟨n, weights, Y, hweights, hnorm, hnegative⟩ := hneg
    exact (activeNegativeCombination_contradicts_wordBound M mode hb hM hv hword
      (fun i : Fin n => (Y i).val) (fun i => (Y i).property)
      weights hweights hnorm hnegative).elim

end
end Agafonov.Algthermo.Energy
