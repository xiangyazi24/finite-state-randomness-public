module
public import Agafonov.Algthermo.Energy.ReturnBaseLaw
public import Agafonov.Algthermo.Energy.PlantingDrift
public import Agafonov.Algthermo.Energy.WeightedPlantingExpectation
@[expose] public section

/-!
# Strictly negative whole-word rate after planting

The finite-support planting step of the negative-temperature proof in
§4 of *Partition functions of finite-state energies and loss of normality*
charges the cut defect once per uninterrupted streak of base blocks.
-/

namespace Agafonov.Algthermo.Energy

open Algthermo Filter Topology
open scoped BigOperators Classical

/-- A probability vector on finite support gives a countable law with
finite length moments. -/
noncomputable def supportedPlantingLaw {Ω : Type*} {ℓ : Ω → ℝ}
    (S : Finset Ω) (r : Ω → ℝ) (hr : ∀ x, 0 ≤ r x) (hS : ∀ x ∉ S, r x = 0)
    (hnorm : ∑ x ∈ S, r x = 1) : PlantingLaw Ω ℓ where
  mass := r
  nonneg := hr
  total := hnorm ▸ hasSum_sum_of_ne_finset_zero hS
  moment_summable := (hasSum_sum_of_ne_finset_zero (s := S)
    (f := fun x => r x * ℓ x) (fun x hx => by rw [hS x hx, zero_mul])).summable

/-- Perturbing a law with finite second moment by finite support
preserves its finite second moment. -/
theorem plantingMix_length_sq_summable {Ω : Type*} {ℓ : Ω → ℝ}
    (Q R : PlantingLaw Ω ℓ) {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    (S : Finset Ω) (hS : ∀ x ∉ S, R.mass x = 0)
    (h2 : Summable (fun x => Q.mass x * (ℓ x)^2)) :
    Summable (fun x => (Q.mix R hη0 hη1).mass x * (ℓ x)^2) := by
  have hR : Summable (fun x => R.mass x * (ℓ x)^2) :=
    (hasSum_sum_of_ne_finset_zero (s := S)
      (f := fun x => R.mass x * (ℓ x)^2) (fun x hx => by rw [hS x hx, zero_mul])).summable
  apply ((h2.mul_left (1-η)).add (hR.mul_left η)).congr
  intro x
  dsimp [PlantingLaw.mix]
  ring

/-- Centered orbit energy is subadditive on grouped return words, and
has the linear bound needed by the countable evaluator. -/
theorem groupedCenteredOrbitEnergy_spec {b d p : ℕ} (M : WeightedEdges b d)
    (hM : M.Complete) (mode : EnergyAggregation) {v : List (Fin b)}
    (hv : M.ReturnMarker v) (c : ↥(returnClasses M v)) (m : ℝ) :
    let f := fun w : List (Fin b) => M.orbitEnergy mode c.val.1 c.val.2 w - m * w.length
    let F := fun X : List (Fin p → ReturnLetter v) => f ((X.map returnMacroLetterWord).flatten)
    PlantingLengthBound returnMacroLength F ∧ F [] = 0 ∧
      ∀ X Y, F (X ++ Y) ≤ F X + F Y := by
  let f := fun w : List (Fin b) => M.orbitEnergy mode c.val.1 c.val.2 w - m * w.length
  let F := fun X : List (Fin p → ReturnLetter v) => f ((X.map returnMacroLetterWord).flatten)
  obtain ⟨hJ,C,hC⟩ := (Finset.mem_filter.mp c.property).2
  let C' : ↥(M.columnClusters c.val.1 v) := ⟨C,hC.1⟩
  have hO : c.val.2 = M.returnOrbit c.val.1 v C'.val := hC.2
  let pack (x : Fin p → ReturnLetter v) := (List.ofFn x).map Subtype.val
  have hpack (x : Fin p → ReturnLetter v) (y) (hy : y ∈ pack x) : FirstReturnWord v y := by
    obtain ⟨z,_,rfl⟩ := List.mem_map.mp hy
    exact z.property
  have hword (X : List (Fin p → ReturnLetter v)) :
      (X.map pack).flatten.flatten = (X.map returnMacroLetterWord).flatten := by
    induction X with
    | nil => rfl
    | cons x X ih =>
      simp only [List.map_cons, List.flatten_cons, List.flatten_append, ih, pack,
        returnMacroLetterWord]
  refine ⟨?_, ?_, ?_⟩
  · change PlantingLengthBound (fun x => ((pack x).flatten.length : ℝ))
      (fun X => M.orbitEnergy mode c.val.1 c.val.2 ((X.map returnMacroLetterWord).flatten) -
        m * ((X.map returnMacroLetterWord).flatten.length : ℝ))
    rw [hO]
    simpa only [hword] using
      centeredGroupedReturnOrbitEnergy_plantingLengthBound M hM mode hJ hv C' m pack hpack
  · simp [WeightedEdges.orbitEnergy]
  · obtain ⟨K,_,hcut⟩ := exists_returnOrbitEnergy_cut M mode hJ hv
    intro X Y
    have hret (X : List (Fin p → ReturnLetter v)) (y) (hy : y ∈ (X.map pack).flatten) :
        FirstReturnWord v y := by
      obtain ⟨W,hW,hyW⟩ := List.mem_flatten.mp hy
      obtain ⟨x,_,rfl⟩ := List.mem_map.mp hW
      exact hpack x y hyW
    have h := (hcut C' (X.map pack).flatten (Y.map pack).flatten (hret X) (hret Y)).1
    rw [List.flatten_append, hword X, hword Y] at h
    simp only [hO, List.map_append, List.flatten_append, List.length_append, Nat.cast_add]
    linarith only [h]

/-- The selected planting distribution gives a linear negative margin
for the maximal full-word rate, uniformly for sufficiently small
positive planting probability. -/
theorem plantingFullRate_negative {b d p : ℕ} (M : WeightedEdges b d)
    (hM : M.Complete) (mode : EnergyAggregation) (hb : 2 ≤ b)
    {v : List (Fin b)} (hv : M.ReturnMarker v) (hp : 0 < p)
    (R : PlantingLaw (Fin p → ReturnLetter v) returnMacroLength)
    (S : Finset (Fin p → ReturnLetter v)) (hS : ∀ x ∉ S, R.mass x = 0)
    (K : ℝ) (hK : 0 ≤ K) (a : ↥(returnClasses M v) → ℝ)
    (ha : ∀ c, a c ≤ 0)
    (hbase : ∀ c (n : ℕ), returnExpectation v n
      (fun w => M.orbitEnergy mode c.val.1 c.val.2 w -
        uniformMeanEnergy (M.energy mode) * w.length) ≤ (n : ℝ) * a c + K)
    (hplant : ∀ c, a c = 0 → (∑' x, R.mass x *
      (M.orbitEnergy mode c.val.1 c.val.2 (returnMacroLetterWord x) -
        uniformMeanEnergy (M.energy mode) * (returnMacroLetterWord x).length)) < -K) :
    ∃ δ ρ : ℝ, 0 < δ ∧ 0 < ρ ∧ ∀ η (hη0 : 0 < η), η < ρ → ∀ hη1 : η < 1,
      let μ := (baseReturnMacroLaw hb hv.1 p).mix R hη0.le hη1.le
      ∃ θ : ℝ, θ - uniformMeanEnergy (M.energy mode) * μ.meanLength ≤ -δ*η ∧
        ∀ ε > (0 : ℝ), ∃ L k : ℕ, 0 < L ∧ 0 < k ∧ ∀ᶠ n : ℕ in atTop,
          ∃ T : Finset (Fin (L*(n*k+1)) → Fin p → ReturnLetter v),
            (1/2 : ℝ) < ∑ X ∈ T, plantingTupleWeight μ X ∧
            ∀ X ∈ T, let w := ((List.ofFn X).map returnMacroLetterWord).flatten
              |(w.length : ℝ) - (L*(n*k+1) : ℕ) * μ.meanLength| ≤ ε * (L*(n*k+1) : ℕ) ∧
              |M.energy mode w - (L*(n*k+1) : ℕ) * θ| ≤ ε * (L*(n*k+1) : ℕ) := by
  classical
  let I := ↥(returnClasses M v)
  obtain ⟨c0,hc0⟩ := returnClasses_nonempty M (by omega) hM v
  let : Nonempty I := ⟨⟨c0,hc0⟩⟩
  let Q := baseReturnMacroLaw hb hv.1 p
  let m := uniformMeanEnergy (M.energy mode)
  let f (c : I) (w : List (Fin b)) := M.orbitEnergy mode c.val.1 c.val.2 w - m * w.length
  let F (c : I) (X : List (Fin p → ReturnLetter v)) := f c ((X.map returnMacroLetterWord).flatten)
  let z (c : I) := ∑' x, R.mass x * F c [x]
  have hneg (c : I) : (p : ℝ) * a c ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (ha c)
  obtain ⟨δ,hδ,hnear⟩ := eventual_plantingDrift_negative (fun c => (p : ℝ)*a c)
    (fun c => K+z c) hneg (by
      intro c hc
      have hc' := (mul_eq_zero.mp hc).resolve_left (Nat.cast_ne_zero.mpr hp.ne')
      have h := hplant c hc'
      have hz : z c < -K := by
        simpa only [z,F,f,List.map_cons,List.map_nil,List.flatten_cons,List.flatten_nil,
          List.append_nil] using h
      linarith only [hz])
  obtain ⟨ρ,hρ,hη⟩ := Metric.eventually_nhds_iff.mp hnear
  refine ⟨δ,ρ,hδ,hρ,fun η hη0 hηρ hη1 => ?_⟩
  let μ := Q.mix R hη0.le hη1.le
  have hmargin := hη (y := η) (by simpa only [Real.dist_eq, sub_zero, abs_of_pos hη0] using hηρ) hη0.le
  have hfull (x) : 0 < μ.mass x := by
    change 0 < (1-η)*Q.mass x+η*R.mass x
    exact add_pos_of_pos_of_nonneg
      (mul_pos (sub_pos.mpr hη1) (baseReturnMacroLaw_pos hb hv.1 x))
      (mul_nonneg hη0.le (R.nonneg x))
  have h2 := plantingMix_length_sq_summable Q R hη0.le hη1.le S hS
    (baseReturnMacroLaw_length_sq_summable hb hv.1)
  obtain ⟨θ,best,_,hθ,htyp⟩ := returnFullRates M mode (by omega) hM hv hp μ hfull h2
  have hF (c : I) : PlantingLengthBound returnMacroLength (F c) :=
    (groupedCenteredOrbitEnergy_spec M hM mode hv c m).1
  have hflat (c : I) : PlantingLengthBound (fun x : ReturnLetter v => (x.val.length : ℝ))
      (fun Y => f c (Y.map Subtype.val).flatten) := by
    obtain ⟨hJ,C,hC,he⟩ := (Finset.mem_filter.mp c.property).2
    simpa only [f,he] using
      centeredReturnOrbitEnergy_plantingLengthBound M hM mode hJ hv ⟨C,hC⟩ m
  have hbound (c : I) (n : ℕ) :
      plantingWeightedExpect (List.replicate n μ) (F c) ≤ K + (n : ℝ)*(-δ*η) := by
    have hspec := (groupedCenteredOrbitEnergy_spec (p := p) M hM mode hv c m).2
    have h := plantingWeightedExpect_le Q R hη0.le hη1.le (F c) (hF c) hspec.2 hK hspec.1
      (a := (p : ℝ)*a c) (z := z c) (fun k _ => by
        change plantingWeightedExpect (List.replicate k (baseReturnMacroLaw hb hv.1 p))
          (fun X => f c ((X.map returnMacroLetterWord).flatten)) ≤ _
        rw [baseReturnMacro_expect_eq hb hv.1 k (f c) (hflat c)]
        have h := hbase c (k*p)
        change returnExpectation v (k*p) (f c) ≤ ((k*p : ℕ) : ℝ) * a c + K at h
        rw [Nat.cast_mul] at h
        linarith only [h]) le_rfl n
    have hs := mul_le_mul_of_nonneg_left (hmargin c) (Nat.cast_nonneg n)
    linarith only [h, hs]
  have hlim : Tendsto (fun n : ℕ => plantingWeightedExpect (List.replicate n μ) (F best) / n)
      atTop (𝓝 (θ best - m*μ.meanLength)) := by
    have hlen (X : List (Fin p → ReturnLetter v)) :
        (((X.map returnMacroLetterWord).flatten.length : ℕ) : ℝ) = (X.map returnMacroLength).sum := by
      simp only [List.length_flatten, Nat.cast_list_sum, List.map_map]
      rfl
    have hlenB : PlantingLengthBound returnMacroLength
        (fun X : List (Fin p → ReturnLetter v) => ((X.map returnMacroLetterWord).flatten.length : ℝ)) := by
      refine ⟨0,1,fun X => ?_⟩
      change |((X.map returnMacroLetterWord).flatten.length : ℝ)| ≤
        0 + 1 * (X.map returnMacroLength).sum
      have h0 : (0 : ℝ) ≤ ((X.map returnMacroLetterWord).flatten.length : ℝ) := Nat.cast_nonneg _
      rw [abs_of_nonneg h0, hlen, one_mul, zero_add]
    have hOrb : PlantingLengthBound returnMacroLength
        (returnClassGroupedOrbitEnergy (p := p) M mode best) := by
      have he : returnClassGroupedOrbitEnergy (p := p) M mode best =
          fun X => M.orbitEnergy mode best.val.1 best.val.2 ((X.map returnMacroLetterWord).flatten) := by
        funext X
        unfold returnClassGroupedOrbitEnergy
        rw [returnMacroConcat_eq]
      rw [he]
      simpa only [zero_mul,sub_zero] using
        (groupedCenteredOrbitEnergy_spec (p := p) M hM mode hv best 0).1
    have hEq : F best = fun X => returnClassGroupedOrbitEnergy M mode best X -
        m * ((X.map returnMacroLetterWord).flatten.length : ℝ) := by
      funext X
      simp only [F,f,returnClassGroupedOrbitEnergy,returnMacroConcat_eq]
    have hscaledB : PlantingLengthBound returnMacroLength
        (fun X : List (Fin p → ReturnLetter v) =>
          m * ((X.map returnMacroLetterWord).flatten.length : ℝ)) := by
      obtain ⟨C,D,h⟩ := hlenB
      refine ⟨|m| * C, |m| * D, fun X => ?_⟩
      change |m * ((X.map returnMacroLetterWord).flatten.length : ℝ)| ≤
        |m| * C + (|m| * D) * (X.map returnMacroLength).sum
      rw [abs_mul,mul_assoc,← mul_add]
      exact mul_le_mul_of_nonneg_left (h X) (abs_nonneg _)
    have hlenExpect (n : ℕ) : plantingWeightedExpect (List.replicate n μ)
        (fun X : List (Fin p → ReturnLetter v) => ((X.map returnMacroLetterWord).flatten.length : ℝ)) =
        (n : ℝ) * μ.meanLength := by
      have he : (fun X : List (Fin p → ReturnLetter v) =>
          ((X.map returnMacroLetterWord).flatten.length : ℝ)) =
          (fun X => (X.map returnMacroLength).sum) := funext hlen
      exact (congrArg (plantingWeightedExpect (List.replicate n μ)) he).trans
        (plantingWeightedExpect_sum_length μ (fun _ => Nat.cast_nonneg _) n)
    have hscaledExpect (n : ℕ) : plantingWeightedExpect (List.replicate n μ)
        (fun X : List (Fin p → ReturnLetter v) => m * ((X.map returnMacroLetterWord).flatten.length : ℝ)) =
        m * ((n : ℝ) * μ.meanLength) :=
      (plantingWeightedExpect_const_mul (List.replicate n μ)
        (fun X => ((X.map returnMacroLetterWord).flatten.length : ℝ)) m).trans
        (congrArg (m * ·) (hlenExpect n))
    have hcenter (n : ℕ) : plantingWeightedExpect (List.replicate n μ) (F best) =
        plantingWeightedExpect (List.replicate n μ) (returnClassGroupedOrbitEnergy M mode best) -
          m * ((n : ℝ) * μ.meanLength) := by
      rw [hEq, plantingWeightedExpect_sub _ _ _ hOrb hscaledB, hscaledExpect n]
    refine Filter.Tendsto.congr' ?_ ((hθ best).sub (tendsto_const_nhds (x := m*μ.meanLength)))
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    change plantingWeightedExpect (List.replicate n μ) (returnClassGroupedOrbitEnergy M mode best) / (n : ℝ) -
        m * μ.meanLength = plantingWeightedExpect (List.replicate n μ) (F best) / (n : ℝ)
    rw [hcenter n, sub_div]
    have hcancel : m * ((n : ℝ) * μ.meanLength) / (n : ℝ) = m * μ.meanLength := by
      calc
        _ = (m * μ.meanLength * (n : ℝ)) / (n : ℝ) := by ring
        _ = _ := mul_div_cancel_right₀ _ hn'
    rw [hcancel]
  have hconst : Tendsto (fun n : ℕ => K/n+(-δ*η)) atTop (𝓝 (-δ*η)) := by
    have h := (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul K
    simpa only [Function.comp_apply, div_eq_mul_inv, mul_zero,zero_add] using
      h.add (tendsto_const_nhds (x := -δ*η))
  have hevent : ∀ᶠ n : ℕ in atTop,
      plantingWeightedExpect (List.replicate n μ) (F best) / (n : ℝ) ≤
        K / (n : ℝ) + (-δ * η) := by
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    calc
      _ ≤ (K + (n : ℝ) * (-δ * η)) / (n : ℝ) := div_le_div_of_nonneg_right (hbound best n) hn'.le
      _ = _ := by rw [add_div, mul_comm (n : ℝ) (-δ * η), mul_div_cancel_right₀ _ hn'.ne']
  have hθbound := le_of_tendsto_of_tendsto hlim hconst hevent
  refine ⟨θ best,hθbound,fun ε hε => ?_⟩
  obtain ⟨L,k,hL,hk,h⟩ := htyp ε hε
  refine ⟨L,k,hL,hk,?_⟩
  simpa only [show (1:ℝ)-1/2=1/2 by norm_num] using h (1/2) (by norm_num)


end Agafonov.Algthermo.Energy
