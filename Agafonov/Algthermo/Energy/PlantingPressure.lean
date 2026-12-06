module
public import Agafonov.Algthermo.Energy.PlantingDeficits
public import Agafonov.Algthermo.Energy.PlantingDensity
public import Agafonov.Algthermo.Energy.DeficitFamilyRates
public import Agafonov.Algthermo.Energy.CommonMarker
public import Agafonov.Algthermo.AutomatonDimensionJump
public import Agafonov.Algthermo.TropicalPressureEnvelope
@[expose] public section

/-!
# The negative-temperature word bound

Theorem C of *Partition functions of finite-state energies and loss of
normality* follows by planting one fixed deficit in the iid return law.
Its energy gain is linear in the planting probability. The cost of
changing the law is quadratic.
-/

namespace Agafonov.Algthermo.Energy

open Algthermo Filter Topology
open scoped BigOperators Classical

private theorem exists_small_densityCost (D c ρ : ℝ) (hD : 0 ≤ D)
    (hc : 0 < c) (hρ : 0 < ρ) :
    ∃ η : ℝ, 0 < η ∧ η < 1 ∧ η < ρ ∧ 1+D*η^2 < (2 : ℝ)^(c*η) := by
  let a := Real.log 2 * c
  have ha : 0 < a := mul_pos (Real.log_pos (by norm_num)) hc
  let c₀ := min (1/2) (ρ/2)
  let η := min c₀ (a / (2*(D+1)))
  have hη : 0 < η := lt_min (lt_min (by norm_num) (by positivity)) (div_pos ha (by positivity))
  have hηa : η * (2*(D+1)) ≤ a :=
    (le_div_iff₀ (show 0 < 2*(D+1) by positivity)).1 (min_le_right c₀ _)
  have hc₀ : η ≤ c₀ := min_le_left _ _
  have hsmall : D*η < a := by
    have h := mul_lt_mul_of_pos_left (show D < 2*(D+1) by linarith only [hD]) hη
    rw [mul_comm D]
    exact h.trans_le hηa
  refine ⟨η,hη,(hc₀.trans (min_le_left _ _)).trans_lt (by norm_num),
    (hc₀.trans (min_le_right _ _)).trans_lt (by linarith only [hρ]),?_⟩
  calc
    _ = 1 + (D*η)*η := by ring
    _ < 1 + a*η := add_lt_add_right (mul_lt_mul_of_pos_right hsmall hη) _
    _ ≤ Real.exp (a*η) := by simpa only [add_comm] using Real.add_one_le_exp (a*η)
    _ = _ := by
      rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2)]
      dsimp [a]
      congr 1
      ring

/-- A negative normal temperature enforces the intrinsic lower bound for
each word, in either aggregation mode. -/
theorem negativeNormal_wordBound {b d : ℕ} (hb : 2 ≤ b)
    (M : WeightedEdges b d) (hM : M.Complete) (mode : EnergyAggregation)
    (β : ℝ) (hβ : β < 0) (hβN : β ∈ normalTemperatures (M.energy mode)) :
    ∀ w : List (Fin b), uniformMeanEnergy (M.energy mode)*w.length ≤ M.energy mode w := by
  classical
  let A := M.energy mode
  let m := uniformMeanEnergy A
  have hA : IsWordEnergy A := by
    cases mode with
    | matrixProduct => exact matrixWordEnergy M hM
    | tropical => exact M.tropical_isWordEnergy hM
  obtain ⟨v,hv⟩ := exists_commonReturnMarker (by omega) M
  obtain ⟨a,K,hK,_,ha,_,hbase⟩ := baseOrbitRates M mode hb hM hv
  intro w
  by_contra! hbad
  obtain ⟨Y,hY,hret,hdef⟩ := exists_returnConcatenation_deficit A hA hv.1 w hbad K
  let p := Y.length
  have hp : 0 < p := List.length_pos_iff.mpr hY
  let W (i : Fin p) : ReturnLetter v := ⟨Y.get i, hret _ (List.get_mem _ _)⟩
  have hmacro (X : Fin p → ReturnLetter v) : returnMacroLetterWord X =
      (List.ofFn fun j => (X j).val).flatten :=
    congrArg List.flatten (List.ofFn_comp' X Subtype.val).symm
  have hW : returnMacroLetterWord W = Y.flatten := by
    rw [hmacro W]
    change (List.ofFn Y.get).flatten = _
    rw [List.ofFn_get]
  let S : Finset (Fin p → ReturnLetter v) := {W}
  let r (X : Fin p → ReturnLetter v) : ℝ := if X = W then 1 else 0
  have hr (X) : 0 ≤ r X := by dsimp only [r]; split_ifs <;> norm_num
  have hS (X) (hx : X ∉ S) : r X = 0 := ite_eq_right (fun h => hx (Finset.mem_singleton.mpr h))
  let R : PlantingLaw (Fin p → ReturnLetter v) returnMacroLength :=
    supportedPlantingLaw S r hr hS (by simp [S,r])
  have hRS (X : Fin p → ReturnLetter v) (hx : X ∉ S) : R.mass X = 0 := hS X hx
  have hRW : R.mass W = 1 := ite_eq_left rfl
  let Q := baseReturnMacroLaw hb hv.1 p
  have hQ : ∀ X : Fin p → ReturnLetter v, 0 < Q.mass X := baseReturnMacroLaw_pos hb hv.1
  obtain ⟨D,hD,hcenter,hsecond⟩ := exists_plantingDensity_secondMoment Q R hQ S hRS
  have hplant (c : ↥(returnClasses M v)) (_hc : a c = 0) :
      (∑' X, R.mass X * (M.orbitEnergy mode c.val.1 c.val.2 (returnMacroLetterWord X) -
        m*(returnMacroLetterWord X).length)) < -K := by
    let f (X : Fin p → ReturnLetter v) := R.mass X *
      (M.orbitEnergy mode c.val.1 c.val.2 (returnMacroLetterWord X) -
        m*(returnMacroLetterWord X).length)
    change (∑' X, f X) < -K
    have hh : (∑' X, f X) = f W := by
      apply tsum_eq_single W
      intro X hX
      have hx : X ∉ S := fun hs => hX (Finset.mem_singleton.mp hs)
      dsimp only [f]
      rw [hRS X hx, zero_mul]
    rw [hh]
    dsimp only [f]
    rw [hRW, one_mul, hW]
    obtain ⟨hJ,C,hC,heq⟩ := (Finset.mem_filter.mp c.property).2
    let C' : ↥(M.columnClusters c.val.1 v) := ⟨C,hC⟩
    have hle := orbitEnergy_le_energy M mode c.val.1 c.val.2
      ⟨C,by rw [heq]; exact returnOrbit_self_mem M hJ hv C'⟩ Y.flatten
      (fun E hE => returnOrbit_permitted_run M hJ hv C' Y hret
        (by simpa only [heq] using hE))
    linarith only [hle,hdef]
  obtain ⟨δ,ρ,hδ,hρ,hplanting⟩ := plantingFullRate_negative M hM mode hb hv hp
    R S hRS K hK a ha (fun c n => (hbase c n).2) hplant
  let c := -β*δ/2
  have hc : 0 < c := div_pos (mul_pos (neg_pos.mpr hβ) hδ) (by norm_num)
  obtain ⟨η,hη0,hη1,hηρ,hgain⟩ := exists_small_densityCost D c ρ hD hc hρ
  let μ := Q.mix R hη0.le hη1.le
  obtain ⟨θ,hθ,hθtyp⟩ := hplanting η hη0 hηρ hη1
  have hθ' : θ - uniformMeanEnergy A * μ.meanLength ≤ -(δ*η) := by
    simpa only [neg_mul] using hθ
  obtain ⟨B,hB⟩ := exists_planting_deficit A μ θ (δ*η) (mul_pos hδ hη0) hθ' hθtyp
  let q := 1+η^2*D
  have hq : 0 < q := by dsimp [q]; positivity
  let Z := δ*η/2
  have hrate : (2 : ℝ)^(β*Z)*q < 1 := by
    have hg : q < (2 : ℝ)^(-β*Z) := by
      have he : c*η = -β*Z := by dsimp [c,Z]; ring
      rw [← he]
      simpa only [q,mul_comm (η^2)] using hgain
    calc
      _ < (2 : ℝ)^(β*Z)*(2 : ℝ)^(-β*Z) :=
        mul_lt_mul_of_pos_left hg (Real.rpow_pos_of_pos (by norm_num) _)
      _ = 1 := by
        rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
          show β * Z + -β * Z = 0 by ring, Real.rpow_zero]
  apply (not_negativeNormal_of_returnDeficitFamilies hb A hA β hβ hv.1 B Z q (1/4) hq
    (by norm_num) hrate ?_) hβN
  intro N
  obtain ⟨n,hn,_,T,hT,hgood⟩ := hB N
  let e : (Fin n → Fin p → ReturnLetter v) ≃ (Fin (n*p) → ReturnLetter v) :=
    returnTupleUngrouping n p
  have hword (X : Fin n → Fin p → ReturnLetter v) :
      (List.ofFn fun i => (e X i).val).flatten = ((List.ofFn X).map returnMacroLetterWord).flatten := by
    change (List.ofFn fun i => (returnTupleUngrouping n p X i).val).flatten = _
    have he : (fun i : Fin n => (List.ofFn fun j : Fin p => (X i j).val).flatten) =
        (fun i : Fin n => returnMacroLetterWord (X i)) := funext (fun i => (hmacro (X i)).symm)
    calc
      _ = (List.ofFn fun i : Fin n => (List.ofFn fun j : Fin p => (X i j).val).flatten).flatten :=
        returnTupleUngrouping_word X
      _ = (List.ofFn fun i => returnMacroLetterWord (X i)).flatten :=
        congrArg (fun g : Fin n → List (Fin b) => (List.ofFn g).flatten) he
      _ = _ := congrArg List.flatten (List.ofFn_comp' X returnMacroLetterWord)
  refine ⟨n,hn,n*p,T.map e.toEmbedding,?_,?_,?_⟩
  · intro Y hY
    obtain ⟨X,hX,rfl⟩ := Finset.mem_map.mp hY
    change (List.ofFn fun i => (e X i).val).flatten.length ≤ B*n
    rw [hword X]
    exact (hgood X hX).1
  · intro Y hY
    obtain ⟨X,hX,rfl⟩ := Finset.mem_map.mp hY
    change A (List.ofFn fun i => (e X i).val).flatten ≤
      uniformMeanEnergy A * (List.ofFn fun i => (e X i).val).flatten.length - Z * (n : ℝ)
    rw [hword X]
    exact (hgood X hX).2
  · have hsum : (∑ Y ∈ T.map e.toEmbedding,
        ((b : ℝ) ^ (List.ofFn fun i => (Y i).val).flatten.length)⁻¹) =
        ∑ X ∈ T, plantingTupleWeight Q X := by
      rw [Finset.sum_map]
      apply Finset.sum_congr rfl
      intro X _
      change ((b : ℝ) ^ (List.ofFn fun i => (returnTupleUngrouping n p X i).val).flatten.length)⁻¹ =
        plantingTupleWeight (baseReturnMacroLaw hb hv.1 p) X
      exact ((baseReturnMacro_tupleWeight_eq hb hv.1 X).trans
        (firstReturnWeight_prod_eq (returnTupleUngrouping n p X))).symm
    rw [hsum]
    apply (div_le_iff₀ (pow_pos hq n)).2
    have h := plantingEvent_sq_le Q R hQ hη0.le hη1.le hcenter hsecond T
    have hmass : (1/4 : ℝ) ≤ (∑ X ∈ T, plantingTupleWeight μ X)^2 := by
      nlinarith only [hT,sq_nonneg ((∑ X ∈ T, plantingTupleWeight μ X)-(1/2 : ℝ))]
    exact hmass.trans h


end Agafonov.Algthermo.Energy
