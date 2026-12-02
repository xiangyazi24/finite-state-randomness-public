-- Agafonov/Algthermo/TropicalComponentGibbs.lean
-- Agafonov/Algthermo/TropicalComponentGibbs.lean
import Agafonov.Algthermo.TropicalComponentPressure
import Agafonov.Algthermo.TropicalGibbsLaws
import Mathlib.Topology.MetricSpace.Basic

/-!
# Gibbs laws and pressure comparison for tropical components

Pressure normalization turns the finite partition bounds into a
uniformly bounded family of partition sums. The two-sided cylinder
construction then supplies an actual stationary Gibbs law. Internal
runs embed into the full automaton without changing their weights.
-/

namespace Agafonov.Algthermo

open Filter Topology
open scoped BigOperators Classical

noncomputable section

namespace WeightedEdges

/-- Connected cyclic tropical components possess stationary
two-sided Gibbs cylinder laws at every positive temperature. -/
theorem tropicalComponent_gibbs {b d : ℕ} (M : WeightedEdges b d)
    (hd : 0<d)
    (hconn : ∀ p q : Fin d, ∃ (w : List (Fin b))
      (z : Fin (w.length+1) → Fin d), M.Legal w z ∧
        z 0=p ∧ z (Fin.last w.length)=q)
    (hout : ∀ p : Fin d, ∃ (a : Fin b) (q : Fin d),
      (M.weight p a q).isSome = true)
    (β : ℝ) (hβ : 0<β) :
    ∃ μ : BlockFamily (Fin b),∃ a B : ℝ,0<a ∧ 0<B ∧
      ∀ n (w : Fin n → Fin b),
        a*(2 : ℝ)^(-((n : ℝ)*M.tropicalComponentPressure β))*
          (M.tropicalWordMass (List.ofFn w))^β≤μ.law n w ∧
        μ.law n w≤B*(2 : ℝ)^(-((n : ℝ)*M.tropicalComponentPressure β))*
          (M.tropicalWordMass (List.ofFn w))^β := by
  let p := M.tropicalComponentPressure β
  let f : List (Fin b) → ℝ := fun w => (M.tropicalWordMass w)^β
  let ψ : List (Fin b) → ℝ := fun w => (2 : ℝ)^(-((w.length : ℝ)*p))*f w
  have hf (w : List (Fin b)) : 0≤f w :=
    Real.rpow_nonneg (M.tropicalWordMass_nonneg w) _
  have hψ (w : List (Fin b)) : 0≤ψ w :=
    mul_nonneg (Real.rpow_nonneg (by norm_num) _) (hf w)
  obtain ⟨_,K,hK,hbounds⟩ := M.tropicalComponent_partitionBounds hd hconn hout β hβ
  have hZ (n : ℕ) : 1≤connectingPartition ψ n ∧ connectingPartition ψ n≤K := by
    have he : connectingPartition ψ n =
        (2 : ℝ)^(-((n : ℝ)*p))*connectingPartition f n := by
      unfold connectingPartition
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro w _
      change (2 : ℝ)^(-(((List.ofFn w).length : ℝ)*p))*f (List.ofFn w)=_
      rw [List.length_ofFn]
    have hcancel : (2 : ℝ)^(-((n : ℝ)*p))*(2 : ℝ)^((n : ℝ)*p)=1 := by
      rw [← Real.rpow_add (by norm_num : (0 : ℝ)<2),neg_add_cancel,Real.rpow_zero]
    have hlo := mul_le_mul_of_nonneg_left (hbounds n).1
      (Real.rpow_nonneg (by norm_num : (0 : ℝ)≤2) (-((n : ℝ)*p)))
    have hhi := mul_le_mul_of_nonneg_left (hbounds n).2
      (Real.rpow_nonneg (by norm_num : (0 : ℝ)≤2) (-((n : ℝ)*p)))
    change (2 : ℝ)^(-((n : ℝ)*p))*(2 : ℝ)^((n : ℝ)*p)≤
      (2 : ℝ)^(-((n : ℝ)*p))*connectingPartition f n at hlo
    change (2 : ℝ)^(-((n : ℝ)*p))*connectingPartition f n≤
      (2 : ℝ)^(-((n : ℝ)*p))*(K*(2 : ℝ)^((n : ℝ)*p)) at hhi
    rw [hcancel] at hlo
    rw [he]
    refine ⟨hlo,hhi.trans_eq ?_⟩
    calc
      _ = K*((2 : ℝ)^(-((n : ℝ)*p))*(2 : ℝ)^((n : ℝ)*p)) := by ring
      _ = K := by rw [hcancel,mul_one]
  have hsub (u v : List (Fin b)) : ψ (u++v)≤ψ u*ψ v := by
    have he : (2 : ℝ)^(-(((u++v).length : ℝ)*p))=
        (2 : ℝ)^(-((u.length : ℝ)*p))*(2 : ℝ)^(-((v.length : ℝ)*p)) := by
      rw [← Real.rpow_add (by norm_num : (0 : ℝ)<2)]
      congr 1
      simp only [List.length_append,Nat.cast_add]
      ring
    change (2 : ℝ)^(-(((u++v).length : ℝ)*p))*f (u++v)≤_
    rw [he]
    calc
      _ ≤ ((2 : ℝ)^(-((u.length : ℝ)*p))*(2 : ℝ)^(-((v.length : ℝ)*p)))*
          (f u*f v) :=
        mul_le_mul_of_nonneg_left (M.tropicalPoweredMass_append_le β hβ.le u v)
          (mul_nonneg (Real.rpow_nonneg (by norm_num) _) (Real.rpow_nonneg (by norm_num) _))
      _ = _ := by unfold ψ; ring
  obtain ⟨L,C,hC,hbridge⟩ := M.tropicalPoweredMass_connecting hconn β hβ
  let D := (2 : ℝ)^(- |p| * (L : ℝ))
  have hD : 0<D := Real.rpow_pos_of_pos (by norm_num) _
  have hbridge' (u v : List (Fin b)) : ∃ t : List (Fin b),t.length≤L ∧
      (C*D)*ψ u*ψ v≤ψ (u++t++v) := by
    obtain ⟨t,ht,h⟩ := hbridge u v
    have hlen : (t.length : ℝ)≤L := by exact_mod_cast ht
    have hpow : D≤(2 : ℝ)^(-((t.length : ℝ)*p)) := by
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      calc
        _ ≤ - |p| * (t.length : ℝ) :=
          mul_le_mul_of_nonpos_left hlen (neg_nonpos.mpr (abs_nonneg p))
        _ = -((t.length : ℝ) * |p|) := by ring
        _ ≤ _ := neg_le_neg (mul_le_mul_of_nonneg_left (le_abs_self p) (Nat.cast_nonneg _))
    let g (w : List (Fin b)) := (2 : ℝ)^(-((w.length : ℝ)*p))
    have hg (w : List (Fin b)) : 0≤g w := Real.rpow_nonneg (by norm_num) _
    have hprod : g u*g v*D≤g (u++t++v) := by
      calc
        _ ≤ g u*g v*g t := mul_le_mul_of_nonneg_left hpow (mul_nonneg (hg u) (hg v))
        _ = _ := by
          unfold g
          rw [← Real.rpow_add (by norm_num : (0 : ℝ)<2),
            ← Real.rpow_add (by norm_num : (0 : ℝ)<2)]
          congr 1
          simp only [List.length_append,Nat.cast_add]
          ring
    refine ⟨t,ht,?_⟩
    calc
      _ = (g u*g v*D)*(C*f u*f v) := by unfold ψ g; ring
      _ ≤ g (u++t++v)*f (u++t++v) :=
        mul_le_mul hprod h (mul_nonneg (mul_nonneg hC.le (hf u)) (hf v)) (hg _)
      _ = _ := rfl
  obtain ⟨aEdge, _, _⟩ := hout ⟨0,hd⟩
  have hb : 0 < b := (Nat.zero_le aEdge.val).trans_lt aEdge.isLt
  obtain ⟨W,hW,hpad⟩ := M.tropicalWordMass_extension_lower hout hb
  let Q : ℝ := W * β + |p|
  let E : ℝ := (2 : ℝ) ^ (-Q * ((2 * L : ℕ) : ℝ))
  have hQ : 0 ≤ Q := add_nonneg (mul_nonneg hW hβ.le) (abs_nonneg p)
  have hE : 0 < E := Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) _
  have hext (u : List (Fin b)) (k : ℕ) (hk : k ≤ 2 * L) :
      ∃ t : List (Fin b), t.length = k ∧ E * ψ u ≤ ψ (u ++ t) := by
    obtain ⟨t,ht,hmass⟩ := hpad u k
    have hbase : 0 ≤ (2 : ℝ) ^ (-W * (k : ℝ)) :=
      Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) _
    have H := Real.rpow_le_rpow
      (mul_nonneg hbase (M.tropicalWordMass_nonneg u)) hmass hβ.le
    rw [Real.mul_rpow hbase (M.tropicalWordMass_nonneg u),
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2) (-W * (k : ℝ)) β] at H
    have hpowered : (2 : ℝ) ^ ((-W * (k : ℝ)) * β) * f u ≤ f (u ++ t) := H
    have hlen : (k : ℝ) ≤ ((2 * L : ℕ) : ℝ) := by exact_mod_cast hk
    have hexp : -Q * ((2 * L : ℕ) : ℝ) ≤
        -((k : ℝ) * p) + (-W * (k : ℝ)) * β := by
      calc
        _ ≤ -Q * (k : ℝ) := mul_le_mul_of_nonpos_left hlen (neg_nonpos.mpr hQ)
        _ = -((k : ℝ) * |p|) + (-W * (k : ℝ)) * β := by
          dsimp [Q]
          ring
        _ ≤ _ := add_le_add
          (neg_le_neg (mul_le_mul_of_nonneg_left (le_abs_self p) (Nat.cast_nonneg k))) le_rfl
    have hfactor : E ≤ (2 : ℝ) ^ (-((k : ℝ) * p)) *
        (2 : ℝ) ^ ((-W * (k : ℝ)) * β) := by
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
    have hnorm : (2 : ℝ) ^ (-(((u ++ t).length : ℝ) * p)) =
        (2 : ℝ) ^ (-((u.length : ℝ) * p)) * (2 : ℝ) ^ (-((k : ℝ) * p)) := by
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      congr 1
      rw [List.length_append, ht, Nat.cast_add]
      ring
    refine ⟨t,ht,?_⟩
    calc
      E * ψ u ≤ ((2 : ℝ) ^ (-((k : ℝ) * p)) *
          (2 : ℝ) ^ ((-W * (k : ℝ)) * β)) * ψ u :=
        mul_le_mul_of_nonneg_right hfactor (hψ u)
      _ = ((2 : ℝ) ^ (-((u.length : ℝ) * p)) *
          (2 : ℝ) ^ (-((k : ℝ) * p))) *
          ((2 : ℝ) ^ ((-W * (k : ℝ)) * β) * f u) := by
        unfold ψ
        ring
      _ ≤ ((2 : ℝ) ^ (-((u.length : ℝ) * p)) *
          (2 : ℝ) ^ (-((k : ℝ) * p))) * f (u ++ t) :=
        mul_le_mul_of_nonneg_left hpowered
          (mul_nonneg (Real.rpow_nonneg (by norm_num) _)
            (Real.rpow_nonneg (by norm_num) _))
      _ = ψ (u ++ t) := by
        unfold ψ
        rw [hnorm]
  obtain ⟨μ,a,B,ha,hB,hG⟩ :=
    tropicalUniformPartition_exists_gibbsLaw ψ hψ hsub K (C*D) E hK
      (mul_pos hC hD) hE hZ L hbridge' hext
  refine ⟨μ,a,B,ha,hB,?_⟩
  intro n w
  have H := hG n w
  change a*((2 : ℝ)^(-(((List.ofFn w).length : ℝ)*p))*f (List.ofFn w))≤μ.law n w ∧
    μ.law n w≤B*((2 : ℝ)^(-(((List.ofFn w).length : ℝ)*p))*f (List.ofFn w)) at H
  simpa only [List.length_ofFn, mul_assoc] using H

/-- The component pressure is continuous at each positive temperature,
including for a proper accepted language. -/
theorem tropicalComponent_continuousAt {b d : ℕ} (M : WeightedEdges b d)
    (hd : 0<d)
    (hconn : ∀ p q : Fin d, ∃ (w : List (Fin b))
      (z : Fin (w.length+1) → Fin d), M.Legal w z ∧
        z 0=p ∧ z (Fin.last w.length)=q)
    (hout : ∀ p : Fin d, ∃ (a : Fin b) (q : Fin d),
      (M.weight p a q).isSome = true)
    (t : ℝ) (ht : 0<t) : ContinuousAt M.tropicalComponentPressure t := by
  obtain ⟨B,hB,hbound⟩ := M.exists_tropicalEdgeBound
  have hlim (s : ℝ) (hs : 0<s) :=
    (M.tropicalComponent_partitionBounds hd hconn hout s hs).1
  rw [Metric.continuousAt_iff]
  intro ε hε
  have hBpos : 0<B+1 := add_pos_of_nonneg_of_pos hB zero_lt_one
  refine ⟨min t (ε/(B+1)),lt_min ht (div_pos hε hBpos),?_⟩
  intro s hs
  rw [Real.dist_eq] at hs ⊢
  have hst : |s-t| < t := hs.trans_le (min_le_left _ _)
  have hspos : 0<s := by
    have H : -t + t < (s-t) + t :=
      add_lt_add_of_lt_of_le (abs_lt.mp hst).1 le_rfl
    rw [neg_add_cancel,sub_add_cancel] at H
    exact H
  have hlo := M.tropicalComponent_temperature_le B hB hbound hd hout t s ht hspos
    (hlim t ht) (hlim s hspos)
  have hhi := M.tropicalComponent_temperature_le B hB hbound hd hout s t hspos ht
    (hlim s hspos) (hlim t ht)
  rw [abs_sub_comm t s] at hlo
  have habs : |M.tropicalComponentPressure s-M.tropicalComponentPressure t| ≤ B * |s-t| := by
    apply abs_le.mpr
    constructor
    · calc
        _ = M.tropicalComponentPressure s + -(M.tropicalComponentPressure s+B * |s-t|) := by ring
        _ ≤ M.tropicalComponentPressure s + -(M.tropicalComponentPressure t) :=
          add_le_add le_rfl (neg_le_neg hlo)
        _ = _ := by ring
    · calc
        _ = M.tropicalComponentPressure s + -(M.tropicalComponentPressure t) := by ring
        _ ≤ (M.tropicalComponentPressure t+B * |s-t|) + -(M.tropicalComponentPressure t) :=
          add_le_add hhi le_rfl
        _ = _ := by ring
  have hsmall := (lt_div_iff₀ hBpos).1 (hs.trans_le (min_le_right _ _))
  calc
    _ ≤ B * |s-t| := habs
    _ ≤ (B+1) * |s-t| := mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right zero_le_one) (abs_nonneg _)
    _ < ε := by rw [mul_comm]; exact hsmall

/-- Embedding all states of an internal automaton preserves its legal
runs and gives domination of its max-product word mass. -/
theorem tropicalWordMass_le_of_embedding {b d e : ℕ}
    (M : WeightedEdges b d) (N : WeightedEdges b e)
    (ι : Fin e ↪ Fin d)
    (h : ∀ p a q,N.weight p a q=M.weight (ι p) a (ι q))
    (w : List (Fin b)) :
    N.tropicalWordMass w≤M.tropicalWordMass w := by
  by_cases hp : 0<N.tropicalWordMass w
  · obtain ⟨q,hq,hval⟩ := N.exists_tropicalWordMass_run w hp
    let r : Fin (w.length+1) → Fin d := fun i => ι (q i)
    have hr : M.Legal w r := by
      intro i
      change (M.weight (ι (q i.castSucc)) (w.get i) (ι (q i.succ))).isSome
      rw [← h]
      exact hq i
    have he : M.tropicalRunWeight w r=N.tropicalRunWeight w q := by
      unfold tropicalRunWeight
      apply Finset.sum_congr rfl
      intro i _
      change (M.weight (ι (q i.castSucc)) (w.get i) (ι (q i.succ))).getD 0=_
      rw [← h]
    rw [hval,← he]
    exact M.tropicalRunMass_le_wordMass w r hr
  · exact (le_of_not_gt hp).trans (M.tropicalWordMass_nonneg w)

/-- Any embedded cyclic component's pressure is no larger than the
full pressure. This is the lower half of the component envelope. -/
theorem tropicalComponent_le_pressure {b d e : ℕ} (hb : 2≤b)
    (M : WeightedEdges b d) (hM : M.Complete) (N : WeightedEdges b e)
    (ι : Fin e ↪ Fin d)
    (h : ∀ p a q,N.weight p a q=M.weight (ι p) a (ι q))
    (he : 0<e)
    (hout : ∀ p : Fin e,∃ (a : Fin b) (q : Fin e),
      (N.weight p a q).isSome=true)
    (β : ℝ) (hβ : 0<β)
    (hlim : Tendsto (massPressureAtLength N.tropicalWordMass β) atTop
      (𝓝 (N.tropicalComponentPressure β))) :
    N.tropicalComponentPressure β≤wordPressure (M.energy .tropical) β := by
  have hpt (n : ℕ) :
      massPressureAtLength N.tropicalWordMass β n≤
        pressureAtLength (M.energy .tropical) β n := by
    have hz : 0<∑ w : Fin n→Fin b,(N.tropicalWordMass (List.ofFn w))^β :=
      N.tropicalPoweredPartition_pos he hout β n
    have hsum : (∑ w : Fin n→Fin b,(N.tropicalWordMass (List.ofFn w))^β)≤
        wordPartition (M.energy .tropical) β n := by
      unfold wordPartition
      apply Finset.sum_le_sum
      intro w _
      calc
        _ ≤ (M.tropicalWordMass (List.ofFn w))^β :=
          Real.rpow_le_rpow (N.tropicalWordMass_nonneg _)
            (tropicalWordMass_le_of_embedding M N ι h _) hβ.le
        _ = _ := by
          rw [M.tropicalWordMass_eq_energy hM,
            ← Real.rpow_mul (by norm_num : (0 : ℝ)≤2),mul_comm]
    unfold massPressureAtLength pressureAtLength logBits
    exact div_le_div_of_nonneg_right
      (div_le_div_of_nonneg_right (Real.log_le_log hz hsum)
        (Real.log_pos (by norm_num : (1 : ℝ)<2)).le) (Nat.cast_nonneg _)
  exact le_of_tendsto_of_tendsto' hlim
    ((energyPressure b hb (M.energy .tropical) (M.tropical_isWordEnergy hM)).1 β) hpt

end WeightedEdges

/-- For an embedded finite collection of connected cyclic tropical
components, the pressure-cover property alone suffices for the
positive endpoint classification. The Gibbs laws and continuity
are supplied by the preceding constructions, not hypotheses. -/
theorem tropicalEndpoint_of_componentCover {b d : ℕ} (hb : 2≤b)
    (M : WeightedEdges b d) (hM : M.Complete)
    {I : Type*} [Fintype I] (e : I → ℕ)
    (N : ∀ i, WeightedEdges b (e i))
    (ι : ∀ i,Fin (e i) ↪ Fin d)
    (hedge : ∀ i p a q,(N i).weight p a q=M.weight (ι i p) a (ι i q))
    (he : ∀ i,0<e i)
    (hconn : ∀ i (p q : Fin (e i)), ∃ (w : List (Fin b))
      (z : Fin (w.length+1) → Fin (e i)), (N i).Legal w z ∧
        z 0=p ∧ z (Fin.last w.length)=q)
    (hout : ∀ i (p : Fin (e i)),∃ (a : Fin b) (q : Fin (e i)),
      ((N i).weight p a q).isSome=true)
    (hcover : ∀ t,0<t → ∃ i,(N i).tropicalComponentPressure t=
      wordPressure (M.energy .tropical) t)
    (c : ℝ) (hc : 0<c) (hgreat : IsGreatest (normalTemperatures (M.energy .tropical)) c) :
    HasDerivWithinAt (wordPressure (M.energy .tropical)) (uniformMeanEnergy (M.energy .tropical))
      (Set.Iic c) c ∧
      (∃ r : ℝ,uniformMeanEnergy (M.energy .tropical)<r ∧
        HasDerivWithinAt (wordPressure (M.energy .tropical)) r (Set.Ici c) c) ∧
      ∃ μ,IsEnergyEquilibrium (M.energy .tropical) c μ ∧ ¬IsUniformCylinderLaw μ ∧
        μ.entropyRate/Real.log 2<logBits b := by
  let ψ (i : I) := (N i).tropicalWordMass
  let p (i : I) := (N i).tropicalComponentPressure
  have hlim (i : I) (t : ℝ) (ht : 0<t) :
      Tendsto (massPressureAtLength (ψ i) t) atTop (𝓝 (p i t)) :=
    ((N i).tropicalComponent_partitionBounds (he i) (hconn i) (hout i) t ht).1
  refine normalEndpoint_of_massGibbs_envelope hb (M.energy .tropical)
    (M.tropical_isWordEnergy hM) ψ p
    (fun i w => (N i).tropicalWordMass_nonneg w) ?_ hlim ?_ hcover c hc hgreat
    (fun i => (N i).tropicalComponent_continuousAt (he i) (hconn i) (hout i) c hc)
    (fun i => (N i).tropicalComponent_gibbs (he i) (hconn i) (hout i) c hc)
  · intro i w _
    change (N i).tropicalWordMass w≤(2 : ℝ)^(M.energy .tropical w)
    rw [← M.tropicalWordMass_eq_energy hM]
    exact WeightedEdges.tropicalWordMass_le_of_embedding M (N i) (ι i) (hedge i) w
  · intro i t ht
    exact WeightedEdges.tropicalComponent_le_pressure hb M hM (N i) (ι i) (hedge i)
      (he i) (hout i) t ht (hlim i t ht)

end
end Agafonov.Algthermo

#print axioms Agafonov.Algthermo.WeightedEdges.tropicalComponent_gibbs
#print axioms Agafonov.Algthermo.WeightedEdges.tropicalComponent_continuousAt
#print axioms Agafonov.Algthermo.WeightedEdges.tropicalWordMass_le_of_embedding
#print axioms Agafonov.Algthermo.WeightedEdges.tropicalComponent_le_pressure
#print axioms Agafonov.Algthermo.tropicalEndpoint_of_componentCover
