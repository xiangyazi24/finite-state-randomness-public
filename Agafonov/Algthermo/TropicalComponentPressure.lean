-- Agafonov/Algthermo/TropicalComponentPressure.lean
import Agafonov.Algthermo.TropicalConnectingMass
import Agafonov.Algthermo.ConnectingPartitionBounds
import Agafonov.Algthermo.ComponentGibbsEquilibria
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Ring

/-!
# Pressure of a connected tropical component

Illegal words have zero mass and are never assigned a fictitious
finite energy. Positive-temperature powers preserve connecting
estimates. A finite edge bound controls temperature changes even
when the component does not accept every word.
-/

namespace Agafonov.Algthermo

open Filter Topology
open scoped BigOperators Classical

noncomputable section

namespace WeightedEdges

/-- A nonempty state space has empty-word max-product mass one. -/
theorem tropicalWordMass_empty {b d : ℕ} (M : WeightedEdges b d)
    (hd : 0 < d) : M.tropicalWordMass [] = 1 := by
  let q : Fin (0+1) → Fin d := fun _ => ⟨0,hd⟩
  have hq : M.Legal [] q := fun i => Fin.elim0 i
  have hlo := M.tropicalRunMass_le_wordMass [] q hq
  have hz : M.tropicalRunWeight [] q = 0 := by simp [tropicalRunWeight]
  rw [hz,Real.rpow_zero] at hlo
  obtain ⟨r,_,hr⟩ := M.exists_tropicalWordMass_run [] (zero_lt_one.trans_le hlo)
  rw [hr]
  have hzero : M.tropicalRunWeight [] r = 0 := by simp [tropicalRunWeight]
  rw [hzero,Real.rpow_zero]

/-- The partition sum of a cyclic component is positive at every
length, even if its accepted language is proper. -/
theorem tropicalPoweredPartition_pos {b d : ℕ} (M : WeightedEdges b d)
    (hd : 0 < d)
    (hout : ∀ p : Fin d, ∃ (a : Fin b) (q : Fin d),
      (M.weight p a q).isSome = true)
    (β : ℝ) (n : ℕ) :
    0 < connectingPartition (fun w => (M.tropicalWordMass w)^β) n := by
  apply connectingPartition_pos
    (fun w => (M.tropicalWordMass w)^β)
    (fun w => Real.rpow_nonneg (M.tropicalWordMass_nonneg w) _) n
  obtain ⟨w,q,hw,hq,_⟩ := M.exists_tropicalRun_length hout n ⟨0,hd⟩
  exact ⟨w,hw,Real.rpow_pos_of_pos
    ((Real.rpow_pos_of_pos (by norm_num : (0 : ℝ)<2) _).trans_le
      (M.tropicalRunMass_le_wordMass w q hq)) _⟩

/-- Positive powers of the max-product word mass are submultiplicative. -/
theorem tropicalPoweredMass_append_le {b d : ℕ} (M : WeightedEdges b d)
    (β : ℝ) (hβ : 0 ≤ β) (u v : List (Fin b)) :
    (M.tropicalWordMass (u++v))^β ≤
      (M.tropicalWordMass u)^β*(M.tropicalWordMass v)^β := by
  calc
    _ ≤ (M.tropicalWordMass u*M.tropicalWordMass v)^β :=
      Real.rpow_le_rpow (M.tropicalWordMass_nonneg _) (M.tropicalWordMass_append_le u v) hβ
    _ = _ := Real.mul_rpow (M.tropicalWordMass_nonneg u) (M.tropicalWordMass_nonneg v)

/-- The same bounded connecting lengths work at each positive
temperature; the charge is raised to the temperature power. -/
theorem tropicalPoweredMass_connecting {b d : ℕ} (M : WeightedEdges b d)
    (hconn : ∀ p q : Fin d, ∃ (w : List (Fin b))
      (z : Fin (w.length+1) → Fin d), M.Legal w z ∧
        z 0=p ∧ z (Fin.last w.length)=q)
    (β : ℝ) (hβ : 0 < β) :
    ∃ L : ℕ, ∃ C : ℝ, 0<C ∧
      ∀ u v : List (Fin b), ∃ t : List (Fin b), t.length≤L ∧
        C*(M.tropicalWordMass u)^β*(M.tropicalWordMass v)^β ≤
          (M.tropicalWordMass (u++t++v))^β := by
  obtain ⟨L,C,hC,h⟩ := M.tropicalWordMass_connecting_lower hconn
  refine ⟨L,C^β,Real.rpow_pos_of_pos hC _,?_⟩
  intro u v
  obtain ⟨t,ht,hm⟩ := h u v
  refine ⟨t,ht,?_⟩
  have H := Real.rpow_le_rpow
    (mul_nonneg (mul_nonneg hC.le (M.tropicalWordMass_nonneg u))
      (M.tropicalWordMass_nonneg v)) hm hβ.le
  rw [Real.mul_rpow (mul_nonneg hC.le (M.tropicalWordMass_nonneg u))
    (M.tropicalWordMass_nonneg v),
    Real.mul_rpow hC.le (M.tropicalWordMass_nonneg u)] at H
  exact H

/-- Positive-temperature component pressure with the zero-mass
convention on illegal words. -/
def tropicalComponentPressure {b d : ℕ} (M : WeightedEdges b d) (β : ℝ) : ℝ :=
  limsup (massPressureAtLength M.tropicalWordMass β) atTop

private theorem exp_logBits_mass (x : ℝ) (hx : 0<x) :
    (2 : ℝ)^logBits x=x := by
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ)<2)]
  unfold logBits
  rw [mul_comm,div_mul_cancel₀ _ (Real.log_pos (by norm_num : (1 : ℝ)<2)).ne',
    Real.exp_log hx]

private theorem logBits_exp_mass (x : ℝ) : logBits ((2 : ℝ)^x)=x := by
  unfold logBits
  rw [Real.log_rpow (by norm_num : (0 : ℝ)<2),
    mul_div_cancel_right₀ _ (Real.log_pos (by norm_num : (1 : ℝ)<2)).ne']

/-- Connecting partition bounds at the actual component pressure.
The component need not be complete. -/
theorem tropicalComponent_partitionBounds {b d : ℕ} (M : WeightedEdges b d)
    (hd : 0<d)
    (hconn : ∀ p q : Fin d, ∃ (w : List (Fin b))
      (z : Fin (w.length+1) → Fin d), M.Legal w z ∧
        z 0=p ∧ z (Fin.last w.length)=q)
    (hout : ∀ p : Fin d, ∃ (a : Fin b) (q : Fin d),
      (M.weight p a q).isSome = true)
    (β : ℝ) (hβ : 0<β) :
    Tendsto (massPressureAtLength M.tropicalWordMass β) atTop
      (𝓝 (M.tropicalComponentPressure β)) ∧
    ∃ K : ℝ, 0<K ∧ ∀ n : ℕ,
      (2 : ℝ)^((n : ℝ)*M.tropicalComponentPressure β) ≤
        connectingPartition (fun w => (M.tropicalWordMass w)^β) n ∧
      connectingPartition (fun w => (M.tropicalWordMass w)^β) n ≤
        K*(2 : ℝ)^((n : ℝ)*M.tropicalComponentPressure β) := by
  let ψ : List (Fin b) → ℝ := fun w => (M.tropicalWordMass w)^β
  let Z := connectingPartition ψ
  have hψ : ∀ w,0≤ψ w := fun w => Real.rpow_nonneg (M.tropicalWordMass_nonneg w) _
  have hz : ψ []=1 := by
    change (M.tropicalWordMass [])^β=1
    rw [M.tropicalWordMass_empty hd,Real.one_rpow]
  have hz' : Z 0=1 := by
    unfold Z connectingPartition
    have he (w : Fin 0 → Fin b) : List.ofFn w=[] :=
      List.length_eq_zero_iff.mp (by simp)
    simp only [he,hz]
    simp
  have hsub : ∀ u v,ψ (u++v)≤ψ u*ψ v := M.tropicalPoweredMass_append_le β hβ.le
  have hZ : ∀ n,0<Z n := M.tropicalPoweredPartition_pos hd hout β
  obtain ⟨L,C,hC,hbridge⟩ := M.tropicalPoweredMass_connecting hconn β hβ
  obtain ⟨c,hc,hsuper⟩ := connectingPartition_product_lower ψ hψ hz hsub L C hC hbridge
  obtain ⟨p,hp,hbound⟩ := connectingPartition_logBounds Z hZ hz'
    (connectingPartition_submultiplicative ψ hsub) c hc hsuper
  have ht : Tendsto (massPressureAtLength M.tropicalWordMass β) atTop (𝓝 p) := hp
  have he : M.tropicalComponentPressure β=p := ht.limsup_eq
  rw [he]
  refine ⟨ht,(2 : ℝ)^(-logBits c),Real.rpow_pos_of_pos (by norm_num) _,?_⟩
  intro n
  have hlo := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ)≤2) (hbound n).1
  have hhi := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ)≤2) (hbound n).2
  rw [exp_logBits_mass _ (hZ n)] at hlo hhi
  refine ⟨hlo,?_⟩
  calc
    Z n ≤ (2 : ℝ)^((n : ℝ)*p-logBits c) := hhi
    _ = (2 : ℝ)^(-logBits c)*(2 : ℝ)^((n : ℝ)*p) := by
      rw [sub_eq_add_neg,Real.rpow_add (by norm_num : (0 : ℝ)<2),mul_comm]

/-- A finite edge bound controls the mass of every legal run
and hence the temperature variation of every positive word mass. -/
theorem tropicalPoweredMass_temperature_le {b d : ℕ} (M : WeightedEdges b d)
    (B : ℝ) (_hB : 0≤B)
    (hbound : ∀ i a j, |(M.weight i a j).getD 0| ≤ B)
    (s t : ℝ) (hs : 0<s) (ht : 0<t) (w : List (Fin b)) :
    (M.tropicalWordMass w)^s ≤
      (2 : ℝ)^(B * |s-t| * (w.length : ℝ))*(M.tropicalWordMass w)^t := by
  by_cases hm : 0 < M.tropicalWordMass w
  · obtain ⟨q,_,hq⟩ := M.exists_tropicalWordMass_run w hm
    let r := M.tropicalRunWeight w q
    have hw : |r| ≤ B*(w.length : ℝ) := M.tropicalRunWeight_bound B hbound w q
    have hdiff : (s-t)*r≤B * |s-t| * (w.length : ℝ) := by
      calc
        _ ≤ |(s-t)*r| := le_abs_self _
        _ = |s-t| * |r| := abs_mul _ _
        _ ≤ |s-t| * (B*(w.length : ℝ)) :=
          mul_le_mul_of_nonneg_left hw (abs_nonneg _)
        _ = _ := by ring
    have hexp : r*s≤B * |s-t| * (w.length : ℝ)+r*t := by
      calc
        r*s=(s-t)*r+r*t := by ring
        _ ≤ _ := add_le_add hdiff le_rfl
    rw [hq]
    change ((2 : ℝ)^r)^s≤(2 : ℝ)^(B * |s-t| * (w.length : ℝ))*((2 : ℝ)^r)^t
    rw [← Real.rpow_mul (by norm_num : (0 : ℝ)≤2) r s,
      ← Real.rpow_mul (by norm_num : (0 : ℝ)≤2) r t,
      ← Real.rpow_add (by norm_num : (0 : ℝ)<2)]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
  · have hz : M.tropicalWordMass w=0 :=
      le_antisymm (le_of_not_gt hm) (M.tropicalWordMass_nonneg w)
    rw [hz,Real.zero_rpow hs.ne',Real.zero_rpow ht.ne',mul_zero]

/-- The component pressure is locally Lipschitz at positive
temperatures, with the same per-letter edge bound. -/
theorem tropicalComponent_temperature_le {b d : ℕ} (M : WeightedEdges b d)
    (B : ℝ) (hB : 0≤B)
    (hbound : ∀ i a j, |(M.weight i a j).getD 0| ≤ B)
    (hd : 0<d)
    (hout : ∀ p : Fin d, ∃ (a : Fin b) (q : Fin d),
      (M.weight p a q).isSome = true)
    (s t : ℝ) (hs : 0<s) (ht : 0<t)
    (hlimS : Tendsto (massPressureAtLength M.tropicalWordMass s) atTop
      (𝓝 (M.tropicalComponentPressure s)))
    (hlimT : Tendsto (massPressureAtLength M.tropicalWordMass t) atTop
      (𝓝 (M.tropicalComponentPressure t))) :
    M.tropicalComponentPressure s≤M.tropicalComponentPressure t+B * |s-t| := by
  have hpoint (n : ℕ) (hn : 0<n) :
      massPressureAtLength M.tropicalWordMass s n≤
        massPressureAtLength M.tropicalWordMass t n+B * |s-t| := by
    let Z (u : ℝ) := connectingPartition (fun w => (M.tropicalWordMass w)^u) n
    let a := B * |s-t|
    have hsum : Z s≤(2 : ℝ)^(a*(n : ℝ))*Z t := by
      unfold Z connectingPartition
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro w _
      change (M.tropicalWordMass (List.ofFn w)) ^ s ≤
        (2 : ℝ) ^ (a * (n : ℝ)) * (M.tropicalWordMass (List.ofFn w)) ^ t
      simpa only [List.length_ofFn] using
        M.tropicalPoweredMass_temperature_le B hB hbound s t hs ht (List.ofFn w)
    have hzS : 0<Z s := M.tropicalPoweredPartition_pos hd hout s n
    have hzT : 0<Z t := M.tropicalPoweredPartition_pos hd hout t n
    have hl : logBits (Z s)≤logBits ((2 : ℝ)^(a*(n : ℝ))*Z t) :=
      div_le_div_of_nonneg_right (Real.log_le_log hzS hsum)
        (Real.log_pos (by norm_num : (1 : ℝ)<2)).le
    have hlog : logBits ((2 : ℝ)^(a*(n : ℝ))*Z t)=a*(n : ℝ)+logBits (Z t) := by
      calc
        _ = logBits ((2 : ℝ)^(a*(n : ℝ)))+logBits (Z t) := by
          unfold logBits
          rw [Real.log_mul (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ)<2) _).ne'
            hzT.ne',add_div]
        _ = _ := by rw [logBits_exp_mass]
    rw [hlog] at hl
    change logBits (Z s)/(n : ℝ)≤logBits (Z t)/(n : ℝ)+a
    calc
      _ ≤ (a*(n : ℝ)+logBits (Z t))/(n : ℝ) :=
        div_le_div_of_nonneg_right hl (Nat.cast_nonneg _)
      _ = _ := by
        rw [add_div,mul_div_cancel_right₀ _ (Nat.cast_ne_zero.mpr hn.ne'),add_comm]
  exact le_of_tendsto_of_tendsto hlimS (hlimT.add_const (B * |s-t|))
    ((eventually_ge_atTop (1 : ℕ)).mono (fun n hn => hpoint n hn))

end WeightedEdges
end
end Agafonov.Algthermo

#print axioms Agafonov.Algthermo.WeightedEdges.tropicalWordMass_empty
#print axioms Agafonov.Algthermo.WeightedEdges.tropicalPoweredPartition_pos
#print axioms Agafonov.Algthermo.WeightedEdges.tropicalPoweredMass_append_le
#print axioms Agafonov.Algthermo.WeightedEdges.tropicalPoweredMass_connecting
#print axioms Agafonov.Algthermo.WeightedEdges.tropicalComponent_partitionBounds
#print axioms Agafonov.Algthermo.WeightedEdges.tropicalPoweredMass_temperature_le
#print axioms Agafonov.Algthermo.WeightedEdges.tropicalComponent_temperature_le
