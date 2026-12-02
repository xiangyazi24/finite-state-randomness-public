import Agafonov.Algthermo.TropicalBlockEnvelope
import Agafonov.Algthermo.PressureTransitionCriteria

/-!
# Positive tropical pressure and component attainment
Strictly above all cyclic component rates, one aligned block
partition has mass at most one after a positive rank penalty.
The rank potential is uniform over arbitrarily many blocks.
-/

namespace Agafonov.Algthermo

open Filter Topology
open scoped BigOperators Classical
noncomputable section

namespace WeightedEdges

private theorem discountPartition_eq {b : ℕ} (ψ : List (Fin b) → ℝ)
    (β t : ℝ) (n : ℕ) :
    connectingPartition (tropicalDiscount ψ β t) n =
      (2 : ℝ)^(-t*(n : ℝ))*connectingPartition (fun w => (ψ w)^β) n := by
  unfold connectingPartition tropicalDiscount
  simp only [List.length_ofFn]
  exact (Finset.mul_sum (Finset.univ : Finset (Fin n → Fin b))
    (fun w => (ψ (List.ofFn w))^β) ((2 : ℝ)^(-t*(n : ℝ)))).symm

private theorem componentDiscountPartition_eq {b d : ℕ} (M : WeightedEdges b d)
    (β t : ℝ) (n : ℕ) :
    connectingPartition (M.tropicalComponentDiscountSum β t) n =
      ∑ i : ↥M.tropicalCyclicStates,
        connectingPartition (tropicalDiscount (M.tropicalClassAutomaton i.val).tropicalWordMass β t) n := by
  unfold connectingPartition tropicalComponentDiscountSum
  exact Finset.sum_comm

private theorem penalizedPartition_eq {b d : ℕ} (M : WeightedEdges b d)
    (β t η : ℝ) (n : ℕ) :
    connectingPartition (M.tropicalPenalizedBlock β t η) n =
      connectingPartition (M.tropicalComponentDiscountSum β t) n+
        η*connectingPartition (tropicalDiscount M.tropicalWordMass β t) n := by
  unfold connectingPartition tropicalPenalizedBlock
  rw [Finset.sum_add_distrib,Finset.mul_sum]

/-- A strict upper bound for the finitely many cyclic component
pressures supplies an aligned block length and a positive penalty
for which the penalized partition sum is at most one. -/
theorem tropical_exists_penalizedBlock {b d : ℕ} (M : WeightedEdges b d)
    (β t : ℝ) (hβ : 0<β)
    (ht : ∀ i : ↥M.tropicalCyclicStates,
      (M.tropicalClassAutomaton i.val).tropicalComponentPressure β<t) :
    ∃ L : ℕ,0<L ∧ ∃ η : ℝ,0<η ∧ η≤1 ∧
      connectingPartition (M.tropicalPenalizedBlock β t η) L≤1 := by
  let I := ↥M.tropicalCyclicStates
  let N (i : I) := M.tropicalClassAutomaton i.val
  let p (i : I) := (N i).tropicalComponentPressure β
  have hB (i : I) : ∃ K : ℝ,0<K ∧ ∀ n : ℕ,
      (2 : ℝ)^((n : ℝ)*p i)≤
        connectingPartition (fun w => ((N i).tropicalWordMass w)^β) n ∧
      connectingPartition (fun w => ((N i).tropicalWordMass w)^β) n≤
        K*(2 : ℝ)^((n : ℝ)*p i) :=
    ((N i).tropicalComponent_partitionBounds (M.tropicalClassSize_pos i.val)
      (M.tropicalClass_connected i.val) (M.tropicalClass_outgoing i) β hβ).2
  choose K hK hbound using hB
  let r (i : I) : ℝ := (2 : ℝ)^(p i-t)
  have hr (i : I) : 0≤r i := Real.rpow_nonneg (by norm_num) _
  have hr₁ (i : I) : r i<1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (sub_neg.mpr (ht i))
  have hterm (i : I) (n : ℕ) :
      connectingPartition (tropicalDiscount (N i).tropicalWordMass β t) n≤
        K i*(r i)^n := by
    rw [discountPartition_eq]
    calc
      _ ≤ (2 : ℝ)^(-t*(n : ℝ))*(K i*(2 : ℝ)^((n : ℝ)*p i)) :=
        mul_le_mul_of_nonneg_left (hbound i n).2 (Real.rpow_nonneg (by norm_num) _)
      _ = K i*((2 : ℝ)^(-t*(n : ℝ))*(2 : ℝ)^((n : ℝ)*p i)) := by ring
      _ = K i*(2 : ℝ)^((p i-t)*(n : ℝ)) := by
        rw [← Real.rpow_add (by norm_num : (0 : ℝ)<2)]
        congr 1
        congr 1
        ring
      _ = _ := by rw [Real.rpow_mul_natCast (by norm_num : (0 : ℝ)≤2)]
  have hsum : Tendsto (fun n : ℕ => ∑ i : I,K i*(r i)^n) atTop (𝓝 0) := by
    have H := tendsto_finsetSum Finset.univ (fun (i : I) _ =>
      (tendsto_pow_atTop_nhds_zero_of_lt_one (hr i) (hr₁ i)).const_mul (K i))
    simpa only [mul_zero,Finset.sum_const_zero] using H
  obtain ⟨m,hm⟩ := eventually_atTop.mp
    (Filter.Tendsto.eventually_lt hsum
      (tendsto_const_nhds (x:=(1/2 : ℝ))) (by norm_num))
  let L := max 1 m
  have hL : 0<L := lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 m)
  have hsmall : connectingPartition (M.tropicalComponentDiscountSum β t) L≤1/2 := by
    rw [componentDiscountPartition_eq]
    exact (Finset.sum_le_sum (fun i _ => hterm i L)).trans
      (hm L (le_max_right 1 m)).le
  let D := connectingPartition (tropicalDiscount M.tropicalWordMass β t) L
  have hD : 0≤D := connectingPartition_nonneg _
    (tropicalDiscount_nonneg _ M.tropicalWordMass_nonneg β t) L
  let η := 1/(2*(D+1))
  have hden : 0<2*(D+1) := mul_pos (by norm_num) (add_pos_of_nonneg_of_pos hD zero_lt_one)
  have hη : 0<η := div_pos zero_lt_one hden
  have hη₁ : η≤1 := by
    apply (div_le_iff₀ hden).mpr
    rw [one_mul]
    calc
      (1 : ℝ) ≤ 2*1 := by norm_num
      _ ≤ 2*(D+1) := mul_le_mul_of_nonneg_left
        (le_add_of_nonneg_left hD) (by norm_num)
  have hηD : η*D≤1/2 := by
    change (1/(2*(D+1)))*D≤1/2
    rw [div_mul_eq_mul_div,one_mul]
    apply (div_le_iff₀ hden).mpr
    calc
      D≤D+1 := le_add_of_nonneg_right zero_le_one
      _ = (1/2)*(2*(D+1)) := by ring
  refine ⟨L,hL,η,hη,hη₁,?_⟩
  rw [penalizedPartition_eq]
  calc
    _ ≤ (1/2 : ℝ)+1/2 := add_le_add hsmall hηD
    _ = 1 := by norm_num

private theorem tropicalPartition_pos {b d : ℕ} (hb : 2≤b) (M : WeightedEdges b d)
    (β : ℝ) (n : ℕ) :
    0<wordPartition (M.energy .tropical) β n := by
  let w : Fin n → Fin b := fun _ => ⟨0,by omega⟩
  unfold wordPartition
  exact (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ)<2)
    (β*M.energy .tropical (List.ofFn w))).trans_le
    (Finset.single_le_sum (f:=fun v : Fin n → Fin b =>
      (2 : ℝ)^(β*M.energy .tropical (List.ofFn v)))
      (fun v _ => Real.rpow_nonneg (by norm_num : (0 : ℝ)≤2)
        (β*M.energy .tropical (List.ofFn v))) (Finset.mem_univ w))

/-- Every rate strictly exceeding all cyclic component pressures
is an upper bound for the full pressure. The limit is taken along
multiples of a single positive block length. -/
theorem tropicalPressure_le_of_component_lt {b d : ℕ} (hb : 2≤b)
    (M : WeightedEdges b d) (hM : M.Complete)
    (β t : ℝ) (hβ : 0<β)
    (ht : ∀ i : ↥M.tropicalCyclicStates,
      (M.tropicalClassAutomaton i.val).tropicalComponentPressure β<t) :
    wordPressure (M.energy .tropical) β≤t := by
  obtain ⟨L,hL,η,hη,hη₁,hZ⟩ := M.tropical_exists_penalizedBlock β t hβ ht
  let A := M.energy .tropical
  let C : ℝ := 1/η^d
  have hηpow : 0<η^d := pow_pos hη _
  have hC : 0<C := div_pos zero_lt_one hηpow
  have hpart (k : ℕ) : wordPartition A β (k*L)≤
      C*(2 : ℝ)^(t*((k*L : ℕ) : ℝ)) := by
    let n := k*L
    have H := M.tropicalDiscountedPartition_le hM β t η hβ.le hη hη₁ L hL hZ k
    have hdiscount : (2 : ℝ)^(-t*(n : ℝ))*wordPartition A β n≤C := by
      apply (le_div_iff₀ hηpow).mpr
      rw [mul_comm]
      exact H
    change wordPartition A β n≤C*(2 : ℝ)^(t*(n : ℝ))
    calc
      _ = (2 : ℝ)^(t*(n : ℝ))*((2 : ℝ)^(-t*(n : ℝ))*wordPartition A β n) := by
        rw [← mul_assoc,← Real.rpow_add (by norm_num : (0 : ℝ)<2),
          show t*(n : ℝ)+ -t*(n : ℝ)=0 by ring,Real.rpow_zero,one_mul]
      _ ≤ (2 : ℝ)^(t*(n : ℝ))*C :=
        mul_le_mul_of_nonneg_left hdiscount (Real.rpow_nonneg (by norm_num) _)
      _ = _ := mul_comm _ _
  have hmul : Tendsto (fun k : ℕ => k*L) atTop atTop := by
    apply tendsto_atTop.2
    intro n
    filter_upwards [eventually_ge_atTop n] with k hk
    have H := Nat.mul_le_mul_left k (show 1≤L by omega)
    rw [Nat.mul_one] at H
    exact hk.trans H
  have hlim := ((energyPressure b hb A (M.tropical_isWordEnergy hM)).1 β).comp hmul
  have hinv := tendsto_inv_atTop_zero.comp
    ((tendsto_natCast_atTop_atTop (R:=ℝ)).comp hmul)
  have herr : Tendsto (fun k : ℕ => logBits C/((k*L : ℕ) : ℝ)) atTop (𝓝 0) := by
    simpa only [Function.comp_apply,div_eq_mul_inv,mul_zero] using hinv.const_mul (logBits C)
  have hlim' : Tendsto (fun k : ℕ => t+logBits C/((k*L : ℕ) : ℝ)) atTop (𝓝 t) := by
    simpa only [add_zero] using (tendsto_const_nhds (x:=t)).add herr
  apply le_of_tendsto_of_tendsto hlim hlim'
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with k hk
  let n := k*L
  have hn : 0<n := Nat.mul_pos (by omega) hL
  have hnR : 0<(n : ℝ) := Nat.cast_pos.mpr hn
  have hlog : logBits (wordPartition A β n)≤logBits (C*(2 : ℝ)^(t*(n : ℝ))) :=
    div_le_div_of_nonneg_right
      (Real.log_le_log (M.tropicalPartition_pos hb β n) (hpart k))
      (Real.log_pos (by norm_num : (1 : ℝ)<2)).le
  have he : logBits (C*(2 : ℝ)^(t*(n : ℝ)))=logBits C+t*(n : ℝ) := by
    unfold logBits
    rw [Real.log_mul hC.ne' (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ)<2) _).ne',
      Real.log_rpow (by norm_num : (0 : ℝ)<2),add_div,
      mul_div_cancel_right₀ _ (Real.log_pos (by norm_num : (1 : ℝ)<2)).ne']
  rw [he] at hlog
  change logBits (wordPartition A β n)/(n : ℝ)≤t+logBits C/(n : ℝ)
  apply (div_le_iff₀ hnR).mpr
  calc
    _ ≤ logBits C+t*(n : ℝ) := hlog
    _ = _ := by rw [add_mul,div_mul_cancel₀ _ hnR.ne',add_comm]

/-- The full pressure at every positive temperature is attained by
one cyclic strongly connected restriction of the original automaton.
Repeated representatives of one component do not affect attainment. -/
theorem tropicalPressure_componentCover {b d : ℕ} (hb : 2≤b)
    (M : WeightedEdges b d) (hM : M.Complete) (β : ℝ) (hβ : 0<β) :
    ∃ i : ↥M.tropicalCyclicStates,
      (M.tropicalClassAutomaton i.val).tropicalComponentPressure β =
        wordPressure (M.energy .tropical) β := by
  let I := ↥M.tropicalCyclicStates
  let N (i : I) := M.tropicalClassAutomaton i.val
  let p (i : I) := (N i).tropicalComponentPressure β
  let P := wordPressure (M.energy .tropical) β
  change ∃ i : I,p i=P
  have hle (i : I) : p i≤P :=
    tropicalComponent_le_pressure hb M hM (N i) (M.tropicalClassEmbedding i.val)
      (fun _ _ _ => rfl) (M.tropicalClassSize_pos i.val) (M.tropicalClass_outgoing i)
      β hβ ((N i).tropicalComponent_partitionBounds (M.tropicalClassSize_pos i.val)
        (M.tropicalClass_connected i.val) (M.tropicalClass_outgoing i) β hβ).1
  by_cases H : ∃ i : I,p i=P
  · exact H
  · exfalso
    have hlt (i : I) : p i<P := lt_of_le_of_ne (hle i) (fun he => H ⟨i,he⟩)
    let S := (Finset.univ : Finset I).image p
    have ht : ∃ t : ℝ,t<P ∧ ∀ i : I,p i<t := by
      by_cases hs : S.Nonempty
      · let q := S.max' hs
        have hq : q∈S := S.max'_mem hs
        obtain ⟨i,_,hi⟩ := Finset.mem_image.mp hq
        have hqP : q<P := by rw [← hi]; exact hlt i
        let t := (q+P)/2
        have hqt : q<t := by
          change q<(q+P)/2
          apply (lt_div_iff₀ (by norm_num : (0 : ℝ)<2)).mpr
          calc
            q*2=q+q := by ring
            _ < q+P := add_lt_add_of_le_of_lt (le_rfl : q≤q) hqP
        have htP : t<P := by
          change (q+P)/2<P
          apply (div_lt_iff₀ (by norm_num : (0 : ℝ)<2)).mpr
          calc
            q+P<P+P := add_lt_add_of_lt_of_le hqP (le_rfl : P≤P)
            _ = P*2 := by ring
        refine ⟨t,htP,?_⟩
        intro j
        exact (S.le_max' (p j)
          (Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩)).trans_lt hqt
      · refine ⟨P-1,sub_lt_self _ zero_lt_one,?_⟩
        intro i
        exact (hs ⟨p i,Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩⟩).elim
    obtain ⟨t,htP,hall⟩ := ht
    exact (not_le_of_gt htP) (M.tropicalPressure_le_of_component_lt hb hM β t hβ hall)

end WeightedEdges

/-- The positive-endpoint coexistence requirement follows
unconditionally for every complete tropical automaton. -/
theorem tropicalEndpoint_coexistence {b d : ℕ} (hb : 2≤b)
    (M : WeightedEdges b d) (hM : M.Complete)
    (c : ℝ) (hc : 0<c) (hgreat : IsGreatest (normalTemperatures (M.energy .tropical)) c) :
    ∃ μ, IsEnergyEquilibrium (M.energy .tropical) c μ ∧ ¬IsUniformCylinderLaw μ := by
  let I := ↥M.tropicalCyclicStates
  let e (i : I) := M.tropicalClassSize i.val
  let N (i : I) := M.tropicalClassAutomaton i.val
  let ι (i : I) := M.tropicalClassEmbedding i.val
  obtain ⟨_,_,μ,hμ,hnu,_⟩ := tropicalEndpoint_of_componentCover hb M hM e N ι
    (fun _ _ _ _ => rfl)
    (fun i => M.tropicalClassSize_pos i.val)
    (fun i => M.tropicalClass_connected i.val)
    (fun i => M.tropicalClass_outgoing i)
    (fun t ht => M.tropicalPressure_componentCover hb hM t ht) c hc hgreat
  exact ⟨μ,hμ,hnu⟩

/-- After positive component attainment, precisely the intrinsic
negative wordwise implication remains in the transition contract. -/
theorem tropicalTransitions_iff_negativeWordBound {b d : ℕ} (hb : 2≤b)
    (M : WeightedEdges b d) (hM : M.Complete) :
    FiniteStateTransitions (M.energy .tropical) ↔
      ((∃ t : ℝ,t<0 ∧ t∈normalTemperatures (M.energy .tropical)) →
        ∀ w : List (Fin b),
          uniformMeanEnergy (M.energy .tropical)*(w.length : ℝ)≤M.energy .tropical w) := by
  rw [finiteStateTransitions_iff_endpoint_wordBound hb _ (M.tropical_isWordEnergy hM)]
  exact ⟨fun h => h.2,fun h => ⟨tropicalEndpoint_coexistence hb M hM,h⟩⟩

end
end Agafonov.Algthermo

#print axioms Agafonov.Algthermo.WeightedEdges.tropical_exists_penalizedBlock
#print axioms Agafonov.Algthermo.WeightedEdges.tropicalPressure_le_of_component_lt
#print axioms Agafonov.Algthermo.WeightedEdges.tropicalPressure_componentCover
#print axioms Agafonov.Algthermo.tropicalEndpoint_coexistence
#print axioms Agafonov.Algthermo.tropicalTransitions_iff_negativeWordBound
