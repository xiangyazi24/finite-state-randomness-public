import Agafonov.Algthermo.MatrixEntryPressure
import Agafonov.Algthermo.MatrixComponentContinuity
import Agafonov.Algthermo.PressureTransitionCriteria

/-!
# Matrix component pressure and endpoint classification

Uniform partition bounds turn a finite family of cyclic components
covering returning entries into a pressure-maximizing family. The
component Gibbs laws then give the nonuniform endpoint equilibrium.
-/

namespace Agafonov.Algthermo

open Filter Topology
open scoped BigOperators Classical
noncomputable section

/-- The exponential bound is uniform over all lengths of a
connected cyclic component. -/
theorem matrixComponentPartition_upper {b d : ℕ} (M : WeightedEdges b d)
    (hd : 0<d)
    (hconn : ∀ p q : Fin d,∃ w : List (Fin b),0<matrixEntryMass M p w q)
    (hout : ∀ p : Fin d,∃ (a : Fin b) (q : Fin d),0<matrixEdgeMass M p a q)
    (β : ℝ) (hβ : 0<β) :
    ∃ K : ℝ,0<K ∧ ∀ n : ℕ,
      connectingPartition (fun w => (matrixComponentMass M w)^β) n≤
        K*(2 : ℝ)^((n : ℝ)*matrixComponentPressure M β) := by
  let ψ (w : List (Fin b)) := (matrixComponentMass M w)^β
  obtain ⟨hψ,hzero,hsub,hZ,L,C,_,hC,_,hbridge,_⟩ :=
    matrixComponentMass_power_suppliers M hd hconn hout β hβ
  have hz : connectingPartition ψ 0=1 := by
    have hzeroψ : ψ [] = 1 := hzero
    have he (w : Fin 0 → Fin b) : List.ofFn w=[] :=
      List.length_eq_zero_iff.mp (by simp)
    unfold connectingPartition
    calc
      (∑ w : Fin 0 → Fin b, ψ (List.ofFn w)) =
          ∑ _w : Fin 0 → Fin b, (1 : ℝ) :=
        Finset.sum_congr rfl (fun w _ => (congrArg ψ (he w)).trans hzeroψ)
      _ = 1 := by simp
  obtain ⟨c,hc,hsuper⟩ := connectingPartition_product_lower ψ hψ hzero hsub L C hC hbridge
  obtain ⟨p,hp,hbounds⟩ := connectingPartition_logBounds (connectingPartition ψ) hZ hz
    (connectingPartition_submultiplicative ψ hsub) c hc hsuper
  have ht : Tendsto (massPressureAtLength (matrixComponentMass M) β) atTop (𝓝 p) := hp
  have hpressure : matrixComponentPressure M β=p := ht.limsup_eq
  refine ⟨(2 : ℝ)^(-logBits c),Real.rpow_pos_of_pos (by norm_num) _,?_⟩
  intro n
  have h := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ)≤2) (hbounds n).2
  have hexp : (2 : ℝ)^logBits (connectingPartition ψ n)=connectingPartition ψ n := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ)<2)]
    unfold logBits
    rw [mul_comm,div_mul_cancel₀ _ (Real.log_pos (by norm_num : (1 : ℝ)<2)).ne',
      Real.exp_log (hZ n)]
  rw [hexp] at h
  rw [hpressure]
  calc
    _ ≤ (2 : ℝ)^((n : ℝ)*p-logBits c) := h
    _ = _ := by rw [sub_eq_add_neg,Real.rpow_add (by norm_num : (0 : ℝ)<2),mul_comm]

/-- The pressure of a complete automaton is attained by one member
of a finite nonempty family of embedded cyclic components, provided
every positive returning entry at positive word length is realized
inside one of those components. -/
theorem matrixPressure_cover_of_returnEntries {b d : ℕ} (hb : 2≤b)
    (M : WeightedEdges b d) (hM : M.Complete)
    {I : Type*} [Fintype I] [Nonempty I] (e : I → ℕ)
    (N : ∀ i,WeightedEdges b (e i))
    (ι : ∀ i,Fin (e i) ↪ Fin d)
    (he : ∀ i,0<e i)
    (hemb : ∀ i p a q,matrixEdgeMass (N i) p a q≤matrixEdgeMass M (ι i p) a (ι i q))
    (hconn : ∀ i (p q : Fin (e i)),∃ w : List (Fin b),0<matrixEntryMass (N i) p w q)
    (hout : ∀ i (p : Fin (e i)),∃ (a : Fin b) (q : Fin (e i)),0<matrixEdgeMass (N i) p a q)
    (hentry : ∀ p q : Fin d,matrixMassReaches M p q → matrixMassReaches M q p →
      (∃ w : List (Fin b),w≠[] ∧ 0<matrixEntryMass M p w q) →
      ∃ i,∀ w : List (Fin b),w≠[] →
        matrixEntryMass M p w q≤matrixComponentMass (N i) w)
    (β : ℝ) (hβ : 0<β) :
    ∃ i,matrixComponentPressure (N i) β=wordPressure (M.energy .matrixProduct) β := by
  let P (i : I) := matrixComponentPressure (N i) β
  obtain ⟨j,_,hj⟩ := Finset.exists_max_image Finset.univ P Finset.univ_nonempty
  have hle (i : I) : P i≤P j := hj i (Finset.mem_univ i)
  choose K hK hbound using fun i => matrixComponentPartition_upper (N i)
    (he i) (hconn i) (hout i) β hβ
  let B : ℝ := ∑ i,K i
  have hB : 0<B := (hK j).trans_le
    (Finset.single_le_sum (fun i _ => (hK i).le) (Finset.mem_univ j))
  have hreturn (n : ℕ) (hn : 0<n) (p q : Fin d) (hr : matrixMassReaches M q p) :
      matrixEntryPartition M β n p q≤B*(2 : ℝ)^((n : ℝ)*P j) := by
    by_cases h : ∃ w : List (Fin b),w≠[] ∧ 0<matrixEntryMass M p w q
    · obtain ⟨w,hw,hmass⟩ := h
      obtain ⟨i,hi⟩ := hentry p q ⟨w,hmass⟩ hr ⟨w,hw,hmass⟩
      have hz : matrixEntryPartition M β n p q≤
          connectingPartition (fun u => (matrixComponentMass (N i) u)^β) n := by
        unfold matrixEntryPartition connectingPartition
        apply Finset.sum_le_sum
        intro u _
        have hu : List.ofFn u≠[] := List.length_pos_iff.mp (by rw [List.length_ofFn]; exact hn)
        exact Real.rpow_le_rpow (matrixEntryMass_nonneg M _ p q) (hi _ hu) hβ.le
      calc
        _ ≤ connectingPartition (fun u => (matrixComponentMass (N i) u)^β) n := hz
        _ ≤ K i*(2 : ℝ)^((n : ℝ)*P i) := hbound i n
        _ ≤ B*(2 : ℝ)^((n : ℝ)*P j) :=
          mul_le_mul (Finset.single_le_sum (fun l _ => (hK l).le) (Finset.mem_univ i))
            (Real.rpow_le_rpow_of_exponent_le (by norm_num)
              (mul_le_mul_of_nonneg_left (hle i) (Nat.cast_nonneg _)))
            (Real.rpow_nonneg (by norm_num) _) hB.le
    · have hz : matrixEntryPartition M β n p q=0 := by
        unfold matrixEntryPartition
        apply Finset.sum_eq_zero
        intro u _
        have hu : List.ofFn u≠[] := List.length_pos_iff.mp (by rw [List.length_ofFn]; exact hn)
        have heq : matrixEntryMass M p (List.ofFn u) q=0 :=
          le_antisymm (le_of_not_gt (fun hp => h ⟨_,hu,hp⟩))
            (matrixEntryMass_nonneg M _ p q)
        rw [heq,Real.zero_rpow hβ.ne']
      rw [hz]
      exact mul_nonneg hB.le (Real.rpow_nonneg (by norm_num) _)
  refine ⟨j,le_antisymm ?_ (matrixPressure_le_of_returnBounds hb M hM β hβ (P j) B hB hreturn)⟩
  exact matrixComponentPressure_le_full hb M hM (N j) (he j) (ι j)
    (hemb j) (hconn j) (hout j) β hβ

/-- A finite maximizing family of cyclic matrix components supplies
both one-sided endpoint slopes and a nonuniform equilibrium. -/
theorem matrixEndpoint_of_componentCover {b d : ℕ} (hb : 2≤b)
    (M : WeightedEdges b d) (hM : M.Complete)
    {I : Type*} [Fintype I] (e : I → ℕ)
    (N : ∀ i,WeightedEdges b (e i))
    (ι : ∀ i,Fin (e i) ↪ Fin d)
    (he : ∀ i,0<e i)
    (hemb : ∀ i p a q,matrixEdgeMass (N i) p a q≤matrixEdgeMass M (ι i p) a (ι i q))
    (hconn : ∀ i (p q : Fin (e i)),∃ w : List (Fin b),0<matrixEntryMass (N i) p w q)
    (hout : ∀ i (p : Fin (e i)),∃ (a : Fin b) (q : Fin (e i)),0<matrixEdgeMass (N i) p a q)
    (hcover : ∀ t,0<t → ∃ i,matrixComponentPressure (N i) t=
      wordPressure (M.energy .matrixProduct) t)
    (c : ℝ) (hc : 0<c) (hgreat : IsGreatest (normalTemperatures (M.energy .matrixProduct)) c) :
    HasDerivWithinAt (wordPressure (M.energy .matrixProduct)) (uniformMeanEnergy (M.energy .matrixProduct))
      (Set.Iic c) c ∧
      (∃ r : ℝ,uniformMeanEnergy (M.energy .matrixProduct)<r ∧
        HasDerivWithinAt (wordPressure (M.energy .matrixProduct)) r (Set.Ici c) c) ∧
      ∃ μ,IsEnergyEquilibrium (M.energy .matrixProduct) c μ ∧ ¬IsUniformCylinderLaw μ ∧
        μ.entropyRate/Real.log 2<logBits b := by
  exact normalEndpoint_of_massGibbs_envelope hb (M.energy .matrixProduct)
    (matrixWordEnergy M hM) (fun i => matrixComponentMass (N i))
    (fun i => matrixComponentPressure (N i))
    (fun i w => matrixComponentMass_nonneg (N i) w)
    (fun i w _ => matrixComponentMass_le_energy M hM (N i) (ι i) (hemb i) w)
    (fun i t ht => (matrixComponentPressure_gibbs (N i) (he i) (hconn i) (hout i) t ht).1)
    (fun i t ht => matrixComponentPressure_le_full hb M hM (N i) (he i)
      (ι i) (hemb i) (hconn i) (hout i) t ht)
    hcover c hc hgreat
    (fun i => matrixComponentPressure_continuousAt (N i) (he i) (hconn i) (hout i) c hc)
    (fun i => (matrixComponentPressure_gibbs (N i) (he i) (hconn i) (hout i) c hc).2)

end
end Agafonov.Algthermo

#print axioms Agafonov.Algthermo.matrixComponentPartition_upper
#print axioms Agafonov.Algthermo.matrixPressure_cover_of_returnEntries
#print axioms Agafonov.Algthermo.matrixEndpoint_of_componentCover
