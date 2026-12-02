import Agafonov.Algthermo.MatrixComponentMass
import Agafonov.Algthermo.ConnectingGibbsLaws

namespace Agafonov.Algthermo

open Filter Topology
open scoped BigOperators Classical
noncomputable section

private theorem gibbs_exp_logBits (x : ℝ) (hx : 0<x) :
    (2 : ℝ)^logBits x=x := by
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ)<2)]
  unfold logBits
  rw [mul_comm,div_mul_cancel₀ _ (Real.log_pos (by norm_num : (1 : ℝ)<2)).ne',
    Real.exp_log hx]

/-- The partition bounds for a connecting mass give its limiting
pressure and an actual stationary Gibbs law. Exponential rescaling
reduces the partition sums to a uniformly bounded sequence. -/
theorem connectingMass_exists_gibbsLaw {b : ℕ} (ψ : List (Fin b) → ℝ)
    (hψ : ∀ w,0≤ψ w) (hzero : ψ []=1)
    (hsub : ∀ u v,ψ (u++v)≤ψ u*ψ v)
    (hZ : ∀ n,0<connectingPartition ψ n)
    (L : ℕ) (C E : ℝ) (hC : 0<C) (hE : 0<E)
    (hconn : ∀ u v,∃ t : List (Fin b),t.length≤L ∧
      C*ψ u*ψ v≤ψ (u++t++v))
    (hext : ∀ (u : List (Fin b)) (k : ℕ),k≤2*L →
      ∃ t : List (Fin b),t.length=k ∧ E*ψ u≤ψ (u++t)) :
    ∃ p : ℝ,
      Tendsto (fun n : ℕ => logBits (connectingPartition ψ n)/(n : ℝ))
        atTop (𝓝 p) ∧
      ∃ μ : BlockFamily (Fin b),∃ a B : ℝ,0<a ∧ 0<B ∧
        ∀ n (w : Fin n → Fin b),
          a*(2 : ℝ)^(-((n : ℝ)*p))*ψ (List.ofFn w)≤μ.law n w ∧
          μ.law n w≤B*(2 : ℝ)^(-((n : ℝ)*p))*ψ (List.ofFn w) := by
  let Z := connectingPartition ψ
  have hZzero : Z 0=1 := by
    change (∑ w : Fin 0 → Fin b,ψ (List.ofFn w))=1
    have he (w : Fin 0 → Fin b) : List.ofFn w=[] :=
      List.length_eq_zero_iff.mp (by simp)
    simp only [he,hzero]
    simp
  obtain ⟨c,hc,hproduct⟩ := connectingPartition_product_lower ψ hψ hzero
    hsub L C hC hconn
  obtain ⟨p,hp,hlog⟩ := connectingPartition_logBounds Z hZ hZzero
    (connectingPartition_submultiplicative ψ hsub) c hc hproduct
  let S (w : List (Fin b)) : ℝ := (2 : ℝ)^(-p*(w.length : ℝ))
  let χ (w : List (Fin b)) : ℝ := S w*ψ w
  have hs (w : List (Fin b)) : 0<S w := Real.rpow_pos_of_pos (by norm_num) _
  have hadd (u v : List (Fin b)) : S (u++v)=S u*S v := by
    unfold S
    rw [List.length_append,Nat.cast_add,mul_add,Real.rpow_add (by norm_num : (0 : ℝ)<2)]
  have hχ (w : List (Fin b)) : 0≤χ w := mul_nonneg (hs w).le (hψ w)
  have hχsub (u v : List (Fin b)) : χ (u++v)≤χ u*χ v := by
    calc
      _ = (S u*S v)*ψ (u++v) := by change S (u++v)*ψ (u++v)=_; rw [hadd]
      _ ≤ (S u*S v)*(ψ u*ψ v) :=
        mul_le_mul_of_nonneg_left (hsub u v) (mul_nonneg (hs u).le (hs v).le)
      _ = _ := by change _=(S u*ψ u)*(S v*ψ v); ring
  let K : ℝ := (2 : ℝ)^(-logBits c)
  have hK : 0<K := Real.rpow_pos_of_pos (by norm_num) _
  have hχZ (n : ℕ) : connectingPartition χ n=(2 : ℝ)^(-p*(n : ℝ))*Z n := by
    change (∑ w : Fin n → Fin b,
      (2 : ℝ)^(-p*((List.ofFn w).length : ℝ))*ψ (List.ofFn w))=_
    simp only [List.length_ofFn]
    exact (Finset.mul_sum (Finset.univ : Finset (Fin n → Fin b))
      (fun w => ψ (List.ofFn w)) ((2 : ℝ)^(-p*(n : ℝ)))).symm
  have hχbounds (n : ℕ) : 1≤connectingPartition χ n ∧ connectingPartition χ n≤K := by
    have hlo : (2 : ℝ)^((n : ℝ)*p)≤Z n :=
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) (hlog n).1).trans_eq
        (gibbs_exp_logBits (Z n) (hZ n))
    have hhi : Z n≤(2 : ℝ)^((n : ℝ)*p-logBits c) :=
      (gibbs_exp_logBits (Z n) (hZ n)).symm.trans_le
        (Real.rpow_le_rpow_of_exponent_le (by norm_num) (hlog n).2)
    have ht : 0<(2 : ℝ)^(-p*(n : ℝ)) := Real.rpow_pos_of_pos (by norm_num) _
    have hone : (2 : ℝ)^(-p*(n : ℝ))*(2 : ℝ)^((n : ℝ)*p)=1 := by
      rw [← Real.rpow_add (by norm_num : (0 : ℝ)<2)]
      rw [show -p*(n : ℝ)+(n : ℝ)*p=0 by ring,Real.rpow_zero]
    rw [hχZ]
    constructor
    · exact hone.symm.trans_le (mul_le_mul_of_nonneg_left hlo ht.le)
    · calc
        _ ≤ (2 : ℝ)^(-p*(n : ℝ))*(2 : ℝ)^((n : ℝ)*p-logBits c) :=
          mul_le_mul_of_nonneg_left hhi ht.le
        _ = K := by
          rw [sub_eq_add_neg,Real.rpow_add (by norm_num : (0 : ℝ)<2),
            ← mul_assoc,hone,one_mul]
  let q (H : ℕ) : ℝ := (2 : ℝ) ^ (-(|p|) * (H : ℝ))
  have hq (H : ℕ) : 0<q H := Real.rpow_pos_of_pos (by norm_num) _
  have hscale (w : List (Fin b)) (H : ℕ) (hw : w.length≤H) : q H≤S w := by
    change (2 : ℝ) ^ (-(|p|) * (H : ℝ)) ≤ (2 : ℝ) ^ (-p * (w.length : ℝ))
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
    calc
      -(|p|) * (H : ℝ) ≤ -(|p|) * (w.length : ℝ) :=
        mul_le_mul_of_nonpos_left (Nat.cast_le.mpr hw) (neg_nonpos.mpr (abs_nonneg p))
      _ ≤ -p * (w.length : ℝ) :=
        mul_le_mul_of_nonneg_right (neg_le_neg (le_abs_self p)) (Nat.cast_nonneg w.length)
  have hχconn (u v : List (Fin b)) :
      ∃ t : List (Fin b),t.length≤L ∧
        (C*q L)*χ u*χ v≤χ (u++t++v) := by
    obtain ⟨t,ht,h⟩ := hconn u v
    refine ⟨t,ht,?_⟩
    calc
      _ = ((S u*S v)*q L)*(C*ψ u*ψ v) := by
        change (C*q L)*(S u*ψ u)*(S v*ψ v)=_
        ring
      _ ≤ ((S u*S v)*S t)*(C*ψ u*ψ v) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hscale t L ht) (mul_nonneg (hs u).le (hs v).le))
          (mul_nonneg (mul_nonneg hC.le (hψ u)) (hψ v))
      _ ≤ ((S u*S v)*S t)*ψ (u++t++v) :=
        mul_le_mul_of_nonneg_left h (mul_nonneg (mul_nonneg (hs u).le (hs v).le) (hs t).le)
      _ = _ := by
        change _=S (u++t++v)*ψ (u++t++v)
        rw [hadd (u++t) v,hadd u t]
        ring
  have hχext (u : List (Fin b)) (k : ℕ) (hk : k≤2*L) :
      ∃ t : List (Fin b),t.length=k ∧ (E*q (2*L))*χ u≤χ (u++t) := by
    obtain ⟨t,ht,h⟩ := hext u k hk
    refine ⟨t,ht,?_⟩
    calc
      _ = (S u*q (2*L))*(E*ψ u) := by
        change (E*q (2*L))*(S u*ψ u)=_
        ring
      _ ≤ (S u*S t)*(E*ψ u) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hscale t (2*L) (ht.trans_le hk)) (hs u).le)
          (mul_nonneg hE.le (hψ u))
      _ ≤ (S u*S t)*ψ (u++t) :=
        mul_le_mul_of_nonneg_left h (mul_nonneg (hs u).le (hs t).le)
      _ = _ := by change _=S (u++t)*ψ (u++t); rw [hadd]
  obtain ⟨μ,a,B,ha,hB,hG⟩ := uniformPartition_exists_gibbsLaw χ hχ hχsub
    K (C*q L) (E*q (2*L)) hK (mul_pos hC (hq L)) (mul_pos hE (hq (2*L)))
    hχbounds L hχconn hχext
  refine ⟨p,hp,μ,a,B,ha,hB,?_⟩
  intro n w
  have H := hG n w
  change a*((2 : ℝ)^(-p*((List.ofFn w).length : ℝ))*ψ (List.ofFn w))≤μ.law n w ∧
    μ.law n w≤B*((2 : ℝ)^(-p*((List.ofFn w).length : ℝ))*ψ (List.ofFn w)) at H
  rw [List.length_ofFn,show -p*(n : ℝ)=-((n : ℝ)*p) by ring] at H
  simpa only [mul_assoc] using H

/-- The positive component pressure is defined without assigning a
real logarithm to the forbidden words. -/
def matrixComponentPressure {b d : ℕ} (M : WeightedEdges b d) (β : ℝ) : ℝ :=
  limsup (massPressureAtLength (matrixComponentMass M) β) atTop

/-- Each nonempty internally strongly connected weighted matrix
system with an outgoing edge at every state has a genuine Gibbs
cylinder law at every positive inverse temperature. -/
theorem matrixComponentPressure_gibbs {b d : ℕ} (M : WeightedEdges b d)
    (hd : 0<d)
    (hconn : ∀ p q : Fin d,∃ w : List (Fin b),0<matrixEntryMass M p w q)
    (hout : ∀ p : Fin d,∃ (a : Fin b) (q : Fin d),0<matrixEdgeMass M p a q)
    (β : ℝ) (hβ : 0<β) :
    Tendsto (massPressureAtLength (matrixComponentMass M) β) atTop
      (𝓝 (matrixComponentPressure M β)) ∧
    ∃ μ : BlockFamily (Fin b),∃ a B : ℝ,0<a ∧ 0<B ∧
      ∀ n (w : Fin n → Fin b),
        a*(2 : ℝ)^(-((n : ℝ)*matrixComponentPressure M β))*
          (matrixComponentMass M (List.ofFn w))^β≤μ.law n w ∧
        μ.law n w≤B*(2 : ℝ)^(-((n : ℝ)*matrixComponentPressure M β))*
          (matrixComponentMass M (List.ofFn w))^β := by
  let ψ (w : List (Fin b)) := (matrixComponentMass M w)^β
  obtain ⟨hψ,hzero,hsub,hZ,L,C,E,hC,hE,hc,he⟩ :=
    matrixComponentMass_power_suppliers M hd hconn hout β hβ
  obtain ⟨p,hp,μ,a,B,ha,hB,hG⟩ := connectingMass_exists_gibbsLaw ψ
    hψ hzero hsub hZ L C E hC hE hc he
  have ht : Tendsto (massPressureAtLength (matrixComponentMass M) β) atTop (𝓝 p) := hp
  have heq : matrixComponentPressure M β=p := ht.limsup_eq
  rw [heq]
  exact ⟨ht,μ,a,B,ha,hB,hG⟩

/-- An embedded cyclic component has pressure no larger than the
pressure of the complete ambient automaton. -/
theorem matrixComponentPressure_le_full {b d e : ℕ} (hb : 2≤b)
    (M : WeightedEdges b d) (hM : M.Complete)
    (N : WeightedEdges b e) (he : 0<e)
    (ι : Fin e ↪ Fin d)
    (hemb : ∀ p a q,matrixEdgeMass N p a q≤matrixEdgeMass M (ι p) a (ι q))
    (hconn : ∀ p q : Fin e,∃ w : List (Fin b),0<matrixEntryMass N p w q)
    (hout : ∀ p : Fin e,∃ (a : Fin b) (q : Fin e),0<matrixEdgeMass N p a q)
    (β : ℝ) (hβ : 0<β) :
    matrixComponentPressure N β≤wordPressure (M.energy .matrixProduct) β := by
  have hlim := (matrixComponentPressure_gibbs N he hconn hout β hβ).1
  have hfull := (energyPressure b hb (M.energy .matrixProduct) (matrixWordEnergy M hM)).1 β
  let ψ (w : List (Fin b)) := (matrixComponentMass N w)^β
  obtain ⟨_,_,_,hZ,_⟩ := matrixComponentMass_power_suppliers N he hconn hout β hβ
  apply le_of_tendsto_of_tendsto hlim hfull
  apply Eventually.of_forall
  intro n
  have H : connectingPartition ψ n≤wordPartition (M.energy .matrixProduct) β n := by
    unfold connectingPartition wordPartition
    apply Finset.sum_le_sum
    intro w _
    calc
      _ ≤ ((2 : ℝ)^(M.energy .matrixProduct (List.ofFn w)))^β :=
        Real.rpow_le_rpow (matrixComponentMass_nonneg N _)
          (matrixComponentMass_le_energy M hM N ι hemb _) hβ.le
      _ = _ := by rw [← Real.rpow_mul (by norm_num : (0 : ℝ)≤2),mul_comm (M.energy .matrixProduct (List.ofFn w)) β]
  have hl := div_le_div_of_nonneg_right (Real.log_le_log (hZ n) H)
    (Real.log_pos (by norm_num : (1 : ℝ)<2)).le
  exact div_le_div_of_nonneg_right hl (Nat.cast_nonneg n)

/-- When the full matrix system is complete, its normalized
component mass agrees with its frozen word energy at every word. -/
theorem matrixComponentMass_eq_fullEnergy {b d : ℕ} (M : WeightedEdges b d)
    (hM : M.Complete) (w : List (Fin b)) :
    matrixComponentMass M w=(2 : ℝ)^(M.energy .matrixProduct w) := by
  by_cases hw : w=[]
  · subst w
    rw [matrixComponentMass_nil]
    change (1 : ℝ)=(2 : ℝ)^(0 : ℝ)
    rw [Real.rpow_zero]
  · rw [matrixComponentMass_of_ne_nil M w hw,matrixMass_eq_energyExponential M hM w hw]

/-- Component pressure and full pressure agree when the entire
complete automaton is one connected component. -/
theorem matrixComponentPressure_eq_full {b d : ℕ} (M : WeightedEdges b d)
    (hM : M.Complete) (β : ℝ) :
    matrixComponentPressure M β=wordPressure (M.energy .matrixProduct) β := by
  unfold matrixComponentPressure wordPressure
  apply congrArg (fun f : ℕ → ℝ => limsup f atTop)
  funext n
  unfold massPressureAtLength pressureAtLength wordPartition
  have he : (∑ w : Fin n → Fin b,(matrixComponentMass M (List.ofFn w))^β) =
      ∑ w : Fin n → Fin b,(2 : ℝ)^(β*M.energy .matrixProduct (List.ofFn w)) := by
    apply Finset.sum_congr rfl
    intro w _
    rw [matrixComponentMass_eq_fullEnergy M hM,← Real.rpow_mul (by norm_num : (0 : ℝ)≤2),
      mul_comm (M.energy .matrixProduct (List.ofFn w)) β]
  rw [he]

/-- In a complete connected matrix system a single positive normal
temperature forces the whole positive ray to be normal. The
stationary Gibbs law at a smaller positive temperature is uniform,
so the component rigidity estimate forces the linear pressure. -/
theorem matrixConnected_positiveNormal_all {b d : ℕ} (hb : 2≤b)
    (M : WeightedEdges b d) (hM : M.Complete)
    (hconn : ∀ p q : Fin d,∃ w : List (Fin b),0<matrixEntryMass M p w q)
    (hout : ∀ p : Fin d,∃ (a : Fin b) (q : Fin d),0<matrixEdgeMass M p a q)
    (t : ℝ) (ht : 0<t) (htN : t∈normalTemperatures (M.energy .matrixProduct)) :
    ∀ s : ℝ,0<s → s∈normalTemperatures (M.energy .matrixProduct) := by
  let A := M.energy .matrixProduct
  have hA : IsWordEnergy A := matrixWordEnergy M hM
  have hd := matrixComplete_states_pos M hM
  let c := t/2
  have hc : 0<c := half_pos ht
  have hct : c<t := half_lt_self ht
  obtain ⟨μ₀,hU,_,huniq⟩ := normalTemperatures_positive_unique hb A hA c hc ⟨t,htN,hct⟩
  obtain ⟨_,_,_,_,hzero,_,hord⟩ := energyPressure b hb A hA
  have hcN : c∈normalTemperatures A := hord.out hzero htN ⟨hc.le,hct.le⟩
  obtain ⟨_,μ,a,B,ha,hB,hG⟩ := matrixComponentPressure_gibbs M hd hconn hout c hc
  have hp : matrixComponentPressure M c=wordPressure A c := matrixComponentPressure_eq_full M hM c
  have hμ : IsEnergyEquilibrium A c μ := by
    apply equilibrium_of_upperMassGibbs hb A hA c B hc hB (matrixComponentMass M)
      (matrixComponentMass_nonneg M) (fun w _ => (matrixComponentMass_eq_fullEnergy M hM w).le) μ
    intro n w
    have H := (hG n w).2
    rw [hp] at H
    exact H
  have hμU : IsUniformCylinderLaw μ := (huniq μ hμ).symm ▸ hU
  have hline : matrixComponentPressure M c=logBits b+c*uniformMeanEnergy A :=
    hp.trans hcN
  have hG' (w : List (Fin b)) :
      a*(2 : ℝ)^(-((w.length : ℝ)*(logBits b+c*uniformMeanEnergy A)))*
        (matrixComponentMass M w)^c≤((b : ℝ)^w.length)⁻¹ ∧
      ((b : ℝ)^w.length)⁻¹≤
        B*(2 : ℝ)^(-((w.length : ℝ)*(logBits b+c*uniformMeanEnergy A)))*
          (matrixComponentMass M w)^c := by
    have H := hG w.length w.get
    rw [List.ofFn_get,hμU w.length w.get,hline] at H
    exact H
  intro s hs
  have H := uniformMassGibbs_pressure hb (matrixComponentMass M)
    (matrixComponentMass_nonneg M) c (uniformMeanEnergy A) a B hc ha hB hG'
    s (matrixComponentPressure M s) hs (matrixComponentPressure_gibbs M hd hconn hout s hs).1
  exact (matrixComponentPressure_eq_full M hM s).symm.trans H

end
end Agafonov.Algthermo

#print axioms Agafonov.Algthermo.connectingMass_exists_gibbsLaw
#print axioms Agafonov.Algthermo.matrixComponentPressure_gibbs
#print axioms Agafonov.Algthermo.matrixComponentPressure_le_full
#print axioms Agafonov.Algthermo.matrixComponentMass_eq_fullEnergy
#print axioms Agafonov.Algthermo.matrixComponentPressure_eq_full
#print axioms Agafonov.Algthermo.matrixConnected_positiveNormal_all
