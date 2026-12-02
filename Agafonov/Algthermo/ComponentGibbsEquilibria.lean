import Agafonov.Algthermo.PressureComponentEnvelope
import Agafonov.Algthermo.EquilibriumApproximation
import Agafonov.Algthermo.MatrixConnectingMass
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Gibbs cylinder bounds and component pressure

An upper Gibbs estimate at the full pressure implies equilibrium.
A two-sided Gibbs estimate for a uniform law forces its component
pressure to follow the normal line. These facts transfer a component
pressure crossing to a nonuniform equilibrium at a positive endpoint.
-/

namespace Agafonov.Algthermo

open Filter Topology
open scoped BigOperators
noncomputable section

private theorem two_rpow_logMass (x : ℝ) (hx : 0<x) :
    (2 : ℝ)^logBits x=x := by
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ)<2)]
  unfold logBits
  rw [mul_comm,div_mul_cancel₀ _ (Real.log_pos (by norm_num : (1 : ℝ)<2)).ne',
    Real.exp_log hx]

/-- At nonempty words the exponential of the normalized matrix
energy is the original all-endpoints mass. -/
theorem matrixMass_eq_energyExponential {b d : ℕ} (M : WeightedEdges b d)
    (hM : M.Complete) (w : List (Fin b)) (hw : w≠[]) :
    matrixMass M w=(2 : ℝ)^(M.energy .matrixProduct w) := by
  cases w with
  | nil => exact (hw rfl).elim
  | cons a w =>
      have he : M.energy .matrixProduct (a::w)=logBits (matrixMass M (a::w)) := by
        simp only [WeightedEdges.energy,List.isEmpty_cons,Bool.false_eq_true,if_false,
          matrixRunSize_eq_logMass]
      rw [he,two_rpow_logMass _ (matrixMass_pos M hM _)]

/-- The upper Gibbs bound of a component at the full pressure
already certifies equilibrium for the full energy. No logarithm
of a forbidden component word is required. -/
theorem equilibrium_of_upperMassGibbs {b : ℕ} (hb : 2≤b)
    (A : List (Fin b) → ℝ) (hA : IsWordEnergy A)
    (β B : ℝ) (hβ : 0<β) (hB : 0<B)
    (ψ : List (Fin b) → ℝ) (hψ : ∀ w,0≤ψ w)
    (hdom : ∀ w : List (Fin b),w≠[] → ψ w≤(2 : ℝ)^(A w))
    (μ : BlockFamily (Fin b))
    (hG : ∀ n (w : Fin n→Fin b), μ.law n w≤
      B*(2 : ℝ)^(-((n : ℝ)*wordPressure A β))*(ψ (List.ofFn w))^β) :
    IsEnergyEquilibrium A β μ := by
  let p := wordPressure A β
  let l := Real.log (2 : ℝ)
  have hl : 0<l := Real.log_pos (by norm_num)
  have hblock (n : ℕ) (hn : 0<n) :
      p-logBits B/(n : ℝ)≤blockFreeEnergy A β μ n := by
    have hnR : (0 : ℝ)<n := Nat.cast_pos.mpr hn
    have hpoint (w : Fin n→Fin b) :
        μ.law n w*((n : ℝ)*p*l-Real.log B)≤
          Real.negMulLog (μ.law n w) +
            (β*l)*(μ.law n w*A (List.ofFn w)) := by
      by_cases hz : μ.law n w=0
      · rw [hz]
        simp
      · have hpos : 0<μ.law n w :=
          lt_of_le_of_ne (μ.nonneg n w) (fun h => hz h.symm)
        have hword : List.ofFn w≠[] := by
          intro he
          have H := congrArg List.length he
          have hz' : n=0 := by simpa only [List.length_ofFn,List.length_nil] using H
          omega
        have hpow : (ψ (List.ofFn w))^β≤(2 : ℝ)^(β*A (List.ofFn w)) := by
          calc
            _ ≤ ((2 : ℝ)^A (List.ofFn w))^β :=
              Real.rpow_le_rpow (hψ _) (hdom _ hword) hβ.le
            _ = _ := by rw [← Real.rpow_mul (by norm_num : (0 : ℝ)≤2),mul_comm (A (List.ofFn w)) β]
        have hscale : 0<B*(2 : ℝ)^(-((n : ℝ)*p)) :=
          mul_pos hB (Real.rpow_pos_of_pos (by norm_num) _)
        have hmass : μ.law n w≤
            B*(2 : ℝ)^(-((n : ℝ)*p))*(2 : ℝ)^(β*A (List.ofFn w)) :=
          (hG n w).trans (mul_le_mul_of_nonneg_left hpow hscale.le)
        have hlog := Real.log_le_log hpos hmass
        rw [Real.log_mul hscale.ne'
            (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ)<2) _).ne',
          Real.log_mul hB.ne' (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ)<2) _).ne',
          Real.log_rpow (by norm_num : (0 : ℝ)<2) (-((n : ℝ)*p)),
          Real.log_rpow (by norm_num : (0 : ℝ)<2) (β*A (List.ofFn w))] at hlog
        change Real.log (μ.law n w)≤
          Real.log B + (-((n : ℝ)*p))*l + (β*A (List.ofFn w))*l at hlog
        have hneg :
            (n : ℝ)*p*l-Real.log B-(β*A (List.ofFn w))*l≤
              -Real.log (μ.law n w) := by
          calc
            _ = -(Real.log B+(-((n : ℝ)*p))*l+(β*A (List.ofFn w))*l) := by ring
            _ ≤ _ := neg_le_neg hlog
        have hmul := mul_le_mul_of_nonneg_left hneg (μ.nonneg n w)
        calc
          _ = μ.law n w*((n : ℝ)*p*l-Real.log B-(β*A (List.ofFn w))*l) +
                (β*l)*(μ.law n w*A (List.ofFn w)) := by ring
          _ ≤ μ.law n w*(-Real.log (μ.law n w)) +
                (β*l)*(μ.law n w*A (List.ofFn w)) :=
            add_le_add hmul le_rfl
          _ = _ := by unfold Real.negMulLog; ring
    have H :
        (n : ℝ)*p*l-Real.log B≤
          μ.blockEntropy n+(β*l)*(∑ w : Fin n→Fin b, μ.law n w*A (List.ofFn w)) := by
      calc
        _ = ∑ w : Fin n→Fin b, μ.law n w*((n : ℝ)*p*l-Real.log B) := by
          rw [← Finset.sum_mul,μ.normalized,one_mul]
        _ ≤ ∑ w : Fin n→Fin b,
            (Real.negMulLog (μ.law n w)+(β*l)*(μ.law n w*A (List.ofFn w))) :=
          Finset.sum_le_sum (fun w _ => hpoint w)
        _ = _ := by
          unfold BlockFamily.blockEntropy finiteLawEntropy
          rw [Finset.sum_add_distrib,← Finset.mul_sum]
    calc
      _ = ((n : ℝ)*p*l-Real.log B)/((n : ℝ)*l) := by
        change p-(Real.log B/l)/(n : ℝ)=_
        have hcancel : (n : ℝ)*p*l/((n : ℝ)*l)=p := by
          calc
            _ = p*((n : ℝ)*l)/((n : ℝ)*l) := by ring
            _ = p := mul_div_cancel_right₀ _ (mul_ne_zero hnR.ne' hl.ne')
        rw [div_div,mul_comm l (n : ℝ),sub_div,hcancel]
      _ ≤ (μ.blockEntropy n+(β*l)*(∑ w : Fin n→Fin b,
          μ.law n w*A (List.ofFn w)))/((n : ℝ)*l) :=
        div_le_div_of_nonneg_right H (mul_nonneg hnR.le hl.le)
      _ = _ := by
        unfold blockFreeEnergy blockMeanEnergy
        let S := ∑ w : Fin n→Fin b, μ.law n w*A (List.ofFn w)
        change (μ.blockEntropy n+(β*l)*S)/((n : ℝ)*l) =
          (μ.blockEntropy n/(n : ℝ))/l+β*(S/(n : ℝ))
        have hcancel : (β*l)*S/((n : ℝ)*l)=β*(S/(n : ℝ)) := by
          calc
            _ = (β*S)*l/((n : ℝ)*l) := by ring
            _ = (β*S)/(n : ℝ) := mul_div_mul_right _ _ hl.ne'
            _ = _ := mul_div_assoc β S (n : ℝ)
        rw [add_div,div_div,hcancel]
  have hinv := tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have herr : Tendsto (fun n : ℕ => logBits B/(n : ℝ)) atTop (𝓝 0) := by
    simpa only [Function.comp_apply,div_eq_mul_inv,mul_zero] using
      hinv.const_mul (logBits B)
  have hleft : Tendsto (fun n : ℕ => p-logBits B/(n : ℝ)) atTop (𝓝 p) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x:=p)).sub herr
  have hle := le_of_tendsto_of_tendsto hleft (blockFreeEnergy_tendsto A hA β μ)
    ((eventually_ge_atTop (1 : ℕ)).mono (fun n hn => hblock n hn))
  exact le_antisymm (stationaryVariational_bound hb A hA μ β) hle

/-- Finite pressure computed directly from a nonnegative word
mass. A zero component mass contributes zero at positive temperature. -/
def massPressureAtLength {b : ℕ} (ψ : List (Fin b)→ℝ) (β : ℝ) (n : ℕ) : ℝ :=
  logBits (∑ w : Fin n→Fin b, (ψ (List.ofFn w))^β)/(n : ℝ)

/-- A uniform cylinder law with both Gibbs bounds forces the
component pressure to equal the normal line at every positive
temperature at which its pressure limit exists. -/
theorem uniformMassGibbs_pressure {b : ℕ} (hb : 2≤b)
    (ψ : List (Fin b)→ℝ) (hψ : ∀ w,0≤ψ w)
    (c m a B : ℝ) (hc : 0<c) (ha : 0<a) (hB : 0<B)
    (hG : ∀ w : List (Fin b),
      a*(2 : ℝ)^(-((w.length : ℝ)*(logBits b+c*m)))*(ψ w)^c≤
        ((b : ℝ)^w.length)⁻¹ ∧
      ((b : ℝ)^w.length)⁻¹≤
        B*(2 : ℝ)^(-((w.length : ℝ)*(logBits b+c*m)))*(ψ w)^c)
    (t p : ℝ) (ht : 0<t)
    (hp : Tendsto (massPressureAtLength ψ t) atTop (𝓝 p)) :
    p=logBits b+t*m := by
  obtain ⟨hpos,hdev⟩ := uniformGibbs_logMass_bound hb ψ hψ c m a B hc ha hB hG
  let A (w : List (Fin b)) := logBits (ψ w)
  have he : pressureAtLength A t=massPressureAtLength ψ t := by
    funext n
    unfold pressureAtLength wordPartition massPressureAtLength
    have hsum : (∑ w : Fin n→Fin b, (2 : ℝ)^(t*A (List.ofFn w))) =
        ∑ w : Fin n→Fin b, (ψ (List.ofFn w))^t := by
      apply Finset.sum_congr rfl
      intro w _
      change (2 : ℝ)^(t*logBits (ψ (List.ofFn w)))=_
      rw [mul_comm t,Real.rpow_mul (by norm_num : (0 : ℝ)≤2),
        two_rpow_logMass _ (hpos _)]
    rw [hsum]
  exact pressureLimit_of_uniformDeviation hb A m
    ((|logBits a|+|logBits B|)/c) t p ht.le hdev (by rw [he]; exact hp)

/-- A finite family of component masses, each with an actual Gibbs
cylinder law, supplies a nonuniform equilibrium at any finite
positive endpoint where its pressure envelope is the full pressure. -/
theorem normalEndpoint_of_massGibbs_envelope {b : ℕ} (hb : 2≤b)
    (A : List (Fin b)→ℝ) (hA : IsWordEnergy A)
    {I : Type*} [Fintype I] (ψ : I→List (Fin b)→ℝ)
    (p : I→ℝ→ℝ)
    (hnonneg : ∀ i w,0≤ψ i w)
    (hdom : ∀ i (w : List (Fin b)),w≠[] → ψ i w≤(2 : ℝ)^(A w))
    (hlim : ∀ i t,0<t → Tendsto (massPressureAtLength (ψ i) t) atTop (𝓝 (p i t)))
    (hle : ∀ i t,0<t → p i t≤wordPressure A t)
    (hmax : ∀ t,0<t → ∃ i,p i t=wordPressure A t)
    (c : ℝ) (hc : 0<c) (hgreat : IsGreatest (normalTemperatures A) c)
    (hcont : ∀ i,ContinuousAt (p i) c)
    (hgibbs : ∀ i, ∃ μ : BlockFamily (Fin b), ∃ a B : ℝ,0<a ∧ 0<B ∧
      ∀ n (w : Fin n→Fin b),
        a*(2 : ℝ)^(-((n : ℝ)*p i c))*(ψ i (List.ofFn w))^c≤μ.law n w ∧
        μ.law n w≤B*(2 : ℝ)^(-((n : ℝ)*p i c))*(ψ i (List.ofFn w))^c) :
    HasDerivWithinAt (wordPressure A) (uniformMeanEnergy A) (Set.Iic c) c ∧
      (∃ r : ℝ,uniformMeanEnergy A<r ∧
        HasDerivWithinAt (wordPressure A) r (Set.Ici c) c) ∧
      ∃ μ,IsEnergyEquilibrium A c μ ∧ ¬IsUniformCylinderLaw μ ∧
        μ.entropyRate/Real.log 2<logBits b := by
  obtain ⟨i,hi,t,ht,hdiff⟩ :=
    positiveNormalEndpoint_crossing hb A hA c hc hgreat p hcont hle hmax
  obtain ⟨μ,a,B,ha,hB,hG⟩ := hgibbs i
  have hμ : IsEnergyEquilibrium A c μ := by
    apply equilibrium_of_upperMassGibbs hb A hA c B hc hB
      (ψ i) (hnonneg i) (hdom i) μ
    intro n w
    have H := (hG n w).2
    rw [hi] at H
    exact H
  have hnu : ¬IsUniformCylinderLaw μ := by
    intro hU
    have hline : p i c=logBits b+c*uniformMeanEnergy A :=
      hi.trans hgreat.1
    have hG' (w : List (Fin b)) :
        a*(2 : ℝ)^(-((w.length : ℝ)*(logBits b+c*uniformMeanEnergy A)))*(ψ i w)^c≤
          ((b : ℝ)^w.length)⁻¹ ∧
        ((b : ℝ)^w.length)⁻¹≤
          B*(2 : ℝ)^(-((w.length : ℝ)*(logBits b+c*uniformMeanEnergy A)))*(ψ i w)^c := by
      have H := hG w.length w.get
      rw [List.ofFn_get,hU w.length w.get,hline] at H
      exact H
    have he := uniformMassGibbs_pressure hb (ψ i) (hnonneg i) c
      (uniformMeanEnergy A) a B hc ha hB hG' t (p i t) ht (hlim i t ht)
    exact hdiff he
  exact normalEndpoint_of_nonuniformEquilibrium hb A hA c hc hgreat μ hμ hnu

end
end Agafonov.Algthermo

#print axioms Agafonov.Algthermo.matrixMass_eq_energyExponential
#print axioms Agafonov.Algthermo.equilibrium_of_upperMassGibbs
#print axioms Agafonov.Algthermo.uniformMassGibbs_pressure
#print axioms Agafonov.Algthermo.normalEndpoint_of_massGibbs_envelope
