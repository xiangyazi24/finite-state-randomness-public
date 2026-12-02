import Agafonov.Algthermo.NormalPressureEquilibria
import Mathlib.Order.Filter.Finite
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Topology.Order.LeftRightNhds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Finite pressure envelopes and uniform Gibbs rigidity

At a finite positive endpoint, a finite collection of continuous
pressure branches cannot leave the uniform line if every branch
touching the line at that endpoint agrees with the line thereafter.
The Gibbs inequalities give a uniform wordwise energy bound whenever
the cylinder law is uniform.
-/

namespace Agafonov.Algthermo

open Filter Topology
open scoped BigOperators Classical
noncomputable section

/-- A finite continuous envelope leaving a line immediately to the
right of c has a touching branch that does not agree with the line
throughout the positive ray. -/
theorem finitePressureEnvelope_crossing {I : Type*} [Fintype I]
    (p : I → ℝ → ℝ) (P L : ℝ → ℝ) (c : ℝ) (hc : 0<c)
    (hP : P c=L c)
    (hcont : ∀ j, ContinuousAt (p j) c)
    (hLcont : ContinuousAt L c)
    (hle : ∀ j t, 0<t → p j t≤P t)
    (hmax : ∀ t, 0<t → ∃ j, p j t=P t)
    (hcross : ∀ t, c<t → L t<P t) :
    ∃ j, p j c=P c ∧ ∃ t>0,p j t≠L t := by
  by_cases hex : ∃ j, p j c=P c ∧ ∃ t>0,p j t≠L t
  · exact hex
  · exfalso
    have hnear (j : I) : ∀ᶠ t in 𝓝 c, 0<t → p j t≤L t := by
      by_cases hj : p j c=P c
      · apply Eventually.of_forall
        intro t ht
        by_cases h : p j t=L t
        · exact h.le
        · exact (hex ⟨j,hj,t,ht,h⟩).elim
      · have hjlt : p j c<L c := by
          rw [← hP]
          exact lt_of_le_of_ne (hle j c hc) hj
        have hstrict : ∀ᶠ t in 𝓝 c,p j t<L t :=
          Filter.Tendsto.eventually_lt (hcont j) hLcont hjlt
        exact hstrict.mono (fun _ h _ => h.le)
    have hall : ∀ᶠ t in 𝓝 c,∀ j : I,0<t → p j t≤L t :=
      Filter.eventually_all.mpr hnear
    have hright : ∀ᶠ t in 𝓝[Set.Ioi c] c,∀ j : I,0<t → p j t≤L t :=
      hall.filter_mono nhdsWithin_le_nhds
    have hmem : ∀ᶠ t in 𝓝[Set.Ioi c] c,t∈Set.Ioi c := self_mem_nhdsWithin
    obtain ⟨t,ht,htc⟩ := (hright.and hmem).exists
    have htpos : 0<t := hc.trans htc
    obtain ⟨j,hj⟩ := hmax t htpos
    have h := ht j htpos
    rw [hj] at h
    exact (not_lt_of_ge h) (hcross t htc)

/-- The greatest positive normal temperature is an immediate strict
crossing for the full pressure, by its already proved normal-line bound. -/
theorem positiveNormalEndpoint_crossing {b : ℕ} (hb : 2≤b)
    (A : List (Fin b) → ℝ) (hA : IsWordEnergy A)
    (c : ℝ) (hc : 0<c) (hgreat : IsGreatest (normalTemperatures A) c)
    {I : Type*} [Fintype I] (p : I→ℝ→ℝ)
    (hcont : ∀ j, ContinuousAt (p j) c)
    (hle : ∀ j t,0<t → p j t≤wordPressure A t)
    (hmax : ∀ t,0<t → ∃ j,p j t=wordPressure A t) :
    ∃ j,p j c=wordPressure A c ∧
      ∃ t>0,p j t≠logBits b+t*uniformMeanEnergy A := by
  let L : ℝ→ℝ := fun t => logBits b+t*uniformMeanEnergy A
  have hL : ContinuousAt L c :=
    continuous_const.continuousAt.add (continuous_id.continuousAt.mul continuous_const.continuousAt)
  apply finitePressureEnvelope_crossing p (wordPressure A) L c hc hgreat.1 hcont hL hle hmax
  intro t ht
  have hle' := (energyPressure b hb A hA).2.2.2.1 t
  apply lt_of_le_of_ne hle'
  intro he
  have htN : t∈normalTemperatures A := he.symm
  exact (not_le_of_gt ht) (hgreat.2 htN)

private theorem componentLog_mono {a c : ℝ} (ha : 0<a) (h : a≤c) :
    logBits a≤logBits c :=
  div_le_div_of_nonneg_right (Real.log_le_log ha h)
    (Real.log_pos (by norm_num : (1 : ℝ)<2)).le

private theorem componentLog_mul {a c : ℝ} (ha : 0<a) (hc : 0<c) :
    logBits (a*c)=logBits a+logBits c := by
  unfold logBits
  rw [Real.log_mul ha.ne' hc.ne',add_div]

private theorem componentLog_rpow {a : ℝ} (ha : 0<a) (r : ℝ) :
    logBits (a^r)=r*logBits a := by
  unfold logBits
  rw [Real.log_rpow ha,mul_div_assoc]

private theorem componentLog_two (r : ℝ) : logBits ((2 : ℝ)^r)=r := by
  rw [componentLog_rpow (by norm_num : (0 : ℝ)<2)]
  have he : logBits 2=1 := div_self (Real.log_pos (by norm_num : (1 : ℝ)<2)).ne'
  rw [he,mul_one]

/-- A uniform Gibbs law at positive inverse temperature forces the
component to accept every word and its log mass to stay within a
uniform additive constant of the affine energy. -/
theorem uniformGibbs_logMass_bound {b : ℕ} (hb : 2≤b)
    (ψ : List (Fin b)→ℝ) (hψ : ∀ w,0≤ψ w)
    (c m a B : ℝ) (hc : 0<c) (ha : 0<a) (hB : 0<B)
    (hG : ∀ w : List (Fin b),
      a*(2 : ℝ)^(-((w.length : ℝ)*(logBits b+c*m)))*(ψ w)^c ≤
        ((b : ℝ)^w.length)⁻¹ ∧
      ((b : ℝ)^w.length)⁻¹ ≤
        B*(2 : ℝ)^(-((w.length : ℝ)*(logBits b+c*m)))*(ψ w)^c) :
    (∀ w,0<ψ w) ∧
      ∀ w, |logBits (ψ w)-m*(w.length : ℝ)|≤
        (|logBits a|+|logBits B|)/c := by
  have hbR : (0 : ℝ)<b := Nat.cast_pos.mpr (by omega)
  have hp (w : List (Fin b)) : 0<ψ w := by
    by_cases hz : ψ w=0
    · have H := (hG w).2
      rw [hz,Real.zero_rpow hc.ne',mul_zero] at H
      exact ((not_le_of_gt (inv_pos.mpr (pow_pos hbR _))) H).elim
    · exact lt_of_le_of_ne (hψ w) (Ne.symm hz)
  refine ⟨hp,?_⟩
  intro w
  let n : ℝ := w.length
  let t := -(n*(logBits b+c*m))
  let u := logBits (ψ w)-m*n
  have ht : 0<(2 : ℝ)^t := Real.rpow_pos_of_pos (by norm_num) _
  have hs : 0<(ψ w)^c := Real.rpow_pos_of_pos (hp w) _
  have huni : 0<((b : ℝ)^w.length)⁻¹ := inv_pos.mpr (pow_pos hbR _)
  have hu : logBits (((b : ℝ)^w.length)⁻¹)=-n*logBits b := by
    unfold logBits
    rw [Real.log_inv,Real.log_pow]
    dsimp [n]
    ring
  have hlo := componentLog_mono (mul_pos (mul_pos ha ht) hs) (hG w).1
  have hhi := componentLog_mono huni (hG w).2
  change logBits (a*(2 : ℝ)^t*(ψ w)^c)≤_ at hlo
  change _≤logBits (B*(2 : ℝ)^t*(ψ w)^c) at hhi
  rw [componentLog_mul (mul_pos ha ht) hs,componentLog_mul ha ht,
    componentLog_two,componentLog_rpow (hp w),hu] at hlo
  rw [componentLog_mul (mul_pos hB ht) hs,componentLog_mul hB ht,
    componentLog_two,componentLog_rpow (hp w),hu] at hhi
  have hupper : c*u≤-logBits a := by
    calc
      c*u = (logBits a+t+c*logBits (ψ w))+n*logBits b-logBits a := by
        dsimp [u,t]; ring
      _ ≤ (-n*logBits b)+n*logBits b-logBits a :=
        sub_le_sub_right (add_le_add hlo (le_refl (n*logBits b))) (logBits a)
      _ = _ := by ring
  have hlower : -logBits B≤c*u := by
    calc
      -logBits B = -n*logBits b+n*logBits b-logBits B := by ring
      _ ≤ (logBits B+t+c*logBits (ψ w))+n*logBits b-logBits B :=
        sub_le_sub_right (add_le_add hhi (le_refl (n*logBits b))) (logBits B)
      _ = _ := by dsimp [u,t]; ring
  have habs : |c*u|≤|logBits a|+|logBits B| := by
    apply abs_le.mpr
    constructor
    · calc
        _ ≤ -|logBits B| := by
          rw [neg_add]
          exact add_le_of_nonpos_left (neg_nonpos.mpr (abs_nonneg _))
        _ ≤ -logBits B := neg_le_neg (le_abs_self _)
        _ ≤ _ := hlower
    · calc
        _ ≤ -logBits a := hupper
        _ ≤ |logBits a| := neg_le_abs _
        _ ≤ _ := le_add_of_nonneg_right (abs_nonneg _)
  rw [abs_mul,abs_of_pos hc] at habs
  change |u|≤_
  apply (le_div_iff₀ hc).2
  rw [mul_comm]
  exact habs

/-- An energy with a uniformly bounded deviation from a linear
word-length energy has the corresponding linear pressure whenever
its finite pressure limit exists. -/
theorem pressureLimit_of_uniformDeviation {b : ℕ} (hb : 2≤b)
    (A : List (Fin b)→ℝ) (m C β p : ℝ) (hβ : 0≤β)
    (hC : ∀ w, |A w-m*(w.length : ℝ)|≤C)
    (hp : Tendsto (pressureAtLength A β) atTop (𝓝 p)) :
    p=logBits b+β*m := by
  have hbR : (0 : ℝ)<b := Nat.cast_pos.mpr (by omega)
  let L := logBits b+β*m
  have hbound (n : ℕ) :
      (b : ℝ)^n*(2 : ℝ)^(β*(m*(n : ℝ)-C))≤wordPartition A β n ∧
      wordPartition A β n≤(b : ℝ)^n*(2 : ℝ)^(β*(m*(n : ℝ)+C)) := by
    have hterm (w : Fin n→Fin b) :
        m*(n : ℝ)-C≤A (List.ofFn w) ∧ A (List.ofFn w)≤m*(n : ℝ)+C := by
      have h := abs_le.mp (hC (List.ofFn w))
      simp only [List.length_ofFn] at h
      constructor
      · calc
          _ = -C+m*(n : ℝ) := by ring
          _ ≤ (A (List.ofFn w)-m*(n : ℝ))+m*(n : ℝ) :=
            add_le_add h.1 (le_refl (m*(n : ℝ)))
          _ = _ := by ring
      · calc
          _ = (A (List.ofFn w)-m*(n : ℝ))+m*(n : ℝ) := by ring
          _ ≤ C+m*(n : ℝ) := add_le_add h.2 (le_refl (m*(n : ℝ)))
          _ = _ := by ring
    constructor
    · unfold wordPartition
      calc
        _ = ∑ _w : Fin n→Fin b,(2 : ℝ)^(β*(m*(n : ℝ)-C)) := by simp [nsmul_eq_mul]
        _ ≤ _ := Finset.sum_le_sum (fun w _ =>
          Real.rpow_le_rpow_of_exponent_le (by norm_num)
            (mul_le_mul_of_nonneg_left (hterm w).1 hβ))
    · unfold wordPartition
      calc
        _ ≤ ∑ _w : Fin n→Fin b,(2 : ℝ)^(β*(m*(n : ℝ)+C)) :=
          Finset.sum_le_sum (fun w _ =>
            Real.rpow_le_rpow_of_exponent_le (by norm_num)
              (mul_le_mul_of_nonneg_left (hterm w).2 hβ))
        _ = _ := by simp [nsmul_eq_mul]
  have hlogpow (n : ℕ) : logBits ((b : ℝ)^n)=(n : ℝ)*logBits b := by
    unfold logBits
    rw [Real.log_pow,mul_div_assoc]
  have hfinite : ∀ᶠ n : ℕ in atTop,
      L-β*C/(n : ℝ)≤pressureAtLength A β n ∧
      pressureAtLength A β n≤L+β*C/(n : ℝ) := by
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    have hnR : (0 : ℝ)<n := Nat.cast_pos.mpr (by omega)
    obtain ⟨hl,hu⟩ := hbound n
    have hpos := mul_pos (pow_pos hbR n)
      (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ)<2) (β*(m*(n : ℝ)-C)))
    have hl' := componentLog_mono hpos hl
    have hu' := componentLog_mono (hpos.trans_le hl) hu
    rw [componentLog_mul (pow_pos hbR n) (Real.rpow_pos_of_pos (by norm_num) _),
      hlogpow,componentLog_two] at hl'
    rw [componentLog_mul (pow_pos hbR n) (Real.rpow_pos_of_pos (by norm_num) _),
      hlogpow,componentLog_two] at hu'
    unfold pressureAtLength
    constructor
    · apply (le_div_iff₀ hnR).2
      calc
        _ = (n : ℝ)*logBits b+β*(m*(n : ℝ)-C) := by
          dsimp [L]
          field_simp [hnR.ne']; ring
        _ ≤ _ := hl'
    · apply (div_le_iff₀ hnR).2
      calc
        _ ≤ (n : ℝ)*logBits b+β*(m*(n : ℝ)+C) := hu'
        _ = _ := by
          dsimp [L]
          field_simp [hnR.ne']; ring
  have hinv := tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have herr : Tendsto (fun n : ℕ => β*C/(n : ℝ)) atTop (𝓝 0) := by
    simpa only [Function.comp_apply,div_eq_mul_inv,mul_zero] using hinv.const_mul (β*C)
  have hlow : Tendsto (fun n : ℕ => L-β*C/(n : ℝ)) atTop (𝓝 L) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x:=L)).sub herr
  have hupp : Tendsto (fun n : ℕ => L+β*C/(n : ℝ)) atTop (𝓝 L) := by
    simpa only [add_zero] using (tendsto_const_nhds (x:=L)).add herr
  exact le_antisymm (le_of_tendsto_of_tendsto hp hupp (hfinite.mono (fun _ h=>h.2)))
    (le_of_tendsto_of_tendsto hlow hp (hfinite.mono (fun _ h=>h.1)))

end
end Agafonov.Algthermo

#print axioms Agafonov.Algthermo.finitePressureEnvelope_crossing
#print axioms Agafonov.Algthermo.positiveNormalEndpoint_crossing
#print axioms Agafonov.Algthermo.uniformGibbs_logMass_bound
#print axioms Agafonov.Algthermo.pressureLimit_of_uniformDeviation
