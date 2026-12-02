import Agafonov.Algthermo.EquilibriumDimension
import Agafonov.Kamae1973.BlockEntropyRatios
import Agafonov.Kamae1973.FiniteEntropy
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Topology.Order.Monotone
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Equilibria on the uniform pressure line

Closedness and order-connectedness classify the positive part of the
normal-temperature set. Gibbs' strict entropy inequality gives uniqueness
in its interior, and identifies the energy excess and right derivative
at an endpoint carrying a nonuniform maximizing equilibrium.
-/

namespace Agafonov.Algthermo

open Filter Topology
open scoped BigOperators Classical
noncomputable section

/-- Uniform iid cylinders form a stationary block family. -/
def uniformCylinders (b : ℕ) (hb : 0<b) : BlockFamily (Fin b) where
  law n _ := ((b : ℝ)^n)⁻¹
  nonneg n _ := inv_nonneg.mpr (pow_nonneg (Nat.cast_nonneg _) n)
  normalized n := by
    have h : (b : ℝ)≠0 := Nat.cast_ne_zero.mpr hb.ne'
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fun,
      Fintype.card_fin,nsmul_eq_mul,Nat.cast_pow]
    exact mul_inv_cancel₀ (pow_ne_zero n h)
  prefix_consistent n _ := by
    have h : (b : ℝ)≠0 := Nat.cast_ne_zero.mpr hb.ne'
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,pow_succ]
    rw [mul_inv_rev,← mul_assoc,mul_inv_cancel₀ h,one_mul]
  shift_invariant n _ := by
    have h : (b : ℝ)≠0 := Nat.cast_ne_zero.mpr hb.ne'
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,pow_succ]
    rw [mul_inv_rev,← mul_assoc,mul_inv_cancel₀ h,one_mul]

theorem uniformCylinders_uniform (b : ℕ) (hb : 0<b) :
    IsUniformCylinderLaw (uniformCylinders b hb) :=
  fun _ _ => rfl

/-- Uniform cylinder laws are uniquely specified by all their
finite-dimensional laws. -/
theorem uniformCylinders_unique {b : ℕ} (hb : 0<b)
    (μ : BlockFamily (Fin b)) (hμ : IsUniformCylinderLaw μ) :
    μ=uniformCylinders b hb := by
  have h : μ.law = (uniformCylinders b hb).law := by
    funext n w
    exact hμ n w
  cases μ
  generalize uniformCylinders b hb = ν at h ⊢
  cases ν
  cases h
  rfl

/-- The sum of scalar Gibbs gaps against the uniform law is exactly
the deficit from maximum block entropy. -/
theorem uniformBlockEntropy_gap {b : ℕ} (hb : 0<b)
    (μ : BlockFamily (Fin b)) (n : ℕ) :
    (n : ℝ)*Real.log b - μ.blockEntropy n =
      ∑ w : Fin n → Fin b,
        (μ.law n w * (Real.log (μ.law n w) -
          Real.log (((b : ℝ)^n)⁻¹)) -
          (μ.law n w - ((b : ℝ)^n)⁻¹)) := by
  have hsum : (∑ _w : Fin n → Fin b, ((b : ℝ)^n)⁻¹)=1 :=
    (uniformCylinders b hb).normalized n
  rw [Finset.sum_sub_distrib,Finset.sum_sub_distrib,μ.normalized n,hsum,sub_self,sub_zero]
  simp only [mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,μ.normalized n,one_mul,
    Real.log_inv,Real.log_pow]
  simp only [BlockFamily.blockEntropy, finiteLawEntropy, Real.negMulLog,
    neg_mul, Finset.sum_neg_distrib]
  ring

/-- No stationary block law has more than the uniform block entropy. -/
theorem blockEntropy_le_uniform {b : ℕ} (hb : 0<b)
    (μ : BlockFamily (Fin b)) (n : ℕ) :
    μ.blockEntropy n≤(n : ℝ)*Real.log b := by
  apply sub_nonneg.mp
  rw [uniformBlockEntropy_gap hb μ n]
  apply Finset.sum_nonneg
  intro w _
  have hq : 0<((b : ℝ)^n)⁻¹ :=
    inv_pos.mpr (pow_pos (Nat.cast_pos.mpr hb) n)
  exact Agafonov.gibbsGap_nonneg (μ.nonneg n w) hq.le (fun _ => hq)

/-- If a finite block has a nonuniform cylinder, its entropy is
strictly below the uniform entropy. -/
theorem blockEntropy_lt_uniform_of_ne {b : ℕ} (hb : 0<b)
    (μ : BlockFamily (Fin b)) (n : ℕ) (w : Fin n → Fin b)
    (hw : μ.law n w≠((b : ℝ)^n)⁻¹) :
    μ.blockEntropy n<(n : ℝ)*Real.log b := by
  apply sub_pos.mp
  rw [uniformBlockEntropy_gap hb μ n]
  have hq : 0<((b : ℝ)^n)⁻¹ :=
    inv_pos.mpr (pow_pos (Nat.cast_pos.mpr hb) n)
  have hpos := Agafonov.gibbsGap_pos_of_ne (μ.nonneg n w) hq.le
    (fun _ => hq) hw
  exact hpos.trans_le (Finset.single_le_sum
    (fun v _ => Agafonov.gibbsGap_nonneg (μ.nonneg n v) hq.le (fun _ => hq))
    (Finset.mem_univ w))

/-- A zero-length cylinder has mass one, by normalization on the
singleton empty-word type. -/
theorem emptyCylinder_mass {b : ℕ} (μ : BlockFamily (Fin b))
    (w : Fin 0 → Fin b) : μ.law 0 w=1 := by
  calc
    μ.law 0 w = ∑ v : Fin 0 → Fin b, μ.law 0 v :=
      (Finset.sum_eq_single (s := Finset.univ) (f := μ.law 0) w
        (fun v _ hv => (hv (Subsingleton.elim v w)).elim)
        (fun hw => (hw (Finset.mem_univ w)).elim)).symm
    _ = 1 := μ.normalized 0

/-- A stationary law with any nonuniform cylinder has strictly
smaller entropy rate than the full alphabet entropy. -/
theorem entropyRate_lt_uniform_of_not_uniform {b : ℕ} (hb : 0<b)
    (μ : BlockFamily (Fin b)) (hμ : ¬IsUniformCylinderLaw μ) :
    μ.entropyRate<Real.log b := by
  unfold IsUniformCylinderLaw at hμ
  obtain ⟨n,hn⟩ := not_forall.mp hμ
  obtain ⟨w,hw⟩ := not_forall.mp hn
  have hnpos : 0<n := by
    by_cases hz : n=0
    · subst n
      rw [emptyCylinder_mass μ w,pow_zero,inv_one] at hw
      exact (hw rfl).elim
    · exact Nat.pos_of_ne_zero hz
  have hnR : (0 : ℝ)<n := Nat.cast_pos.mpr hnpos
  calc
    _ ≤ μ.blockEntropy n/(n : ℝ) :=
      Kamae1973.entropyRate_le_blockRatio μ hnpos
    _ < _ := (div_lt_iff₀ hnR).2 (by
      rw [mul_comm]
      exact blockEntropy_lt_uniform_of_ne hb μ n w hw)

theorem entropyRate_le_uniform {b : ℕ} (hb : 0<b)
    (μ : BlockFamily (Fin b)) : μ.entropyRate≤Real.log b := by
  calc
    _ ≤ μ.blockEntropy 1 := by
      simpa only [Nat.cast_one,div_one] using Kamae1973.entropyRate_le_blockRatio μ Nat.one_pos
    _ ≤ _ := by
      simpa only [Nat.cast_one,one_mul] using blockEntropy_le_uniform hb μ 1

/-- The entropy rate of an exactly uniform cylinder family reaches
the full alphabet entropy. -/
theorem entropyRate_eq_uniform {b : ℕ} (hb : 0<b)
    (μ : BlockFamily (Fin b)) (hμ : IsUniformCylinderLaw μ) :
    μ.entropyRate=Real.log b := by
  have he (n : ℕ) : μ.blockEntropy n=(n : ℝ)*Real.log b := by
    have h := uniformBlockEntropy_gap hb μ n
    simp only [hμ n,sub_self,mul_zero,Finset.sum_const_zero] at h
    exact (sub_eq_zero.mp h).symm
  have he' : (fun k : ℕ => μ.blockEntropy (k+1)/((k+1 : ℕ) : ℝ)) =
      fun _ => Real.log (b : ℝ) := by
    funext k
    rw [he,mul_comm,mul_div_cancel_right₀ _ (by positivity)]
  unfold BlockFamily.entropyRate
  rw [he']
  simp only [ciInf_const]

/-- Under uniform cylinders the stationary energy limit is the
uniform mean energy of the word-energy definition. -/
theorem uniformCylinders_meanEnergy {b : ℕ} (hb : 2≤b)
    (A : List (Fin b) → ℝ) (hA : IsWordEnergy A)
    (μ : BlockFamily (Fin b)) (hμ : IsUniformCylinderLaw μ) :
    lawMeanEnergy A μ=uniformMeanEnergy A := by
  have ht := stationaryWordEnergy_tendsto A hA μ
  change Tendsto (fun n : ℕ =>
    (∑ w : Fin n → Fin b, μ.law n w*A (List.ofFn w))/(n : ℝ))
    atTop (𝓝 (lawMeanEnergy A μ)) at ht
  have he : (fun n : ℕ =>
    (∑ w : Fin n → Fin b, μ.law n w*A (List.ofFn w))/(n : ℝ)) =
      uniformEnergyAtLength A := by
    funext n
    unfold uniformEnergyAtLength
    simp_rw [hμ n]
    rw [← Finset.mul_sum]
    ring
  rw [he] at ht
  exact tendsto_nhds_unique ht (energyPressure b hb A hA).2.1

/-- Normal-temperature membership is equivalent to equilibrium of the
actual uniform stationary law. -/
theorem uniformCylinders_equilibrium_iff {b : ℕ} (hb : 2≤b)
    (A : List (Fin b) → ℝ) (hA : IsWordEnergy A)
    (t : ℝ) :
    IsEnergyEquilibrium A t (uniformCylinders b (by omega)) ↔
      t ∈ normalTemperatures A := by
  let μ := uniformCylinders b (by omega)
  have hμ : IsUniformCylinderLaw μ := uniformCylinders_uniform _ _
  change μ.entropyRate/Real.log 2+t*lawMeanEnergy A μ=wordPressure A t ↔
    wordPressure A t=logBits b+t*uniformMeanEnergy A
  rw [entropyRate_eq_uniform (by omega) μ hμ,uniformCylinders_meanEnergy hb A hA μ hμ]
  exact ⟨Eq.symm,Eq.symm⟩

/-- The positive part of a closed order-connected normal set
containing zero has one of the three shapes in the frozen contract. -/
theorem normalTemperatures_positive_shape {b : ℕ} (hb : 2≤b)
    (A : List (Fin b) → ℝ) (hA : IsWordEnergy A) :
    normalTemperatures A ∩ Set.Ioi 0=∅ ∨
      (∃ c : ℝ, 0<c ∧ normalTemperatures A ∩ Set.Ioi 0=Set.Ioc 0 c) ∨
      normalTemperatures A ∩ Set.Ioi 0=Set.Ioi 0 := by
  let N := normalTemperatures A
  obtain ⟨_,_,_,_,hzero,hclosed,hconnected⟩ := energyPressure b hb A hA
  change N ∩ Set.Ioi 0=∅ ∨ (∃ c : ℝ,0<c ∧ N ∩ Set.Ioi 0=Set.Ioc 0 c) ∨
    N ∩ Set.Ioi 0=Set.Ioi 0
  by_cases hpos : (N ∩ Set.Ioi 0).Nonempty
  · obtain ⟨a,ha,hapos⟩ := hpos
    by_cases hbounded : BddAbove N
    · let c := sSup N
      have hc : c∈N := hclosed.csSup_mem ⟨0,hzero⟩ hbounded
      have hgreat (t : ℝ) (ht : t∈N) : t≤c := le_csSup hbounded ht
      have hcpos : 0<c := hapos.trans_le (hgreat a ha)
      refine Or.inr (Or.inl ⟨c,hcpos,?_⟩)
      ext t
      constructor
      · rintro ⟨ht,hp⟩
        exact ⟨hp,hgreat t ht⟩
      · rintro ⟨hp,ht⟩
        exact ⟨hconnected.out hzero hc ⟨hp.le,ht⟩,hp⟩
    · refine Or.inr (Or.inr ?_)
      ext t
      constructor
      · exact fun ht => ht.2
      · intro ht
        have hex : ∃ a∈N,t<a := by
          by_cases h : ∃ a∈N,t<a
          · exact h
          · exfalso
            apply hbounded
            refine ⟨t,fun a ha => le_of_not_gt (fun hlt => h ⟨a,ha,hlt⟩)⟩
        obtain ⟨c,hc,htc⟩ := hex
        exact ⟨hconnected.out hzero hc ⟨ht.le,htc.le⟩,ht⟩
  · left
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro t ht
    exact hpos ⟨t,ht⟩

/-- At any positive normal temperature strictly before another
normal temperature, all maximizing laws are uniform. -/
theorem normalTemperatures_positive_unique {b : ℕ} (hb : 2≤b)
    (A : List (Fin b) → ℝ) (hA : IsWordEnergy A)
    (t : ℝ) (ht : 0<t) (hmore : ∃ c∈normalTemperatures A,t<c) :
    UniformUniqueEquilibrium A t := by
  obtain ⟨c,hc,htc⟩ := hmore
  obtain ⟨_,_,_,_,hzero,_,hconn⟩ := energyPressure b hb A hA
  have htN : t∈normalTemperatures A := hconn.out hzero hc ⟨ht.le,htc.le⟩
  let μ := uniformCylinders b (by omega)
  refine ⟨μ,uniformCylinders_uniform _ _,
    (uniformCylinders_equilibrium_iff hb A hA t).2 htN,?_⟩
  intro ν hν
  let m := uniformMeanEnergy A
  let e := lawMeanEnergy A ν
  have hline : wordPressure A t=logBits b+t*m := htN
  have hzero' : wordPressure A 0=logBits b := by
    change wordPressure A 0=logBits b+0*uniformMeanEnergy A at hzero
    simpa only [zero_mul,add_zero] using hzero
  have hc' : wordPressure A c=logBits b+c*m := hc
  have hs := stationaryEquilibrium_subgradient hb A hA t ν hν
  have hlow : m≤e := by
    have h := hs 0
    change wordPressure A t+(0-t)*e≤wordPressure A 0 at h
    rw [hline,hzero'] at h
    have H : t*m≤t*e := by
      calc
        _ = (logBits b+t*m+(0-t)*e)-logBits b+t*e := by ring
        _ ≤ (logBits b-logBits b)+t*e :=
          add_le_add (sub_le_sub_right h (logBits b)) (le_refl (t*e))
        _ = _ := by ring
    exact le_of_mul_le_mul_left H ht
  have hhigh : e≤m := by
    have h := hs c
    change wordPressure A t+(c-t)*e≤wordPressure A c at h
    rw [hline,hc'] at h
    have H : (c-t)*e≤(c-t)*m := by
      calc
        _ = (logBits b+t*m+(c-t)*e)-(logBits b+t*m) := by ring
        _ ≤ (logBits b+c*m)-(logBits b+t*m) := sub_le_sub_right h _
        _ = _ := by ring
    exact le_of_mul_le_mul_left H (sub_pos.mpr htc)
  have he : e=m := le_antisymm hhigh hlow
  have hEntropy : ν.entropyRate/Real.log 2=logBits b := by
    have H : ν.entropyRate/Real.log 2+t*e=wordPressure A t := hν
    rw [he,hline] at H
    exact add_right_cancel H
  have hrate : ν.entropyRate=Real.log b := by
    unfold logBits at hEntropy
    have hlog := (Real.log_pos (by norm_num : (1 : ℝ)<2)).ne'
    have H := congrArg (fun v : ℝ => v*Real.log 2) hEntropy
    simpa only [div_mul_cancel₀ _ hlog] using H
  by_cases hU : IsUniformCylinderLaw ν
  · exact uniformCylinders_unique (by omega) ν hU
  · have H := entropyRate_lt_uniform_of_not_uniform (by omega) ν hU
    rw [hrate] at H
    exact (lt_irrefl _ H).elim

/-- At a positive greatest normal temperature the left derivative
equals the slope of the uniform line. -/
theorem normalEndpoint_leftDerivative {b : ℕ} (hb : 2≤b)
    (A : List (Fin b) → ℝ) (hA : IsWordEnergy A)
    (c : ℝ) (hc : 0<c) (hgreat : IsGreatest (normalTemperatures A) c) :
    HasDerivWithinAt (wordPressure A) (uniformMeanEnergy A) (Set.Iic c) c := by
  obtain ⟨_,_,_,_,hzero,_,hconn⟩ := energyPressure b hb A hA
  let m := uniformMeanEnergy A
  let f : ℝ→ℝ := fun t => logBits b+t*m
  have hd : HasDerivAt f m c := by
    simpa only [f,one_mul] using ((hasDerivAt_id' c).mul_const m).const_add (logBits b)
  have he : wordPressure A =ᶠ[𝓝[Set.Iic c] c] f := by
    filter_upwards [nhdsWithin_le_nhds (eventually_gt_nhds hc),
      self_mem_nhdsWithin] with t ht htc
    exact hconn.out hzero hgreat.1 ⟨ht.le,htc⟩
  exact hd.hasDerivWithinAt.congr_of_eventuallyEq_of_mem he
    (Set.mem_Iic.mpr (le_refl c))

/-- At a positive normal temperature a nonuniform maximizing law
has strictly greater energy than the uniform mean, and strictly
smaller entropy. -/
theorem nonuniformEquilibrium_energy_excess {b : ℕ} (hb : 2≤b)
    (A : List (Fin b) → ℝ) (t : ℝ) (ht : 0<t)
    (hN : t∈normalTemperatures A) (μ : BlockFamily (Fin b))
    (hμ : IsEnergyEquilibrium A t μ) (hU : ¬IsUniformCylinderLaw μ) :
    uniformMeanEnergy A<lawMeanEnergy A μ ∧
      μ.entropyRate/Real.log 2<logBits b := by
  have hh : μ.entropyRate/Real.log 2<logBits b :=
    div_lt_div_of_pos_right (entropyRate_lt_uniform_of_not_uniform (by omega) μ hU)
      (Real.log_pos (by norm_num))
  have he : μ.entropyRate/Real.log 2+t*lawMeanEnergy A μ =
      logBits b+t*uniformMeanEnergy A := by
    calc
      _ = wordPressure A t := hμ
      _ = _ := hN
  refine ⟨?_,hh⟩
  apply lt_of_not_ge
  intro h
  have H := add_lt_add_of_lt_of_le hh (mul_le_mul_of_nonneg_left h ht.le)
  rw [he] at H
  exact (lt_irrefl _ H)

/-- A nonuniform maximizing law at a positive greatest normal
temperature certifies the strict right derivative and coexistence
clause of the frozen transition contract. -/
theorem normalEndpoint_of_nonuniformEquilibrium {b : ℕ} (hb : 2≤b)
    (A : List (Fin b) → ℝ) (hA : IsWordEnergy A)
    (c : ℝ) (hc : 0<c) (hgreat : IsGreatest (normalTemperatures A) c)
    (μ : BlockFamily (Fin b)) (hμ : IsEnergyEquilibrium A c μ)
    (hU : ¬IsUniformCylinderLaw μ) :
    HasDerivWithinAt (wordPressure A) (uniformMeanEnergy A) (Set.Iic c) c ∧
      (∃ r : ℝ, uniformMeanEnergy A<r ∧
        HasDerivWithinAt (wordPressure A) r (Set.Ici c) c) ∧
      ∃ ν, IsEnergyEquilibrium A c ν ∧ ¬IsUniformCylinderLaw ν ∧
        ν.entropyRate/Real.log 2<logBits b := by
  let P := wordPressure A
  let e := lawMeanEnergy A μ
  let r := derivWithin P (Set.Ioi c) c
  have hconv := (energyPressure b hb A hA).2.2.1
  have hi : c∈interior (Set.univ : Set ℝ) := by simp
  obtain ⟨he,hh⟩ := nonuniformEquilibrium_energy_excess hb A c hc hgreat.1 μ hμ hU
  have hsupport := stationaryEquilibrium_subgradient hb A hA c μ hμ
  have hr : e≤r := by
    change e≤derivWithin (wordPressure A) (Set.Ioi c) c
    rw [hconv.rightDeriv_eq_sInf_slope_of_mem_interior hi]
    apply le_csInf
    · exact ⟨slope (wordPressure A) c (c+1),⟨c+1,⟨Set.mem_univ _,lt_add_of_pos_right c zero_lt_one⟩,rfl⟩⟩
    · rintro y ⟨t,⟨_,ht⟩,rfl⟩
      rw [slope_def_field]
      apply (le_div_iff₀ (sub_pos.mpr ht)).2
      calc
        e*(t-c) = (wordPressure A c+(t-c)*e)-wordPressure A c := by ring
        _ ≤ _ := sub_le_sub_right (hsupport t) _
  have hd : HasDerivWithinAt P r (Set.Ici c) c :=
    (hconv.hasDerivWithinAt_rightDeriv_of_mem_interior hi).Ici_of_Ioi
  exact ⟨normalEndpoint_leftDerivative hb A hA c hc hgreat,
    ⟨r,he.trans_le hr,hd⟩,μ,hμ,hU,hh⟩

end
end Agafonov.Algthermo

#print axioms Agafonov.Algthermo.uniformCylinders_uniform
#print axioms Agafonov.Algthermo.uniformCylinders_unique
#print axioms Agafonov.Algthermo.uniformBlockEntropy_gap
#print axioms Agafonov.Algthermo.blockEntropy_le_uniform
#print axioms Agafonov.Algthermo.blockEntropy_lt_uniform_of_ne
#print axioms Agafonov.Algthermo.emptyCylinder_mass
#print axioms Agafonov.Algthermo.entropyRate_lt_uniform_of_not_uniform
#print axioms Agafonov.Algthermo.entropyRate_le_uniform
#print axioms Agafonov.Algthermo.entropyRate_eq_uniform
#print axioms Agafonov.Algthermo.uniformCylinders_meanEnergy
#print axioms Agafonov.Algthermo.uniformCylinders_equilibrium_iff
#print axioms Agafonov.Algthermo.normalTemperatures_positive_shape
#print axioms Agafonov.Algthermo.normalTemperatures_positive_unique
#print axioms Agafonov.Algthermo.normalEndpoint_leftDerivative
#print axioms Agafonov.Algthermo.nonuniformEquilibrium_energy_excess
#print axioms Agafonov.Algthermo.normalEndpoint_of_nonuniformEquilibrium
