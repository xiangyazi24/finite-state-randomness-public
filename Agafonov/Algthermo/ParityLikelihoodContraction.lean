module
public import Agafonov.Algthermo.ParityLikelihoodMixing
@[expose] public section

/-!
# Contraction and joint cylinder error for the phase mixture

Geometric mixing of the stationary parity law: the contraction estimate and the error bound
for joint cylinder events.
-/

namespace Agafonov.Algthermo

open MeasureTheory Filter Topology

open scoped BigOperators ENNReal Matrix symmDiff

noncomputable section

theorem parityLikelihood_contraction
    (p q : ℝ) (hp : p ∈ Set.Ioo 0 1) (hq : q ∈ Set.Ioo 0 1) :
    |1-p-q| < 1 := by
  exact abs_lt.mpr ⟨by linarith only [hp.2,hq.2],
    by linarith only [hp.1,hq.1]⟩

-- Substitute phaseTransition_pow. The projection term gives
-- the product of cylinder masses. Each remaining row has
-- total absolute coefficient at most two; word weights are ≤1.
theorem parityLikelihood_joint_cylinder_error
    (p q : ℝ) (hp : p ∈ Set.Ioo 0 1) (hq : q ∈ Set.Ioo 0 1)
    (μ : Measure ParityLikelihoodTape) [IsProbabilityMeasure μ]
    (hmass : ParityLikelihoodCylinderLaw p q μ)
    (u v : ParityLikelihoodWord) (g : ℕ) :
    |(μ (parityCylinder u ∩
      tapeShift (u.length+g) ⁻¹' parityCylinder v)).toReal -
      cylinderProbability μ u * cylinderProbability μ v| ≤
      2 * |1-p-q|^g := by
  let a := q/(p+q)
  let P := parityLikelihoodStationary p q
  let A := emissionProduct (parityEmissions p q) u
  let B := emissionProduct (parityEmissions p q) v
  let l₀ := P 0*A 0 0+P 1*A 1 0
  let l₁ := P 0*A 0 1+P 1*A 1 1
  let r₀ := B 0 0+B 0 1
  let r₁ := B 1 0+B 1 1
  have hweights := parityLikelihood_stationary_weights p q hp hq
  have hP₀ : P 0 = a := by simp [P,a,parityLikelihoodStationary]
  have hP₁ : P 1 = 1-a := by
    have hs := hweights.2.2.1
    change p/(p+q) = 1-a
    dsimp only [a]
    linarith only [hs]
  have ha0 : 0 ≤ a := hweights.1.le
  have ha1 : a ≤ 1 := by
    have hs := hweights.2.2.1
    have ht := hweights.2.1
    dsimp only [a]
    linarith only [hs,ht]
  have hP0 (i : Fin 2) : 0 ≤ P i := by
    fin_cases i
    · exact hweights.1.le
    · exact hweights.2.1.le
  have hA (i j : Fin 2) : 0 ≤ A i j :=
    parityLikelihood_emissionProduct_nonneg p q hp hq u i j
  have hl0 : 0 ≤ l₀ := add_nonneg (mul_nonneg (hP0 0) (hA 0 0))
    (mul_nonneg (hP0 1) (hA 1 0))
  have hl1 : 0 ≤ l₁ := add_nonneg (mul_nonneg (hP0 0) (hA 0 1))
    (mul_nonneg (hP0 1) (hA 1 1))
  have hu : cylinderProbability μ u = l₀+l₁ := by
    rw [hmass]
    change (∑ i : Fin 2, ∑ j : Fin 2, P i*A i j) = l₀+l₁
    simp only [Fin.sum_univ_two,l₀,l₁]
    ring
  have hv : cylinderProbability μ v = a*r₀+(1-a)*r₁ := by
    rw [hmass]
    change (∑ i : Fin 2, ∑ j : Fin 2, P i*B i j) = a*r₀+(1-a)*r₁
    simp only [Fin.sum_univ_two,r₀,r₁,hP₀,hP₁]
    ring
  have hul : l₀+l₁ ≤ 1 := by
    rw [← hu]
    change μ.real (parityCylinder u) ≤ 1
    exact measureReal_le_one
  have hrow₀ : r₀ = parityWeight p q 0 v := by
    simpa only [Fin.sum_univ_two] using parityLikelihood_row_mass p q 0 v
  have hrow₁ : r₁ = parityWeight p q 1 v := by
    simpa only [Fin.sum_univ_two] using parityLikelihood_row_mass p q 1 v
  have hr0 : 0 ≤ r₀ ∧ r₀ ≤ 1 := by
    rw [hrow₀]
    exact ⟨(parityLikelihood_weight_pos p q hp hq 0 v).le,
      parityLikelihood_weight_le_one p q hp hq 0 v⟩
  have hr1 : 0 ≤ r₁ ∧ r₁ ≤ 1 := by
    rw [hrow₁]
    exact ⟨(parityLikelihood_weight_pos p q hp hq 1 v).le,
      parityLikelihood_weight_le_one p q hp hq 1 v⟩
  have haeq : (p+q)*a = q := mul_div_cancel₀ _ (add_pos hp.1 hq.1).ne'
  have hj := parityLikelihood_joint_cylinder_mass p q μ hmass u v g
  change _ = ∑ i : Fin 2, ∑ j : Fin 2, P i*(A*phaseTransition p q ^ g*B) i j at hj
  rw [phaseTransition_pow p q a haeq] at hj
  have he :
      (μ (parityCylinder u ∩ tapeShift (u.length+g) ⁻¹' parityCylinder v)).toReal -
        cylinderProbability μ u * cylinderProbability μ v =
      (1-p-q)^g * ((l₀*(1-a)-l₁*a)*(r₀-r₁)) := by
    rw [hj,hu,hv]
    simp [Fin.sum_univ_two,Matrix.mul_apply,phaseProjection,Matrix.one_apply,
      l₀,l₁,r₀,r₁]
    ring
  have hL0 : l₀*(1-a) ≤ 1 := by
    calc
      _ ≤ l₀*1 := mul_le_mul_of_nonneg_left (by linarith only [ha0]) hl0
      _ ≤ 1 := by linarith only [hul,hl1]
  have hL1 : l₁*a ≤ 1 := by
    calc
      _ ≤ l₁*1 := mul_le_mul_of_nonneg_left ha1 hl1
      _ ≤ 1 := by linarith only [hul,hl0]
  have hL0' : 0 ≤ l₀*(1-a) := mul_nonneg hl0 (sub_nonneg.mpr ha1)
  have hL1' : 0 ≤ l₁*a := mul_nonneg hl1 ha0
  have hL : |l₀*(1-a)-l₁*a| ≤ 1 :=
    abs_le.mpr ⟨by linarith only [hL0',hL1],by linarith only [hL0,hL1']⟩
  have hR : |r₀-r₁| ≤ 1 :=
    abs_le.mpr ⟨by linarith only [hr0.1,hr1.2],by linarith only [hr0.2,hr1.1]⟩
  rw [he,abs_mul,abs_pow,abs_mul]
  have hLR : |l₀ * (1-a) - l₁ * a| * |r₀-r₁| ≤ 1 := by
    calc
      _ ≤ 1 * 1 := mul_le_mul hL hR (abs_nonneg _) zero_le_one
      _ = 1 := one_mul _
  calc
    _ ≤ |1-p-q|^g*1 := mul_le_mul_of_nonneg_left hLR (pow_nonneg (abs_nonneg _) _)
    _ ≤ _ := by
      have hpow : 0 ≤ |1-p-q|^g := pow_nonneg (abs_nonneg _) _
      linarith only [hpow]

theorem parityLikelihood_cylinder_mixing
    (p q : ℝ) (hp : p ∈ Set.Ioo 0 1) (hq : q ∈ Set.Ioo 0 1)
    (μ : Measure ParityLikelihoodTape) [IsProbabilityMeasure μ]
    (hmass : ParityLikelihoodCylinderLaw p q μ)
    (u v : ParityLikelihoodWord) :
    Tendsto (fun n => (μ (parityCylinder u ∩
      tapeShift n ⁻¹' parityCylinder v)).toReal) atTop
      (𝓝 (cylinderProbability μ u * cylinderProbability μ v)) := by
  have hpow : Tendsto (fun g : ℕ => |1-p-q|^g) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (abs_nonneg _)
      (parityLikelihood_contraction p q hp hq)
  have htwo : Tendsto (fun g : ℕ => 2*|1-p-q|^g) atTop (𝓝 0) := by
    simpa only [mul_zero] using hpow.const_mul (2 : ℝ)
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨N,hN⟩ := Metric.tendsto_atTop.mp htwo ε hε
  refine ⟨u.length+N,fun n hn => ?_⟩
  have hg : N ≤ n-u.length := by omega
  have he : u.length+(n-u.length) = n := by omega
  have hbound := parityLikelihood_joint_cylinder_error p q hp hq μ hmass u v (n-u.length)
  rw [he] at hbound
  have hsmall := hN (n-u.length) hg
  rw [Real.dist_eq,sub_zero,
    abs_of_nonneg (mul_nonneg (by norm_num) (pow_nonneg (abs_nonneg _) _))] at hsmall
  rw [Real.dist_eq]
  exact hbound.trans_lt hsmall

theorem parityLikelihood_finiteEvent_measurable
    (k : ℕ) (S : Finset (Fin k → Fin 2)) :
    MeasurableSet (parityLikelihoodFiniteEvent k S) := by
  unfold parityLikelihoodFiniteEvent
  exact MeasurableSet.iUnion (fun v => MeasurableSet.iUnion (fun _ =>
    measurableSet_parityCylinder (List.ofFn v)))

theorem parityLikelihood_finiteEvent_refine
    (k m : ℕ) (hkm : k ≤ m) (S : Finset (Fin k → Fin 2)) :
    ∃ T : Finset (Fin m → Fin 2),
      parityLikelihoodFiniteEvent k S = parityLikelihoodFiniteEvent m T := by
  classical
  let T : Finset (Fin m → Fin 2) :=
    Finset.univ.filter (fun v => (fun i : Fin k => v (Fin.castLE hkm i)) ∈ S)
  refine ⟨T,?_⟩
  ext x
  rw [mix_finiteEvent_mem,mix_finiteEvent_mem]
  simp [T]

theorem parityLikelihood_finiteEvent_compl
    (k : ℕ) (S : Finset (Fin k → Fin 2)) :
    ∃ T : Finset (Fin k → Fin 2),
      (parityLikelihoodFiniteEvent k S)ᶜ = parityLikelihoodFiniteEvent k T := by
  classical
  refine ⟨Finset.univ \ S,?_⟩
  ext x
  rw [Set.mem_compl_iff,mix_finiteEvent_mem,mix_finiteEvent_mem]
  simp

theorem parityLikelihood_finiteEvent_union
    (k m : ℕ) (S : Finset (Fin k → Fin 2)) (T : Finset (Fin m → Fin 2)) :
    ∃ U : Finset (Fin (max k m) → Fin 2),
      parityLikelihoodFiniteEvent k S ∪ parityLikelihoodFiniteEvent m T =
        parityLikelihoodFiniteEvent (max k m) U := by
  classical
  obtain ⟨S',hS⟩ := parityLikelihood_finiteEvent_refine k (max k m) (le_max_left _ _) S
  obtain ⟨T',hT⟩ := parityLikelihood_finiteEvent_refine m (max k m) (le_max_right _ _) T
  refine ⟨S' ∪ T',?_⟩
  rw [hS,hT]
  ext x
  simp only [Set.mem_union,mix_finiteEvent_mem,Finset.mem_union]

-- The approximable measurable events form a sigma algebra:
-- complements preserve error, finite unions add errors, and
-- countable unions are approximated by a finite union first
-- using continuity from below and finiteness of μ.
theorem parityLikelihood_finiteEvent_approx
    (μ : Measure ParityLikelihoodTape) [IsProbabilityMeasure μ]
    (E : Set ParityLikelihoodTape) (hE : MeasurableSet E)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ (k : ℕ) (S : Finset (Fin k → Fin 2)),
      (μ ((E \ parityLikelihoodFiniteEvent k S) ∪
        (parityLikelihoodFiniteEvent k S \ E))).toReal < ε := by
  classical
  let A : Set (Set ParityLikelihoodTape) :=
    {E | ∃ (k : ℕ) (S : Finset (Fin k → Fin 2)), E = parityLikelihoodFiniteEvent k S}
  have hA : IsSetAlgebra A := by
    constructor
    · exact ⟨0,∅,by ext x; simp [mix_finiteEvent_mem]⟩
    · rintro E ⟨k,S,rfl⟩
      obtain ⟨T,hT⟩ := parityLikelihood_finiteEvent_compl k S
      exact ⟨k,T,hT⟩
    · rintro E F ⟨k,S,rfl⟩ ⟨m,T,rfl⟩
      obtain ⟨U,hU⟩ := parityLikelihood_finiteEvent_union k m S T
      exact ⟨max k m,U,hU⟩
  have hsub : Set.range parityCylinder ⊆ A := by
    rintro E ⟨w,rfl⟩
    refine ⟨w.length,{w.get},?_⟩
    simp [parityLikelihoodFiniteEvent,List.ofFn_get]
  have hgen : (inferInstance : MeasurableSpace ParityLikelihoodTape) =
      MeasurableSpace.generateFrom A := by
    apply le_antisymm
    · rw [parityLikelihood_cylinders_generate]
      exact MeasurableSpace.generateFrom_mono hsub
    · apply MeasurableSpace.generateFrom_le
      rintro E ⟨k,S,rfl⟩
      exact parityLikelihood_finiteEvent_measurable k S
  obtain ⟨F,hF,herr⟩ :=
    (Measure.MeasureDense.of_generateFrom_isSetAlgebra_finite μ hA hgen).approx
      E hE (measure_ne_top μ E) ε hε
  obtain ⟨k,S,rfl⟩ := hF
  exact ⟨k,S,ENNReal.toReal_lt_of_lt_ofReal herr⟩

-- Fixed-level cylinders are disjoint; take limits of finite sums.
private theorem mix_anchored_cyl_disjoint {k : ℕ} {u v : Fin k → Fin 2}
    (h : u ≠ v) : Disjoint (parityCylinder (List.ofFn u))
      (parityCylinder (List.ofFn v)) := by
  apply parityLikelihood_cylinders_disjoint _ _ (by simp)
  exact fun he => h (List.ofFn_injective he)

private theorem mix_finiteEvent_mass (μ : Measure ParityLikelihoodTape)
    [IsProbabilityMeasure μ] (k : ℕ) (S : Finset (Fin k → Fin 2)) :
    μ.real (parityLikelihoodFiniteEvent k S) =
      ∑ u ∈ S, cylinderProbability μ (List.ofFn u) := by
  unfold parityLikelihoodFiniteEvent
  exact measureReal_biUnion_finset
    (fun _ _ _ _ h => mix_anchored_cyl_disjoint h)
    (fun u _ => measurableSet_parityCylinder (List.ofFn u))

private theorem mix_finiteEvent_inter_mass (μ : Measure ParityLikelihoodTape)
    [IsProbabilityMeasure μ] (k : ℕ) (S : Finset (Fin k → Fin 2))
    (E : Set ParityLikelihoodTape) (hE : MeasurableSet E) :
    μ.real (parityLikelihoodFiniteEvent k S ∩ E) =
      ∑ u ∈ S, μ.real (parityCylinder (List.ofFn u) ∩ E) := by
  have he : parityLikelihoodFiniteEvent k S ∩ E =
      ⋃ u ∈ S, parityCylinder (List.ofFn u) ∩ E := by
    ext x
    simp only [parityLikelihoodFiniteEvent,Set.mem_inter_iff,Set.mem_iUnion]
    aesop
  rw [he]
  exact measureReal_biUnion_finset
    (fun _ _ _ _ h => (mix_anchored_cyl_disjoint h).mono
      Set.inter_subset_left Set.inter_subset_left)
    (fun u _ => (measurableSet_parityCylinder (List.ofFn u)).inter hE)

private theorem mix_inter_shift_event_mass (μ : Measure ParityLikelihoodTape)
    [IsProbabilityMeasure μ] (E : Set ParityLikelihoodTape) (hE : MeasurableSet E)
    (n m : ℕ) (T : Finset (Fin m → Fin 2)) :
    μ.real (E ∩ tapeShift n ⁻¹' parityLikelihoodFiniteEvent m T) =
      ∑ v ∈ T, μ.real (E ∩ tapeShift n ⁻¹' parityCylinder (List.ofFn v)) := by
  have he : E ∩ tapeShift n ⁻¹' parityLikelihoodFiniteEvent m T =
      ⋃ v ∈ T, E ∩ tapeShift n ⁻¹' parityCylinder (List.ofFn v) := by
    ext x
    simp only [parityLikelihoodFiniteEvent,Set.mem_inter_iff,Set.mem_preimage,Set.mem_iUnion]
    aesop
  rw [he]
  apply measureReal_biUnion_finset
  · intro u _ v _ h
    apply Set.disjoint_left.mpr
    intro x hx hy
    exact Set.disjoint_left.mp (mix_anchored_cyl_disjoint h) hx.2 hy.2
  · intro v _
    exact hE.inter ((parityLikelihood_shift_measurable n)
      (measurableSet_parityCylinder (List.ofFn v)))
  · intro v _
    exact measure_ne_top μ _

theorem parityLikelihood_finiteEvent_mixing
    (μ : Measure ParityLikelihoodTape) [IsProbabilityMeasure μ]
    (h : ∀ u v : ParityLikelihoodWord,
      Tendsto (fun n => (μ (parityCylinder u ∩
        tapeShift n ⁻¹' parityCylinder v)).toReal) atTop
        (𝓝 (cylinderProbability μ u * cylinderProbability μ v)))
    (k m : ℕ) (S : Finset (Fin k → Fin 2)) (T : Finset (Fin m → Fin 2)) :
    Tendsto (fun n => (μ (parityLikelihoodFiniteEvent k S ∩
      tapeShift n ⁻¹' parityLikelihoodFiniteEvent m T)).toReal) atTop
      (𝓝 ((μ (parityLikelihoodFiniteEvent k S)).toReal *
        (μ (parityLikelihoodFiniteEvent m T)).toReal)) := by
  have hlim :
      Tendsto (fun n => ∑ u ∈ S, ∑ v ∈ T,
        (μ (parityCylinder (List.ofFn u) ∩
          tapeShift n ⁻¹' parityCylinder (List.ofFn v))).toReal) atTop
        (𝓝 (∑ u ∈ S, ∑ v ∈ T,
          cylinderProbability μ (List.ofFn u) * cylinderProbability μ (List.ofFn v))) :=
    tendsto_finsetSum S (fun u _ => tendsto_finsetSum T (fun v _ =>
      h (List.ofFn u) (List.ofFn v)))
  have hj (n : ℕ) :
      (μ (parityLikelihoodFiniteEvent k S ∩
        tapeShift n ⁻¹' parityLikelihoodFiniteEvent m T)).toReal =
        ∑ u ∈ S, ∑ v ∈ T,
          (μ (parityCylinder (List.ofFn u) ∩
            tapeShift n ⁻¹' parityCylinder (List.ofFn v))).toReal := by
    change μ.real _ = _
    rw [mix_finiteEvent_inter_mass μ k S _
      ((parityLikelihood_shift_measurable n) (parityLikelihood_finiteEvent_measurable m T))]
    apply Finset.sum_congr rfl
    intro u _
    exact mix_inter_shift_event_mass μ (parityCylinder (List.ofFn u))
      (measurableSet_parityCylinder _) n m T
  have he :
      (∑ u ∈ S, ∑ v ∈ T,
        cylinderProbability μ (List.ofFn u) * cylinderProbability μ (List.ofFn v)) =
        (μ (parityLikelihoodFiniteEvent k S)).toReal *
          (μ (parityLikelihoodFiniteEvent m T)).toReal := by
    simp_rw [← Finset.mul_sum]
    rw [← Finset.sum_mul,← mix_finiteEvent_mass μ k S,← mix_finiteEvent_mass μ m T]
    rfl
  rw [he] at hlim
  rw [show (fun n => (μ (parityLikelihoodFiniteEvent k S ∩
      tapeShift n ⁻¹' parityLikelihoodFiniteEvent m T)).toReal) =
      (fun n => ∑ u ∈ S, ∑ v ∈ T,
        (μ (parityCylinder (List.ofFn u) ∩
          tapeShift n ⁻¹' parityCylinder (List.ofFn v))).toReal) from funext hj]
  exact hlim

-- Uniform intersection error, using shift preservation.
private theorem mix_measure_abs_diff (μ : Measure ParityLikelihoodTape)
    [IsProbabilityMeasure μ] (E A : Set ParityLikelihoodTape)
    (hE : MeasurableSet E) (hA : MeasurableSet A) :
    |μ.real E-μ.real A| ≤ μ.real (E ∆ A) := by
  have h₁ := measureReal_inter_add_sdiff (μ := μ) (s := E) hA
  have h₂ := measureReal_inter_add_sdiff (μ := μ) (s := A) hE
  rw [Set.inter_comm A E] at h₂
  have h₃ : 0 ≤ μ.real (E \ A) := measureReal_nonneg
  have h₄ : 0 ≤ μ.real (A \ E) := measureReal_nonneg
  rw [measureReal_symmDiff_eq hE hA]
  exact abs_le.mpr ⟨by linarith only [h₁,h₂,h₃,h₄],
    by linarith only [h₁,h₂,h₃,h₄]⟩

theorem parityLikelihood_mixing_approx_error
    (μ : Measure ParityLikelihoodTape) [IsProbabilityMeasure μ]
    (hshift : MeasurePreserving (tapeShift 1) μ μ)
    (E F A B : Set ParityLikelihoodTape)
    (hE : MeasurableSet E) (hF : MeasurableSet F)
    (hA : MeasurableSet A) (hB : MeasurableSet B) (n : ℕ) :
    |(μ (E ∩ tapeShift n ⁻¹' F)).toReal -
      (μ (A ∩ tapeShift n ⁻¹' B)).toReal| ≤
      (μ ((E \ A) ∪ (A \ E))).toReal +
      (μ ((F \ B) ∪ (B \ F))).toReal := by
  let f := tapeShift (b := 2) n
  have hf := parityLikelihood_shift_preserving μ hshift n
  have hsub : (E ∩ f ⁻¹' F) ∆ (A ∩ f ⁻¹' B) ⊆
      (E ∆ A) ∪ f ⁻¹' (F ∆ B) := by
    intro x hx
    simp only [Set.mem_symmDiff,Set.mem_inter_iff,Set.mem_preimage,Set.mem_union] at hx ⊢
    tauto
  have hpre : μ.real (f ⁻¹' (F ∆ B)) = μ.real (F ∆ B) := by
    have hm : MeasurableSet (F ∆ B) := (hF.diff hB).union (hB.diff hF)
    unfold Measure.real
    rw [← Measure.map_apply hf.measurable hm,hf.map_eq]
  change |μ.real (E ∩ f ⁻¹' F)-μ.real (A ∩ f ⁻¹' B)| ≤
    μ.real (E ∆ A)+μ.real (F ∆ B)
  calc
    _ ≤ μ.real ((E ∩ f ⁻¹' F) ∆ (A ∩ f ⁻¹' B)) :=
      mix_measure_abs_diff μ _ _ (hE.inter (hf.measurable hF))
        (hA.inter (hf.measurable hB))
    _ ≤ μ.real ((E ∆ A) ∪ f ⁻¹' (F ∆ B)) := measureReal_mono hsub
    _ ≤ _ := by rw [← hpre]; exact measureReal_union_le _ _

private theorem mix_product_error (μ : Measure ParityLikelihoodTape)
    [IsProbabilityMeasure μ] (E F A B : Set ParityLikelihoodTape)
    (hE : MeasurableSet E) (hF : MeasurableSet F)
    (hA : MeasurableSet A) (hB : MeasurableSet B) :
    |μ.real A*μ.real B-μ.real E*μ.real F| ≤
      μ.real (E ∆ A)+μ.real (F ∆ B) := by
  have he : μ.real A*μ.real B-μ.real E*μ.real F =
      (μ.real A-μ.real E)*μ.real B+μ.real E*(μ.real B-μ.real F) := by ring
  have hEA := mix_measure_abs_diff μ E A hE hA
  have hFB := mix_measure_abs_diff μ F B hF hB
  have hA' : |μ.real A-μ.real E| ≤ μ.real (E ∆ A) := by
    rw [abs_sub_comm]
    exact hEA
  have hB' : |μ.real B-μ.real F| ≤ μ.real (F ∆ B) := by
    rw [abs_sub_comm]
    exact hFB
  rw [he]
  calc
    _ ≤ |(μ.real A-μ.real E)*μ.real B|+
        |μ.real E*(μ.real B-μ.real F)| := abs_add_le _ _
    _ = |μ.real A - μ.real E| * μ.real B + μ.real E * |μ.real B - μ.real F| := by
      rw [abs_mul,abs_mul,abs_of_nonneg (measureReal_nonneg (μ := μ) (s := B)),
        abs_of_nonneg (measureReal_nonneg (μ := μ) (s := E))]
    _ ≤ _ := by
      have h₁ : |μ.real A - μ.real E| * μ.real B ≤ μ.real (E ∆ A) := by
        calc
          _ ≤ |μ.real A - μ.real E| * 1 :=
            mul_le_mul_of_nonneg_left measureReal_le_one (abs_nonneg _)
          _ = |μ.real A - μ.real E| := mul_one _
          _ ≤ _ := hA'
      have h₂ : μ.real E * |μ.real B - μ.real F| ≤ μ.real (F ∆ B) := by
        calc
          _ ≤ 1 * |μ.real B - μ.real F| :=
            mul_le_mul_of_nonneg_right measureReal_le_one (abs_nonneg _)
          _ = |μ.real B - μ.real F| := one_mul _
          _ ≤ _ := hB'
      exact add_le_add h₁ h₂

theorem parityLikelihood_mixing_of_cylinders
    (μ : Measure ParityLikelihoodTape) [IsProbabilityMeasure μ]
    (hshift : MeasurePreserving (tapeShift 1) μ μ)
    (h : ∀ u v : ParityLikelihoodWord,
      Tendsto (fun n => (μ (parityCylinder u ∩
        tapeShift n ⁻¹' parityCylinder v)).toReal) atTop
        (𝓝 (cylinderProbability μ u * cylinderProbability μ v))) :
    ShiftMixing μ := by
  intro E F hE hF
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨k,S,hS⟩ := parityLikelihood_finiteEvent_approx μ E hE (ε/8) (by linarith)
  obtain ⟨m,T,hT⟩ := parityLikelihood_finiteEvent_approx μ F hF (ε/8) (by linarith)
  let A := parityLikelihoodFiniteEvent k S
  let B := parityLikelihoodFiniteEvent m T
  have hA : MeasurableSet A := parityLikelihood_finiteEvent_measurable k S
  have hB : MeasurableSet B := parityLikelihood_finiteEvent_measurable m T
  change μ.real (E ∆ A) < ε/8 at hS
  change μ.real (F ∆ B) < ε/8 at hT
  have hprod := mix_product_error μ E F A B hE hF hA hB
  obtain ⟨N,hN⟩ := Metric.tendsto_atTop.mp
    (parityLikelihood_finiteEvent_mixing μ h k m S T) (ε/2) (by linarith)
  refine ⟨N,fun n hn => ?_⟩
  have hmid := hN n hn
  change dist (μ.real (A ∩ tapeShift n ⁻¹' B)) (μ.real A*μ.real B) < ε/2 at hmid
  rw [Real.dist_eq] at hmid
  have herr := parityLikelihood_mixing_approx_error μ hshift E F A B hE hF hA hB n
  change |μ.real (E ∩ tapeShift n ⁻¹' F)-μ.real (A ∩ tapeShift n ⁻¹' B)| ≤
    μ.real (E ∆ A)+μ.real (F ∆ B) at herr
  rw [Real.dist_eq]
  change |μ.real (E ∩ tapeShift n ⁻¹' F)-μ.real E*μ.real F| < ε
  rw [abs_lt] at hmid ⊢
  rw [abs_le] at herr hprod
  constructor <;> linarith only [hS,hT,hmid.1,hmid.2,herr.1,herr.2,hprod.1,hprod.2]


end

end Agafonov.Algthermo
