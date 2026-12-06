module
public import Agafonov.Algthermo.ParityLikelihoodMeasure
public import Mathlib.MeasureTheory.PiSystem
public import Mathlib.MeasureTheory.MeasurableSpace.Pi
public import Mathlib.MeasureTheory.Measure.SeparableMeasure
public import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
public import Mathlib.Data.Fin.Tuple.Basic
@[expose] public section

/-!
# Stationarity and mixing of parity emissions

A gap between two specified words contributes a hidden transition
matrix power. Approximation by cylinder events extends mixing to all
measurable event pairs.
-/

namespace Agafonov.Algthermo

open MeasureTheory Filter Topology
open scoped BigOperators ENNReal Matrix symmDiff

noncomputable section

def parityLikelihoodFiniteEvent (k : ℕ)
    (S : Finset (Fin k → Fin 2)) : Set ParityLikelihoodTape :=
  ⋃ v ∈ S, parityCylinder (List.ofFn v)

theorem parityLikelihood_shift_measurable (n : ℕ) :
    Measurable (tapeShift (b := 2) n) := by
  apply measurable_pi_iff.mpr
  intro i
  change Measurable (fun x : ParityLikelihoodTape => x (n+i))
  exact measurable_pi_apply (n+i)

private theorem mix_prefix_restrict (x y : ParityLikelihoodTape)
    (m n : ℕ) (hmn : m ≤ n)
    (h : prefixList x n = prefixList y n) :
    prefixList x m = prefixList y m := by
  change List.ofFn (fun i : Fin n => x i.val) =
    List.ofFn (fun i : Fin n => y i.val) at h
  have he := List.ofFn_injective h
  unfold prefixList
  apply congrArg List.ofFn
  funext i
  exact congrFun he (Fin.castLE hmn i)

private theorem mix_cylinder_subset (u v : ParityLikelihoodWord)
    (x : ParityLikelihoodTape) (hu : x ∈ parityCylinder u)
    (hv : x ∈ parityCylinder v) (hlen : u.length ≤ v.length) :
    parityCylinder v ⊆ parityCylinder u := by
  intro y hy
  change prefixList x u.length = u at hu
  change prefixList x v.length = v at hv
  change prefixList y v.length = v at hy
  exact (mix_prefix_restrict y x u.length v.length hlen (hy.trans hv.symm)).trans hu

theorem parityLikelihood_cylinder_inter
    (u v : ParityLikelihoodWord) :
    parityCylinder u ∩ parityCylinder v = ∅ ∨
      ∃ w : ParityLikelihoodWord,
        parityCylinder u ∩ parityCylinder v = parityCylinder w := by
  by_cases h : (parityCylinder u ∩ parityCylinder v).Nonempty
  · obtain ⟨x,hxu,hxv⟩ := h
    right
    rcases le_total u.length v.length with huv | hvu
    · refine ⟨v,Set.Subset.antisymm Set.inter_subset_right ?_⟩
      intro y hy
      exact ⟨mix_cylinder_subset u v x hxu hxv huv hy,hy⟩
    · refine ⟨u,Set.Subset.antisymm Set.inter_subset_left ?_⟩
      intro y hy
      exact ⟨hy,mix_cylinder_subset v u x hxv hxu hvu hy⟩
  · exact Or.inl (Set.not_nonempty_iff_eq_empty.mp h)

theorem parityLikelihood_cylinders_disjoint
    (u v : ParityLikelihoodWord) (hlen : u.length = v.length)
    (hne : u ≠ v) :
    Disjoint (parityCylinder u) (parityCylinder v) := by
  apply Set.disjoint_left.mpr
  intro x hu hv
  change prefixList x u.length = u at hu
  change prefixList x v.length = v at hv
  rw [← hlen] at hv
  exact hne (hu.symm.trans hv)

-- Each coordinate condition is a finite union of cylinders.
-- Conversely each word cylinder is measurable.
private theorem mix_cylinder_ofFn_mem (k : ℕ) (v : Fin k → Fin 2)
    (x : ParityLikelihoodTape) :
    x ∈ parityCylinder (List.ofFn v) ↔ (fun i : Fin k => x i.val) = v := by
  change prefixList x (List.ofFn v).length = List.ofFn v ↔
    (fun i : Fin k => x i.val) = v
  rw [List.length_ofFn, prefixList, List.ofFn_inj]

theorem mix_finiteEvent_mem (k : ℕ) (S : Finset (Fin k → Fin 2))
    (x : ParityLikelihoodTape) :
    x ∈ parityLikelihoodFiniteEvent k S ↔ (fun i : Fin k => x i.val) ∈ S := by
  simp only [parityLikelihoodFiniteEvent, Set.mem_iUnion, mix_cylinder_ofFn_mem]
  constructor
  · rintro ⟨v,hv,he⟩
    rwa [he]
  · intro hx
    exact ⟨_,hx,rfl⟩

theorem parityLikelihood_cylinders_generate :
    (inferInstance : MeasurableSpace ParityLikelihoodTape) =
      MeasurableSpace.generateFrom (Set.range parityCylinder) := by
  classical
  apply le_antisymm
  · change MeasurableSpace.pi ≤ _
    rw [MeasurableSpace.pi_eq_generateFrom_projections]
    apply MeasurableSpace.generateFrom_le
    rintro E ⟨i,A,_,rfl⟩
    let S : Finset (Fin (i+1) → Fin 2) :=
      Finset.univ.filter (fun v => v ⟨i,Nat.lt_succ_self i⟩ ∈ A)
    have he : (fun x : ParityLikelihoodTape => x i) ⁻¹' A =
        parityLikelihoodFiniteEvent (i+1) S := by
      ext x
      rw [mix_finiteEvent_mem]
      simp [S]
    change MeasurableSet[MeasurableSpace.generateFrom (Set.range parityCylinder)]
      ((fun x : ParityLikelihoodTape => x i) ⁻¹' A)
    rw [he]
    unfold parityLikelihoodFiniteEvent
    exact MeasurableSet.iUnion (fun v => MeasurableSet.iUnion (fun _ =>
      MeasurableSpace.measurableSet_generateFrom ⟨List.ofFn v,rfl⟩))
  · apply MeasurableSpace.generateFrom_le
    rintro E ⟨w,rfl⟩
    exact measurableSet_parityCylinder w

-- Cylinders include the entire space at length zero. Their
-- intersection property gives finite-measure uniqueness.
theorem parityLikelihood_measure_ext
    (μ ν : Measure ParityLikelihoodTape)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (h : ∀ w, cylinderProbability μ w = cylinderProbability ν w) :
    μ = ν := by
  apply MeasureTheory.ext_of_generate_finite (Set.range parityCylinder)
    parityLikelihood_cylinders_generate
  · rintro E ⟨u,rfl⟩ F ⟨v,rfl⟩ hne
    rcases parityLikelihood_cylinder_inter u v with he | ⟨w,hw⟩
    · rw [he] at hne
      exact False.elim (Set.not_nonempty_empty hne)
    · exact ⟨w,hw.symm⟩
  · rintro E ⟨w,rfl⟩
    apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top μ _) (measure_ne_top ν _)).mp
    exact h w
  · simp

private theorem mix_cylinder_cons_mem (a : Fin 2) (w : ParityLikelihoodWord)
    (x : ParityLikelihoodTape) :
    x ∈ parityCylinder (a::w) ↔
      x 0 = a ∧ tapeShift 1 x ∈ parityCylinder w := by
  change prefixList x (a::w).length = a::w ↔
    x 0 = a ∧ prefixList (tapeShift 1 x) w.length = w
  rw [show (a::w).length = 1+w.length by simp [Nat.add_comm], prefix_add]
  have h : prefixList x 1 = [x 0] := by
    change List.ofFn (fun i : Fin 1 => x i.val) = [x 0]
    rw [List.ofFn_succ]
    rfl
  rw [h]
  change x 0 :: prefixList (tapeShift 1 x) w.length = a::w ↔ _
  simp only [List.cons.injEq]

theorem parityLikelihood_shift_cylinder
    (w : ParityLikelihoodWord) :
    tapeShift 1 ⁻¹' parityCylinder w =
      ⋃ a : Fin 2, parityCylinder (a :: w) := by
  ext x
  simp only [Set.mem_preimage, Set.mem_iUnion, mix_cylinder_cons_mem]
  constructor
  · intro h
    exact ⟨x 0,rfl,h⟩
  · rintro ⟨a,_,h⟩
    exact h

-- Use the left extension identity in parity_cylinder_weights.
theorem parityLikelihood_stationary_measure
    (p q : ℝ) (hp : p ∈ Set.Ioo 0 1) (hq : q ∈ Set.Ioo 0 1)
    (μ : Measure ParityLikelihoodTape) [IsProbabilityMeasure μ]
    (hmass : ParityLikelihoodCylinderLaw p q μ) :
    MeasurePreserving (tapeShift 1) μ μ := by
  classical
  have hm := parityLikelihood_shift_measurable 1
  let : IsProbabilityMeasure (Measure.map (tapeShift 1) μ) :=
    inferInstance
  refine ⟨hm,parityLikelihood_measure_ext _ _ (fun w => ?_)⟩
  change (Measure.map (tapeShift 1) μ (parityCylinder w)).toReal =
    cylinderProbability μ w
  rw [Measure.map_apply hm (measurableSet_parityCylinder w),
    parityLikelihood_shift_cylinder]
  have hdis : Pairwise (fun a b : Fin 2 =>
      Disjoint (parityCylinder (a::w)) (parityCylinder (b::w))) := by
    intro a b hab
    apply parityLikelihood_cylinders_disjoint _ _ (by simp)
    intro he
    exact hab (List.cons.inj he).1
  have he := measureReal_iUnion_fintype (μ := μ)
    hdis (fun a => measurableSet_parityCylinder (a::w))
  change (μ (⋃ a : Fin 2, parityCylinder (a::w))).toReal =
    ∑ a : Fin 2, cylinderProbability μ (a::w) at he
  rw [he]
  change ∀ z, cylinderProbability μ z = parityLikelihoodWordMass p q z at hmass
  have hmass' (z : ParityLikelihoodWord) :
      cylinderProbability μ z =
        emissionMass (parityEmissions p q)
          (parityLikelihoodStationary p q) z := by
    simpa [parityLikelihoodWordMass] using hmass z
  calc
    (∑ a : Fin 2, cylinderProbability μ (a::w)) =
        ∑ a : Fin 2, emissionMass (parityEmissions p q)
          (parityLikelihoodStationary p q) (a::w) := by
      apply Finset.sum_congr rfl
      intro a _
      exact hmass' (a::w)
    _ = emissionMass (parityEmissions p q)
          (parityLikelihoodStationary p q) w :=
      ((parity_cylinder_weights p q hp hq).2 w).2.2
    _ = cylinderProbability μ w := (hmass' w).symm

theorem parityLikelihood_shift_preserving
    (μ : Measure ParityLikelihoodTape)
    (hshift : MeasurePreserving (tapeShift 1) μ μ) (n : ℕ) :
    MeasurePreserving (tapeShift n) μ μ := by
  induction n with
  | zero =>
      have he : tapeShift (b := 2) 0 = id := by
        funext x i
        simp [tapeShift]
      rw [he]
      exact MeasurePreserving.id μ
  | succ n ih =>
      have he : tapeShift (b := 2) (n+1) = tapeShift 1 ∘ tapeShift n := by
        funext x i
        change x (n+1+i) = x (n+(1+i))
        rw [Nat.add_assoc]
      rw [he]
      exact hshift.comp ih

private theorem mix_cylinder_append_mem (u v : ParityLikelihoodWord)
    (x : ParityLikelihoodTape) :
    x ∈ parityCylinder (u++v) ↔ x ∈ parityCylinder u ∧
      tapeShift u.length x ∈ parityCylinder v := by
  change prefixList x (u++v).length = u++v ↔
    prefixList x u.length = u ∧ prefixList (tapeShift u.length x) v.length = v
  rw [List.length_append,prefix_add]
  change prefixList x u.length ++ prefixList (tapeShift u.length x) v.length = u++v ↔ _
  constructor
  · intro h
    exact List.append_inj h (prefix_length _ _)
  · rintro ⟨h₁,h₂⟩
    rw [h₁,h₂]

theorem parityLikelihood_gap_event
    (u v : ParityLikelihoodWord) (g : ℕ) :
    parityCylinder u ∩ tapeShift (u.length+g) ⁻¹' parityCylinder v =
      ⋃ z : Fin g → Fin 2, parityCylinder (u ++ List.ofFn z ++ v) := by
  ext x
  simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_iUnion]
  constructor
  · rintro ⟨hu,hv⟩
    let z : Fin g → Fin 2 := fun i => x (u.length+i.val)
    refine ⟨z,?_⟩
    apply (mix_cylinder_append_mem (u ++ List.ofFn z) v x).mpr
    constructor
    · apply (mix_cylinder_append_mem u (List.ofFn z) x).mpr
      exact ⟨hu,(mix_cylinder_ofFn_mem g z (tapeShift u.length x)).mpr rfl⟩
    · simpa only [List.length_append,List.length_ofFn] using hv
  · rintro ⟨z,hz⟩
    obtain ⟨huv,hv⟩ := (mix_cylinder_append_mem (u ++ List.ofFn z) v x).mp hz
    exact ⟨((mix_cylinder_append_mem u (List.ofFn z) x).mp huv).1,
      by simpa only [List.length_append,List.length_ofFn] using hv⟩

theorem parityLikelihood_emissionProduct_append
    (p q : ℝ) (u v : ParityLikelihoodWord) :
    emissionProduct (parityEmissions p q) (u ++ v) =
      emissionProduct (parityEmissions p q) u *
      emissionProduct (parityEmissions p q) v := by
  unfold emissionProduct
  rw [List.map_append,List.prod_append]

theorem parityLikelihood_emission_sum (p q : ℝ) :
    (∑ a : Fin 2, parityEmissions p q a) = phaseTransition p q := by
  ext i j
  rw [Matrix.sum_apply,Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> simp [parityEmissions,phaseTransition]

-- Induct using the first letter and the remaining length-g word.
theorem parityLikelihood_gap_matrix (p q : ℝ) (g : ℕ) :
    (∑ z : Fin g → Fin 2,
      emissionProduct (parityEmissions p q) (List.ofFn z)) =
      phaseTransition p q ^ g := by
  classical
  induction g with
  | zero =>
      simp [emissionProduct,List.ofFn_zero]
  | succ g ih =>
      let e := Fin.consEquiv (fun _ : Fin (g+1) => Fin 2)
      calc
        _ = ∑ z : Fin 2 × (Fin g → Fin 2),
            emissionProduct (parityEmissions p q) (List.ofFn (e z)) :=
          (Fintype.sum_equiv e
            (fun z => emissionProduct (parityEmissions p q) (List.ofFn (e z)))
            (fun z => emissionProduct (parityEmissions p q) (List.ofFn z))
            (fun _ => rfl)).symm
        _ = ∑ a : Fin 2, ∑ z : Fin g → Fin 2,
            parityEmissions p q a * emissionProduct (parityEmissions p q) (List.ofFn z) := by
          rw [Fintype.sum_prod_type]
          apply Finset.sum_congr rfl
          intro a _
          apply Finset.sum_congr rfl
          intro z _
          change emissionProduct (parityEmissions p q) (List.ofFn (Fin.cons a z)) = _
          rw [List.ofFn_succ,Fin.cons_zero]
          simp only [Fin.cons_succ,emissionProduct,List.map_cons,List.prod_cons]
        _ = _ := by
          simp_rw [← Finset.mul_sum,ih]
          rw [← Finset.sum_mul,parityLikelihood_emission_sum,pow_succ']

theorem parityLikelihood_joint_cylinder_mass
    (p q : ℝ) (μ : Measure ParityLikelihoodTape) [IsProbabilityMeasure μ]
    (hmass : ParityLikelihoodCylinderLaw p q μ)
    (u v : ParityLikelihoodWord) (g : ℕ) :
    (μ (parityCylinder u ∩
      tapeShift (u.length+g) ⁻¹' parityCylinder v)).toReal =
      ∑ i : Fin 2, ∑ j : Fin 2,
        parityLikelihoodStationary p q i *
          (emissionProduct (parityEmissions p q) u *
            phaseTransition p q ^ g *
            emissionProduct (parityEmissions p q) v) i j := by
  classical
  let f : (Fin g → Fin 2) → Set ParityLikelihoodTape :=
    fun z => parityCylinder (u ++ List.ofFn z ++ v)
  have hdis : Pairwise (fun z z' : Fin g → Fin 2 => Disjoint (f z) (f z')) := by
    intro z z' hne
    apply parityLikelihood_cylinders_disjoint _ _ (by simp)
    intro he
    have hmid : List.ofFn z = List.ofFn z' := by
      have H := List.append_inj_left' he (rfl : v.length = v.length)
      exact List.append_cancel_left H
    exact hne (List.ofFn_injective hmid)
  have he := measureReal_iUnion_fintype (μ := μ) hdis
    (fun z => measurableSet_parityCylinder (u ++ List.ofFn z ++ v))
  rw [parityLikelihood_gap_event]
  change μ.real (⋃ z, f z) = _
  rw [he]
  let A := emissionProduct (parityEmissions p q) u
  let B := emissionProduct (parityEmissions p q) v
  let M := fun z : Fin g → Fin 2 => emissionProduct (parityEmissions p q) (List.ofFn z)
  let P := parityLikelihoodStationary p q
  have hz (z : Fin g → Fin 2) :
      μ.real (f z) = ∑ i : Fin 2, ∑ j : Fin 2, P i * (A * M z * B) i j := by
    change cylinderProbability μ (u ++ List.ofFn z ++ v) = _
    rw [hmass]
    unfold parityLikelihoodWordMass emissionMass
    rw [parityLikelihood_emissionProduct_append,parityLikelihood_emissionProduct_append]
  simp_rw [hz]
  have hmat : (∑ z, A * M z * B) = A * phaseTransition p q ^ g * B := by
    rw [← Finset.sum_mul,← Finset.mul_sum]
    rw [show (∑ z, M z) = phaseTransition p q ^ g from
      parityLikelihood_gap_matrix p q g]
  change (∑ z, ∑ i : Fin 2, ∑ j : Fin 2, P i * (A * M z * B) i j) =
    ∑ i : Fin 2, ∑ j : Fin 2, P i * (A * phaseTransition p q ^ g * B) i j
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [← Finset.mul_sum,← Matrix.sum_apply,hmat]



end

end Agafonov.Algthermo
