module
public import Agafonov.Algthermo.Energy.ReturnBaseLaw
@[expose] public section

/-!
# Arithmetic of active channel combinations

The variance criterion of §4 of *Partition functions of finite-state
energies and loss of normality* takes a weighted combination of centered
orbit energies. The cut bounds and bounded expectations survive averaging.
-/

namespace Agafonov.Algthermo.Energy

open Algthermo
open scoped BigOperators Classical

/-- The finite set of active component and orbit pairs. -/
noncomputable def activeReturnClasses {b d : ℕ} (M : WeightedEdges b d)
    (mode : EnergyAggregation) (v : List (Fin b)) :
    Finset (Finset (Fin d) × Finset (Finset (Fin d))) :=
  Finset.univ.filter (M.ActiveOrbit mode v)

/-- The exact frozen observable for a probability vector on active classes. -/
noncomputable def activeChannelDeficit {b d : ℕ} (M : WeightedEdges b d)
    (mode : EnergyAggregation) (v : List (Fin b))
    (τ : (Finset (Fin d) × Finset (Finset (Fin d))) → ℝ) (w : List (Fin b)) : ℝ :=
  (∑ c ∈ activeReturnClasses M mode v, τ c * M.orbitEnergy mode c.1 c.2 w) -
    uniformMeanEnergy (M.energy mode) * w.length

/-- Centering commutes with a normalized convex combination. -/
theorem activeChannelDeficit_eq_sum {b d : ℕ} (M : WeightedEdges b d)
    (mode : EnergyAggregation) (v : List (Fin b))
    (τ : (Finset (Fin d) × Finset (Finset (Fin d))) → ℝ)
    (hnorm : ∑ c ∈ activeReturnClasses M mode v, τ c = 1) (w : List (Fin b)) :
    activeChannelDeficit M mode v τ w =
      ∑ c ∈ activeReturnClasses M mode v, τ c *
        (M.orbitEnergy mode c.1 c.2 w - uniformMeanEnergy (M.energy mode) * w.length) := by
  simp only [activeChannelDeficit, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
    hnorm, one_mul]

/-- The active combination has a uniform two-sided cut and a linear
bound on its absolute energy. -/
theorem activeChannelDeficit_flat_bounds {b d : ℕ} (M : WeightedEdges b d)
    (mode : EnergyAggregation) (hM : M.Complete) {v : List (Fin b)} (hv : M.ReturnMarker v)
    (τ : (Finset (Fin d) × Finset (Finset (Fin d))) → ℝ)
    (hnonneg : ∀ c ∈ activeReturnClasses M mode v, 0 ≤ τ c)
    (hnorm : ∑ c ∈ activeReturnClasses M mode v, τ c = 1) :
    let F := fun Y : List (ReturnLetter v) => activeChannelDeficit M mode v τ (Y.map Subtype.val).flatten
    ∃ B K : ℝ, 0 ≤ B ∧ 0 ≤ K ∧ F [] = 0 ∧
      (∀ Y, |F Y| ≤ B * (Y.map fun y => (y.val.length : ℝ)).sum) ∧
      ∀ U V, F (U ++ V) ≤ F U + F V ∧ F U + F V - K ≤ F (U ++ V) := by
  classical
  let S := activeReturnClasses M mode v
  let m := uniformMeanEnergy (M.energy mode)
  let f (c : Finset (Fin d) × Finset (Finset (Fin d))) (Y : List (ReturnLetter v)) :=
    let w := (Y.map Subtype.val).flatten
    M.orbitEnergy mode c.1 c.2 w - m * w.length
  let F (Y : List (ReturnLetter v)) := activeChannelDeficit M mode v τ (Y.map Subtype.val).flatten
  have hF (Y) : F Y = ∑ c ∈ S, τ c * f c Y := activeChannelDeficit_eq_sum M mode v τ hnorm _
  have hret (Y : List (ReturnLetter v)) (y) (hy : y ∈ Y.map Subtype.val) :
      FirstReturnWord v y := by
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp hy
    exact x.property
  have hlen (Y : List (ReturnLetter v)) :
      ((Y.map Subtype.val).flatten.length : ℝ) = (Y.map fun y => (y.val.length : ℝ)).sum := by
    simp only [List.length_flatten, Nat.cast_list_sum, List.map_map]
    rfl
  obtain ⟨B,hB,hBnd⟩ := exists_returnOrbitEnergy_abs_lengthBound M hM
  have hf_len (c) (hc : c ∈ S) (Y) : |f c Y| ≤
      (B+|m|) * ((Y.map Subtype.val).flatten.length : ℝ) := by
    obtain ⟨hJ, ⟨C,hC,he⟩, _⟩ := (Finset.mem_filter.mp hc).2
    have h := hBnd mode c.1 v hJ hv ⟨C,hC⟩ (Y.map Subtype.val) (hret Y)
    rw [← he] at h
    have hm : |m * ((Y.map Subtype.val).flatten.length : ℝ)| =
        |m| * ((Y.map Subtype.val).flatten.length : ℝ) := by
      have hlen_nonneg : 0 ≤ ((Y.map Subtype.val).flatten.length : ℝ) := Nat.cast_nonneg _
      rw [abs_mul, abs_of_nonneg hlen_nonneg]
    change |M.orbitEnergy mode c.1 c.2 (Y.map Subtype.val).flatten -
      m * ((Y.map Subtype.val).flatten.length : ℝ)| ≤ _
    calc
      _ ≤ |M.orbitEnergy mode c.1 c.2 (Y.map Subtype.val).flatten| +
          |m * ((Y.map Subtype.val).flatten.length : ℝ)| := by
        simpa only [sub_eq_add_neg, abs_neg] using abs_add_le
          (M.orbitEnergy mode c.1 c.2 (Y.map Subtype.val).flatten)
          (-(m * ((Y.map Subtype.val).flatten.length : ℝ)))
      _ ≤ B * ((Y.map Subtype.val).flatten.length : ℝ) +
          |m| * ((Y.map Subtype.val).flatten.length : ℝ) := by rw [hm]; exact add_le_add_left h _
      _ = _ := (add_mul _ _ _).symm
  have hk (c : ↥S) :
      ∃ K : ℝ, 0 ≤ K ∧ ∀ U V, f c.val (U ++ V) ≤ f c.val U + f c.val V ∧
        f c.val U + f c.val V ≤ f c.val (U ++ V) + K := by
    obtain ⟨hJ,⟨C,hC,he⟩,_⟩ := (Finset.mem_filter.mp c.property).2
    obtain ⟨K,hK,hcut⟩ := exists_returnOrbitEnergy_cut M mode hJ hv
    refine ⟨K,hK,fun U V => ?_⟩
    have h := hcut ⟨C,hC⟩ (U.map Subtype.val) (V.map Subtype.val) (hret U) (hret V)
    simp only [f,← he,List.map_append,List.flatten_append,List.length_append,Nat.cast_add] at h ⊢
    exact ⟨by linarith only [h.1],by linarith only [h.2]⟩
  choose k hk0 hcut using hk
  let K := ∑ c : ↥S, k c
  have hK : 0 ≤ K := Finset.sum_nonneg (fun c _ => hk0 c)
  have hKc (c) (hc : c ∈ S) : k ⟨c,hc⟩ ≤ K :=
    Finset.single_le_sum (fun c _ => hk0 c) (Finset.mem_univ (⟨c,hc⟩ : ↥S))
  refine ⟨B+|m|,K,add_nonneg hB (abs_nonneg _),hK,?_,?_,?_⟩
  · simp [activeChannelDeficit,WeightedEdges.orbitEnergy]
  · intro Y
    change |F Y| ≤ (B+|m|) * (Y.map fun y => (y.val.length : ℝ)).sum
    rw [hF,← hlen]
    calc
      _ ≤ ∑ c ∈ S, |τ c * f c Y| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ c ∈ S, τ c * ((B+|m|) * ((Y.map Subtype.val).flatten.length : ℝ)) := by
        apply Finset.sum_le_sum
        intro c hc
        rw [abs_mul,abs_of_nonneg (hnonneg c hc)]
        exact mul_le_mul_of_nonneg_left (hf_len c hc Y) (hnonneg c hc)
      _ = _ := by rw [← Finset.sum_mul, show (∑ c ∈ S, τ c) = 1 from hnorm, one_mul]
  · intro U V
    change F (U ++ V) ≤ F U + F V ∧ F U + F V - K ≤ F (U ++ V)
    rw [hF (U ++ V), hF U, hF V]
    constructor
    · rw [← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro c hc
      rw [← mul_add]
      exact mul_le_mul_of_nonneg_left (hcut ⟨c,hc⟩ U V).1 (hnonneg c hc)
    · have h : (∑ c ∈ S, τ c * (f c U + f c V)) ≤
          ∑ c ∈ S, τ c * (f c (U ++ V) + K) := by
        apply Finset.sum_le_sum
        intro c hc
        exact mul_le_mul_of_nonneg_left
          ((hcut ⟨c,hc⟩ U V).2.trans (add_le_add_right (hKc c hc) _)) (hnonneg c hc)
      simp only [mul_add, Finset.sum_add_distrib] at h
      rw [← Finset.sum_mul, show (∑ c ∈ S, τ c) = 1 from hnorm, one_mul] at h
      linarith only [h]

/-- The active combination inherits the uniform bounded mean. -/
theorem activeChannelDeficit_expect_bounds {b d : ℕ} (M : WeightedEdges b d)
    (mode : EnergyAggregation) (hb : 2 ≤ b) (hM : M.Complete)
    {v : List (Fin b)} (hv : M.ReturnMarker v)
    (τ : (Finset (Fin d) × Finset (Finset (Fin d))) → ℝ)
    (hnonneg : ∀ c ∈ activeReturnClasses M mode v, 0 ≤ τ c)
    (hnorm : ∑ c ∈ activeReturnClasses M mode v, τ c = 1) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ n,
      0 ≤ returnExpectation v n (activeChannelDeficit M mode v τ) ∧
      returnExpectation v n (activeChannelDeficit M mode v τ) ≤ K := by
  classical
  let I := Finset (Fin d) × Finset (Finset (Fin d))
  let S := activeReturnClasses M mode v
  let Q := firstReturnLaw hb hv.1
  let m := uniformMeanEnergy (M.energy mode)
  let f (c : I) (w : List (Fin b)) := M.orbitEnergy mode c.1 c.2 w - m * w.length
  let F (c : ↥S) (Y : List (ReturnLetter v)) := f c.val (Y.map Subtype.val).flatten
  have hF (c : ↥S) : PlantingLengthBound (fun x : ReturnLetter v => (x.val.length : ℝ)) (F c) := by
    obtain ⟨hJ,⟨C,hC,he⟩,_⟩ := (Finset.mem_filter.mp c.property).2
    simpa only [F,f,he] using
      centeredReturnOrbitEnergy_plantingLengthBound M hM mode hJ hv ⟨C,hC⟩ m
  obtain ⟨a,K,hK,_,_,hactive,hbase⟩ := baseOrbitRates M mode hb hM hv
  have hmean (c : ↥S) (n : ℕ) :
      0 ≤ returnExpectation v n (f c.val) ∧ returnExpectation v n (f c.val) ≤ K := by
    have hc := (Finset.mem_filter.mp c.property).2
    let i : ↥(returnClasses M v) := ⟨c.val,returnClass_of_activeOrbit M v mode hc⟩
    have h := hbase i n
    rw [(hactive i).1 hc,mul_zero,zero_add] at h
    exact h
  obtain ⟨B,_,_,_,_,hLen,_⟩ := activeChannelDeficit_flat_bounds M mode hM hv τ hnonneg hnorm
  let Fτ := activeChannelDeficit M mode v τ
  have hFτ : PlantingLengthBound (fun x : ReturnLetter v => (x.val.length : ℝ))
      (fun Y => Fτ (Y.map Subtype.val).flatten) :=
    ⟨0,B,fun Y => by simpa only [zero_add] using hLen Y⟩
  refine ⟨K,hK,fun n => ?_⟩
  have he (Y : List (ReturnLetter v)) :
      Fτ (Y.map Subtype.val).flatten = ∑ c : ↥S, τ c.val * F c Y := by
    change activeChannelDeficit M mode v τ (Y.map Subtype.val).flatten = _
    rw [activeChannelDeficit_eq_sum M mode v τ hnorm]
    change (∑ c ∈ S, τ c * f c (Y.map Subtype.val).flatten) =
      ∑ c : ↥S, τ c.val * f c.val (Y.map Subtype.val).flatten
    rw [Finset.univ_eq_attach]
    exact (Finset.sum_attach S (fun c => τ c * f c (Y.map Subtype.val).flatten)).symm
  have hscale (c : ↥S) : PlantingLengthBound (fun x : ReturnLetter v => (x.val.length : ℝ))
      (fun Y => τ c.val * F c Y) := by
    obtain ⟨C,D,h⟩ := hF c
    refine ⟨|τ c.val| * C, |τ c.val| * D, fun Y => ?_⟩
    rw [abs_mul,mul_assoc,← mul_add]
    exact mul_le_mul_of_nonneg_left (h Y) (abs_nonneg _)
  have he' (c : ↥S) : plantingWeightedExpect (List.replicate n Q) (F c) =
      returnExpectation v n (f c.val) :=
    (returnExpectation_eq_plantingWeightedExpect hb hv.1
      (firstReturnWeight_length_summable hb hv.1) n _ (hF c)).symm
  have hexpect : returnExpectation v n Fτ = ∑ c : ↥S, τ c.val * returnExpectation v n (f c.val) := by
    calc
      _ = plantingWeightedExpect (List.replicate n Q) (fun Y => Fτ (Y.map Subtype.val).flatten) :=
        returnExpectation_eq_plantingWeightedExpect hb hv.1
          (firstReturnWeight_length_summable hb hv.1) n _ hFτ
      _ = plantingWeightedExpect (List.replicate n Q) (fun Y => ∑ c : ↥S, τ c.val * F c Y) :=
        congrArg (plantingWeightedExpect (List.replicate n Q)) (funext he)
      _ = ∑ c : ↥S, plantingWeightedExpect (List.replicate n Q) (fun Y => τ c.val * F c Y) :=
        plantingWeightedExpect_finsetSum _ Finset.univ _ hscale
      _ = _ := by
        apply Finset.sum_congr rfl
        intro c _
        exact (plantingWeightedExpect_const_mul _ (F c) (τ c.val)).trans (congrArg (τ c.val * ·) (he' c))
  change 0 ≤ returnExpectation v n Fτ ∧ returnExpectation v n Fτ ≤ K
  rw [hexpect]
  refine ⟨Finset.sum_nonneg (fun c _ => mul_nonneg (hnonneg _ c.property) (hmean c n).1),?_⟩
  calc
    _ ≤ ∑ c : ↥S, τ c.val * K := Finset.sum_le_sum
      (fun c _ => mul_le_mul_of_nonneg_left (hmean c n).2 (hnonneg _ c.property))
    _ = K := by
      have hnorm' : (∑ c : ↥S, τ c.val) = 1 := by
        rw [Finset.univ_eq_attach]
        exact (Finset.sum_attach S τ).trans hnorm
      rw [← Finset.sum_mul, hnorm', one_mul]

/-- A replacement affects singleton energy and the two boundary errors. -/
theorem activeChannelDeficit_replacement_bound {Ω : Type*} {ℓ : Ω → ℝ}
    (F : List Ω → ℝ) (K B : ℝ)
    (hcut : ∀ u v, F (u ++ v) ≤ F u + F v ∧ F u + F v - K ≤ F (u ++ v))
    (hB : ∀ x, |F [x]| ≤ B * ℓ x)
    (U V : List Ω) (x y : Ω) :
    |F (U ++ x :: V) - F (U ++ y :: V)| ≤ B*(ℓ x+ℓ y)+2*K := by
  have hL (x) : F U + F [x] + F V - 2*K ≤ F (U ++ x :: V) := by
    have h₁ := (hcut U [x]).2
    have h₂ := (hcut (U ++ [x]) V).2
    rw [List.append_assoc,List.singleton_append] at h₂
    linarith only [h₁,h₂]
  have hU (x) : F (U ++ x :: V) ≤ F U + F [x] + F V := by
    have h₁ := (hcut U [x]).1
    have h₂ := (hcut (U ++ [x]) V).1
    rw [List.append_assoc,List.singleton_append] at h₂
    linarith only [h₁,h₂]
  obtain ⟨hxl,hxu⟩ := abs_le.mp (hB x)
  obtain ⟨hyl,hyu⟩ := abs_le.mp (hB y)
  rw [mul_add]
  exact abs_le.mpr ⟨by linarith only [hL x,hU y,hxl,hyu],
    by linarith only [hU x,hL y,hxu,hyl]⟩


end Agafonov.Algthermo.Energy
