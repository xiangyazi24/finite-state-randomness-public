module
public import Agafonov.Algthermo.Energy.OrbitEnergy
public import Agafonov.Algthermo.Energy.ReturnOrbitAction
public import Agafonov.Algthermo.Energy.WeightedExpectation
public import Agafonov.Algthermo.MatrixRunEnergy
public import Agafonov.Algthermo.TropicalRunEnergy
@[expose] public section

/-!
# Length bounds for return-channel energies

A nonempty restricted run family has energy between one legal run's
weight and the complete automaton's word energy. For the channels of
§4 of *Partition functions of finite-state energies and loss of
normality*, the resulting length bound passes to orbit averages and
to the observables of the return-word evaluator.
-/

namespace Agafonov.Algthermo.Energy

open Algthermo
open scoped BigOperators Classical

variable {b d : ℕ} (M : WeightedEdges b d)

/-- The weight of a permitted legal run is a lower bound in either mode. -/
theorem tropicalRunWeight_le_runSize_of_permitted (mode : EnergyAggregation)
    (w : List (Fin b)) (p : (Fin (w.length + 1) → Fin d) → Prop)
    (x : Fin (w.length + 1) → Fin d) (hx : M.Legal w x) (hp : p x) :
    M.tropicalRunWeight w x ≤ M.runSize mode w p := by
  classical
  let L := Finset.univ.filter fun q => M.Legal w q ∧ p q
  have hxL : x ∈ L := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx, hp⟩
  cases mode with
  | matrixProduct =>
    let W := M.tropicalRunWeight w
    change W x ≤ logBits (∑ q ∈ L, (2 : ℝ) ^ W q)
    have htwo : (0 : ℝ) < 2 := by norm_num
    have hlog : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
    have hsum : (2 : ℝ) ^ W x ≤ ∑ q ∈ L, (2 : ℝ) ^ W q :=
      Finset.single_le_sum (fun q _ => Real.rpow_nonneg htwo.le (W q)) hxL
    calc
      W x = logBits ((2 : ℝ) ^ W x) := by
        unfold logBits
        rw [Real.log_rpow htwo, mul_div_cancel_right₀ _ hlog.ne']
      _ ≤ _ := div_le_div_of_nonneg_right
        (Real.log_le_log (Real.rpow_pos_of_pos htwo _) hsum) hlog.le
  | tropical =>
    change M.tropicalRunWeight w x ≤ sSup (M.tropicalRunWeight w '' (L : Set _))
    have hbounded : BddAbove (M.tropicalRunWeight w '' (L : Set _)) :=
      ((Finset.finite_toSet L).image _).bddAbove
    exact le_csSup hbounded ⟨x, hxL, rfl⟩

/-- One nonnegative constant works in both aggregation modes and for
every nonempty family of restricted runs on a nonempty word. -/
theorem exists_runSize_abs_lengthBound (hM : M.Complete) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (mode : EnergyAggregation) (w : List (Fin b)),
      w ≠ [] → ∀ p : (Fin (w.length + 1) → Fin d) → Prop,
      (∃ x, M.Legal w x ∧ p x) → |M.runSize mode w p| ≤ B * (w.length : ℝ) := by
  obtain ⟨E, hE, hweight⟩ := M.exists_tropicalEdgeBound
  obtain ⟨A, hA⟩ := (matrixWordEnergy M hM).2.2
  obtain ⟨T, hT⟩ := (M.tropical_isWordEnergy hM).2.2
  let B := max E (max A T)
  have hEB : E ≤ B := le_max_left _ _
  have hAB : A ≤ B := (le_max_left A T).trans (le_max_right _ _)
  have hTB : T ≤ B := (le_max_right A T).trans (le_max_right _ _)
  refine ⟨B, hE.trans hEB, ?_⟩
  intro mode w hw p hp
  have hlen : 0 ≤ (w.length : ℝ) := Nat.cast_nonneg _
  have hfull : M.energy mode w ≤ B * (w.length : ℝ) := by
    cases mode with
    | matrixProduct =>
      exact (le_abs_self _).trans ((hA w).trans (mul_le_mul_of_nonneg_right hAB hlen))
    | tropical =>
      exact (le_abs_self _).trans ((hT w).trans (mul_le_mul_of_nonneg_right hTB hlen))
  have heq : M.runSize mode w (fun _ => True) = M.energy mode w := by
    cases w with
    | nil => exact (hw rfl).elim
    | cons _ _ => rfl
  have hup : M.runSize mode w p ≤ B * (w.length : ℝ) :=
    (runSize_le_of_imp M mode w p (fun _ => True) hp (fun _ _ => trivial)).trans
      (heq.symm ▸ hfull)
  obtain ⟨x, hx, hxP⟩ := hp
  have hlo : -(B * (w.length : ℝ)) ≤ M.runSize mode w p :=
    (neg_le_neg (mul_le_mul_of_nonneg_right hEB hlen)).trans
      ((abs_le.mp (M.tropicalRunWeight_bound E hweight w x)).1.trans
        (tropicalRunWeight_le_runSize_of_permitted M mode w p x hx hxP))
  exact abs_le.mpr ⟨hlo, hup⟩

/-- A common absolute bound on the channel energies bounds their
orbit average on a nonempty word. -/
theorem orbitEnergy_abs_le_of_runSize_bound (mode : EnergyAggregation)
    (J : Finset (Fin d)) (O : Finset (Finset (Fin d))) (hO : O.Nonempty)
    (w : List (Fin b)) (hw : w ≠ []) (B : ℝ)
    (hbound : ∀ C ∈ O, |M.runSize mode w (fun q => q 0 ∈ C ∧ ∀ t, q t ∈ J)| ≤ B) :
    |M.orbitEnergy mode J O w| ≤ B := by
  let f (C : Finset (Fin d)) := M.runSize mode w (fun q => q 0 ∈ C ∧ ∀ t, q t ∈ J)
  have heq : M.orbitEnergy mode J O w = (∑ C ∈ O, f C) / (O.card : ℝ) := by
    cases w with
    | nil => exact (hw rfl).elim
    | cons _ _ => rfl
  have hcard : 0 < (O.card : ℝ) := Nat.cast_pos.mpr hO.card_pos
  rw [heq, abs_div, abs_of_nonneg hcard.le]
  apply (div_le_iff₀ hcard).mpr
  calc
    _ ≤ ∑ C ∈ O, |f C| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _C ∈ O, B := Finset.sum_le_sum hbound
    _ = B * (O.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]

/-- The orbit energy inherits the common linear length bound whenever
each of its starting clusters admits internal runs. -/
theorem exists_orbitEnergy_abs_lengthBound (hM : M.Complete) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (mode : EnergyAggregation) (J : Finset (Fin d))
      (O : Finset (Finset (Fin d))) (w : List (Fin b)),
      O.Nonempty → (∀ C ∈ O, ∃ x : Fin (w.length + 1) → Fin d,
        M.Legal w x ∧ x 0 ∈ C ∧ ∀ t, x t ∈ J) →
      |M.orbitEnergy mode J O w| ≤ B * (w.length : ℝ) := by
  obtain ⟨B, hB, hrun⟩ := exists_runSize_abs_lengthBound M hM
  refine ⟨B, hB, ?_⟩
  intro mode J O w hO hr
  by_cases hw : w = []
  · subst w
    change |(0 : ℝ)| ≤ B * (([] : List (Fin b)).length : ℝ)
    simp only [List.length_nil, Nat.cast_zero, abs_zero, mul_zero, le_refl]
  · exact orbitEnergy_abs_le_of_runSize_bound M mode J O hO w hw _
      (fun C hC => hrun mode w hw _ (hr C hC))

/-- Every orbit cluster has a permissible run on every concatenation
of first-return words. -/
theorem returnOrbit_permitted_run {J : Finset (Fin d)} {v : List (Fin b)}
    (hJ : M.CompleteComponent J) (hv : M.ReturnMarker v)
    (C : ↥(M.columnClusters J v)) (Y : List (List (Fin b)))
    (hY : ∀ y ∈ Y, FirstReturnWord v y) {D : Finset (Fin d)}
    (hD : D ∈ M.returnOrbit J v C.val) :
    ∃ x : Fin (Y.flatten.length + 1) → Fin d,
      M.Legal Y.flatten x ∧ x 0 ∈ D ∧ ∀ t, x t ∈ J := by
  obtain ⟨σ, hσ⟩ := exists_returnConcatenationPermutation M hJ hv Y hY
  let D' : ↥(M.columnClusters J v) := ⟨D, (Finset.mem_filter.mp hD).1⟩
  obtain ⟨j, hj⟩ := columnCluster_nonempty M (σ D').property
  obtain ⟨i, hi, q, hq, hs, hqi, _⟩ := (hσ D' j).2 hj
  exact ⟨q, hq, hqi.symm ▸ hi, hs⟩

/-- The common linear bound specializes to the actual return-orbit
energies, with no extra run hypothesis. -/
theorem exists_returnOrbitEnergy_abs_lengthBound (hM : M.Complete) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (mode : EnergyAggregation) (J : Finset (Fin d)) (v : List (Fin b)),
      M.CompleteComponent J → M.ReturnMarker v → ∀ (C : ↥(M.columnClusters J v))
      (Y : List (List (Fin b))), (∀ y ∈ Y, FirstReturnWord v y) →
      |M.orbitEnergy mode J (M.returnOrbit J v C.val) Y.flatten| ≤ B * (Y.flatten.length : ℝ) := by
  obtain ⟨B, hB, hbound⟩ := exists_orbitEnergy_abs_lengthBound M hM
  refine ⟨B, hB, ?_⟩
  intro mode J v hJ hv C Y hY
  exact hbound mode J (M.returnOrbit J v C.val) Y.flatten
    ⟨C.val, returnOrbit_self_mem M hJ hv C⟩
    (fun _ hD => returnOrbit_permitted_run M hJ hv C Y hY hD)

private theorem length_groupedReturns {Ω : Type*} (pack : Ω → List (List (Fin b)))
    (X : List Ω) :
    (((X.map pack).flatten).flatten.length : ℝ) =
      (X.map fun x => ((pack x).flatten.length : ℝ)).sum := by
  induction X with
  | nil => simp only [List.map_nil,List.flatten_nil,List.length_nil,Nat.cast_zero,List.sum_nil]
  | cons x X ih =>
    simp only [List.map_cons, List.flatten_cons, List.flatten_append, List.length_append,
      Nat.cast_add, ih, List.sum_cons]

/-- Centering by any fixed per-letter rate preserves a linear bound on
the planting observable for arbitrary batches of first-return words. -/
theorem centeredGroupedReturnOrbitEnergy_plantingLengthBound {Ω : Type*}
    (hM : M.Complete) (mode : EnergyAggregation)
    {J : Finset (Fin d)} {v : List (Fin b)} (hJ : M.CompleteComponent J)
    (hv : M.ReturnMarker v) (C : ↥(M.columnClusters J v)) (m : ℝ)
    (pack : Ω → List (List (Fin b))) (hpack : ∀ x y, y ∈ pack x → FirstReturnWord v y) :
    PlantingLengthBound (fun x => ((pack x).flatten.length : ℝ))
      (fun X => let w := (X.map pack).flatten.flatten
        M.orbitEnergy mode J (M.returnOrbit J v C.val) w - m * (w.length : ℝ)) := by
  obtain ⟨B, _, hbound⟩ := exists_returnOrbitEnergy_abs_lengthBound M hM
  refine ⟨0, B + |m|, fun X => ?_⟩
  let Y := (X.map pack).flatten
  let w := Y.flatten
  let e := M.orbitEnergy mode J (M.returnOrbit J v C.val) w
  have hY : ∀ y ∈ Y, FirstReturnWord v y := by
    intro y hy
    obtain ⟨W, hW, hyW⟩ := List.mem_flatten.mp hy
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp hW
    exact hpack x y hyW
  have hlen := length_groupedReturns pack X
  have h := hbound mode J v hJ hv C Y hY
  change |e - m * (w.length : ℝ)| ≤ 0 + (B + |m|) * _
  rw [zero_add, ← hlen]
  calc
    _ ≤ |e| + |m * (w.length : ℝ)| := by
      simpa only [sub_eq_add_neg, abs_neg] using abs_add_le e (-(m * (w.length : ℝ)))
    _ ≤ B * (w.length : ℝ) + |m| * (w.length : ℝ) := by
      rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg w.length : (0 : ℝ) ≤ w.length)]
      exact add_le_add_left h _
    _ = (B + |m|) * (w.length : ℝ) := (add_mul _ _ _).symm

private theorem flatten_map_singleton_return {Ω α : Type*} (f : Ω → α) (X : List Ω) :
    (X.map fun x => [f x]).flatten = X.map f := by
  induction X with
  | nil => rfl
  | cons x X ih =>
    change f x :: (X.map fun a => [f a]).flatten = f x :: X.map f
    rw [ih]

/-- The centered observable on individual returns has the length
bound required by the frozen expectation and the planting evaluator. -/
theorem centeredReturnOrbitEnergy_plantingLengthBound (hM : M.Complete)
    (mode : EnergyAggregation) {J : Finset (Fin d)} {v : List (Fin b)}
    (hJ : M.CompleteComponent J) (hv : M.ReturnMarker v)
    (C : ↥(M.columnClusters J v)) (m : ℝ) :
    PlantingLengthBound (fun y : {y : List (Fin b) // FirstReturnWord v y} => (y.val.length : ℝ))
      (fun Y => let w := (Y.map Subtype.val).flatten
        M.orbitEnergy mode J (M.returnOrbit J v C.val) w - m * (w.length : ℝ)) := by
  let pack (x : {y : List (Fin b) // FirstReturnWord v y}) := [x.val]
  have hpack (x : {y : List (Fin b) // FirstReturnWord v y}) (y : List (Fin b))
      (hy : y ∈ pack x) : FirstReturnWord v y := by
    have he : y = x.val := List.mem_singleton.mp hy
    exact he.symm ▸ x.property
  simpa only [pack, List.flatten_cons, List.flatten_nil, List.append_nil,
    flatten_map_singleton_return] using
    centeredGroupedReturnOrbitEnergy_plantingLengthBound M hM mode hJ hv C m pack hpack

end Agafonov.Algthermo.Energy
