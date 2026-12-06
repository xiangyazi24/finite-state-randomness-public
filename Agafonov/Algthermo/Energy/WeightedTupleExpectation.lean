module
public import Agafonov.Algthermo.Energy.WeightedExpectation
public import Mathlib.Algebra.BigOperators.Fin
@[expose] public section

/-!
# Tuple sums for the planting law

The iterated evaluator for independent laws in item 5 of the energy
closing plan agrees with the single absolutely convergent tuple sum.
-/

namespace Agafonov.Algthermo.Energy

open scoped BigOperators

/-- The product weight of an iid tuple. -/
noncomputable def plantingTupleWeight {Ω : Type*} {ℓ : Ω → ℝ}
    (p : PlantingLaw Ω ℓ) {n : ℕ} (x : Fin n → Ω) : ℝ :=
  ∏ i, p.mass (x i)

/-- Independent tuple weights are nonnegative. -/
theorem plantingTupleWeight_nonneg {Ω : Type*} {ℓ : Ω → ℝ}
    (p : PlantingLaw Ω ℓ) {n : ℕ} (x : Fin n → Ω) :
    0 ≤ plantingTupleWeight p x :=
  Finset.prod_nonneg fun i _ => p.nonneg (x i)

private theorem plantingTuple_bound_cons {Ω : Type*} {ℓ : Ω → ℝ}
    {F : List Ω → ℝ} (hF : PlantingLengthBound ℓ F) (x : Ω) :
    PlantingLengthBound ℓ (fun xs => F (x :: xs)) := by
  obtain ⟨C, D, h⟩ := hF
  refine ⟨C + D * ℓ x, D, fun xs => ?_⟩
  simpa only [List.map_cons, List.sum_cons, mul_add, add_assoc] using h (x :: xs)

/-- Absolute convergence allows collapsing iid iteration into a tuple sum. -/
theorem plantingWeightedExpect_iid_hasSum {Ω : Type*} {ℓ : Ω → ℝ}
    (p : PlantingLaw Ω ℓ) (n : ℕ) (F : List Ω → ℝ) (hF : PlantingLengthBound ℓ F) :
    (Summable fun x : Fin n → Ω => ‖plantingTupleWeight p x * F (List.ofFn x)‖) ∧
    HasSum (fun x : Fin n → Ω => plantingTupleWeight p x * F (List.ofFn x))
      (plantingWeightedExpect (List.replicate n p) F) := by
  classical
  induction n generalizing F with
  | zero =>
      let : Unique (Fin 0 → Ω) :=
        { default := fun i => i.elim0
          uniq := fun x => funext fun i => i.elim0 }
      let : Fintype (Fin 0 → Ω) := Fintype.ofFinite _
      refine ⟨Summable.of_finite, ?_⟩
      have hs : Summable (fun x : Fin 0 → Ω => plantingTupleWeight p x * F (List.ofFn x)) :=
        Summable.of_finite
      have he : (∑' x : Fin 0 → Ω, plantingTupleWeight p x * F (List.ofFn x)) =
          plantingWeightedExpect (List.replicate 0 p) F := by
        rw [tsum_fintype, Fintype.sum_unique]
        simp only [plantingTupleWeight, Fin.prod_univ_zero, List.ofFn_zero, one_mul]
        rfl
      exact he ▸ hs.hasSum
  | succ n ih =>
      let G : List Ω → ℝ := fun xs => |F xs|
      have hG : PlantingLengthBound ℓ G := by
        obtain ⟨C, D, h⟩ := hF
        exact ⟨C, D, fun xs => by simpa only [G, abs_abs] using h xs⟩
      let f : Ω × (Fin n → Ω) → ℝ := fun (a, x) =>
        p.mass a * (plantingTupleWeight p x * F (a :: List.ofFn x))
      have hrow (a : Ω) : HasSum (fun x : Fin n → Ω => f (a, x))
          (p.mass a * plantingWeightedExpect (List.replicate n p) (fun xs => F (a :: xs))) :=
        ((ih (fun xs => F (a :: xs)) (plantingTuple_bound_cons hF a)).2).mul_left (p.mass a)
      have habsrow (a : Ω) : HasSum (fun x : Fin n → Ω => ‖f (a, x)‖)
          (p.mass a * plantingWeightedExpect (List.replicate n p) (fun xs => G (a :: xs))) := by
        have h := ((ih (fun xs => G (a :: xs)) (plantingTuple_bound_cons hG a)).2).mul_left
          (p.mass a)
        have he : (fun x : Fin n → Ω => ‖f (a, x)‖) =
            fun x => p.mass a * (plantingTupleWeight p x * G (a :: List.ofFn x)) := by
          funext x
          simp only [f, G, Real.norm_eq_abs, abs_mul, abs_of_nonneg (p.nonneg a),
            abs_of_nonneg (plantingTupleWeight_nonneg p x)]
        rw [he]
        exact h
      have habs : Summable (fun z : Ω × (Fin n → Ω) => ‖f z‖) := by
        apply (summable_prod_of_nonneg (fun z => norm_nonneg (f z))).mpr
        refine ⟨fun a => (habsrow a).summable, ?_⟩
        simp_rw [(habsrow _).tsum_eq]
        exact (plantingWeightedExpect_integrand_summable p (List.replicate n p) hG).of_norm
      have hsum : HasSum f (plantingWeightedExpect (List.replicate (n + 1) p) F) := by
        have he : (∑' z, f z) = plantingWeightedExpect (List.replicate (n + 1) p) F := by
          rw [habs.of_norm.tsum_prod' (fun a => (hrow a).summable),
            List.replicate_succ, plantingWeightedExpect]
          exact tsum_congr fun a => (hrow a).tsum_eq
        exact he ▸ habs.of_norm.hasSum
      let e : (Ω × (Fin n → Ω)) ≃ (Fin (n + 1) → Ω) :=
        Fin.consEquiv (fun _ : Fin (n + 1) => Ω)
      have hsplit (z : Ω × (Fin n → Ω)) :
          plantingTupleWeight p (e z) * F (List.ofFn (e z)) = f z := by
        rcases z with ⟨a, x⟩
        let t : Fin (n+1) → Ω := Fin.cons a x
        have ht0 : t 0 = a := rfl
        have hts (i : Fin n) : t i.succ = x i := rfl
        change (∏ i : Fin (n+1), p.mass (t i)) * F (List.ofFn t) =
          p.mass a * ((∏ i, p.mass (x i)) * F (a :: List.ofFn x))
        rw [Fin.prod_univ_succ, List.ofFn_succ, ht0]
        simp only [hts,mul_assoc]
      constructor
      · apply e.summable_iff.mp
        change Summable fun z => ‖plantingTupleWeight p (e z) * F (List.ofFn (e z))‖
        simp only [hsplit]
        exact habs
      · apply e.hasSum_iff.mp
        change HasSum (fun z => plantingTupleWeight p (e z) * F (List.ofFn (e z))) _
        simp only [hsplit]
        exact hsum

/-- Grouping finitely many iid slots gives a law with the sum of their lengths
as its length variable. -/
noncomputable def plantingIIDTupleLaw {Ω : Type*} {ℓ : Ω → ℝ} (p : PlantingLaw Ω ℓ)
    (hℓ : ∀ x, 0 ≤ ℓ x) (n : ℕ) :
    PlantingLaw (Fin n → Ω) (fun x => ((List.ofFn x).map ℓ).sum) where
  mass := plantingTupleWeight p
  nonneg := plantingTupleWeight_nonneg p
  total := by
    have hF : PlantingLengthBound ℓ (fun _ => (1 : ℝ)) := by
      refine ⟨1, 0, fun _ => ?_⟩
      simp only [abs_one, zero_mul, add_zero, le_refl]
    simpa only [mul_one, plantingWeightedExpect_const] using
      (plantingWeightedExpect_iid_hasSum p n (fun _ => (1 : ℝ)) hF).2
  moment_summable := by
    have hF : PlantingLengthBound ℓ (fun xs => (xs.map ℓ).sum) := by
      refine ⟨0, 1, fun xs => ?_⟩
      have hp : 0 ≤ (xs.map ℓ).sum := by
        apply List.sum_nonneg
        intro r hr
        obtain ⟨x, _, rfl⟩ := List.mem_map.mp hr
        exact hℓ x
      simp only [abs_of_nonneg hp, one_mul, zero_add, le_refl]
    exact (plantingWeightedExpect_iid_hasSum p n (fun xs => (xs.map ℓ).sum) hF).2.summable


end Agafonov.Algthermo.Energy
