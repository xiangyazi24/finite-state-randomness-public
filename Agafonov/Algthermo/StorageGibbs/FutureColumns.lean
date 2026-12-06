module
public import Agafonov.Algthermo.StorageGibbs.EmissionMarginals
public import Agafonov.Algthermo.StorageGibbs.ObservationOperator
public import Mathlib.Order.Lattice.Nat
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
@[expose] public section

/-!
# Future observation columns of a hidden Markov presentation

The reachable and observable spaces in *Gibbs-generic likelihood
ratios*, §4, have a finite set of observation words of one common
length. Their column operators preserve the observations that
annihilate all stationary-reachable rows.
-/

namespace Agafonov.Algthermo.StorageGibbs

open Algthermo
open scoped BigOperators Matrix

noncomputable section

variable {b d : ℕ} (M : Fin b → Matrix (Fin d) (Fin d) ℝ)

/-- The vector of probabilities of a word from the individual states. -/
def futureColumn (w : List (Fin b)) : Fin d → ℝ :=
  emissionProduct M w *ᵥ 1

/-- The column action shifts the suffix by the acting word. -/
theorem futureColumn_mulVec (u v : List (Fin b)) :
    emissionProduct M u *ᵥ futureColumn M v = futureColumn M (u++v) := by
  rw [futureColumn, futureColumn, emissionProduct_append, Matrix.mulVec_mulVec]

/-- The span of the columns from words of one length. -/
def futureLevel (n : ℕ) : Submodule ℝ (Fin d → ℝ) :=
  Submodule.span ℝ (Set.range fun w : Fin n → Fin b => futureColumn M (List.ofFn w))

/-- The span of all future columns. -/
def futureSpace : Submodule ℝ (Fin d → ℝ) :=
  Submodule.span ℝ (Set.range (futureColumn M))

private theorem futureLevel_mono (hP : hiddenTransition M ∈ Matrix.rowStochastic ℝ (Fin d)) :
    Monotone (futureLevel M) := by
  intro n m hnm
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hnm
  apply Submodule.span_le.mpr
  rintro _ ⟨u,rfl⟩
  have he : futureColumn M (List.ofFn u) =
      ∑ v : Fin k → Fin b, futureColumn M (List.ofFn u ++ List.ofFn v) := by
    funext i
    simpa only [futureColumn, Matrix.mulVec, dotProduct, Pi.one_apply, mul_one,
      stateEmissionMass, Finset.sum_apply] using (stateEmissionMass_sum_suffix M hP i _ k).symm
  change futureColumn M (List.ofFn u) ∈ futureLevel M (n+k)
  rw [he]
  apply Submodule.sum_mem
  intro v _
  apply Submodule.subset_span
  exact ⟨Fin.append u v, by simp only [List.ofFn_fin_append]⟩

/-- Finite dimension and stochastic suffix extension give one common
length whose word columns span all the future observations. -/
theorem futureSpace_eq_level (hP : hiddenTransition M ∈ Matrix.rowStochastic ℝ (Fin d)) :
    ∃ k, futureSpace M = futureLevel M k := by
  let f := fun n => Module.finrank ℝ (futureLevel M n)
  have hb : BddAbove (Set.range f) := ⟨Module.finrank ℝ (Fin d → ℝ), by
    rintro _ ⟨n,rfl⟩
    exact Submodule.finrank_le _⟩
  obtain ⟨k,hk⟩ := Nat.sSup_mem (Set.range_nonempty f) hb
  have hfk (n : ℕ) : f n ≤ f k := by
    rw [hk]
    exact le_csSup hb (Set.mem_range_self n)
  refine ⟨k,le_antisymm ?_ ?_⟩
  · apply Submodule.span_le.mpr
    rintro _ ⟨w,rfl⟩
    have mem : futureColumn M w ∈ futureLevel M w.length :=
      Submodule.subset_span ⟨w.get, by simp only [List.ofFn_get]⟩
    rcases le_total w.length k with h | h
    · exact futureLevel_mono M hP h mem
    · have he : futureLevel M k = futureLevel M w.length :=
        Submodule.eq_of_le_of_finrank_le (futureLevel_mono M hP h) (hfk _)
      rwa [he]
  · apply Submodule.span_le.mpr
    rintro _ ⟨u,rfl⟩
    exact Submodule.subset_span (Set.mem_range_self _)

/-- Taking the dot product with a fixed row is linear in the observation column. -/
def rowObservation (v : Fin d → ℝ) : (Fin d → ℝ) →ₗ[ℝ] ℝ where
  toFun := fun f => dotProduct v f
  map_add' a c := by simp [dotProduct, mul_add, Finset.sum_add_distrib]
  map_smul' t f := by
    simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul, dotProduct, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring

/-- The future observables of conditional mean zero after every prefix. -/
def futureCentered (π : Fin d → ℝ) : Submodule ℝ (Fin d → ℝ) :=
  futureSpace M ⊓ ⨅ w : List (Fin b),
    (rowObservation (π ᵥ* emissionProduct M w)).ker

/-- The defining zero-mean condition on a centered future column. -/
theorem mem_futureCentered {π v : Fin d → ℝ} :
    v ∈ futureCentered M π ↔
      v ∈ futureSpace M ∧ ∀ w, dotProduct (π ᵥ* emissionProduct M w) v = 0 := by
  simp only [futureCentered, Submodule.mem_inf, Submodule.mem_iInf, LinearMap.mem_ker]
  rfl

/-- The word operation maps the future space to itself. -/
theorem futureSpace_mulVec {u : List (Fin b)} {v : Fin d → ℝ}
    (hv : v ∈ futureSpace M) : emissionProduct M u *ᵥ v ∈ futureSpace M := by
  have h : futureSpace M ≤ (futureSpace M).comap (emissionProduct M u).mulVecLin := by
    apply Submodule.span_le.mpr
    rintro _ ⟨w,rfl⟩
    change emissionProduct M u *ᵥ futureColumn M w ∈ futureSpace M
    rw [futureColumn_mulVec]
    exact Submodule.subset_span (Set.mem_range_self _)
  exact h hv

/-- Word multiplication preserves zero conditional means and the future column span. -/
theorem futureCentered_mulVec {π v : Fin d → ℝ} {u : List (Fin b)}
    (hv : v ∈ futureCentered M π) : emissionProduct M u *ᵥ v ∈ futureCentered M π := by
  obtain ⟨hF,hmean⟩ := (mem_futureCentered M).mp hv
  refine (mem_futureCentered M).mpr ⟨futureSpace_mulVec M hF, fun w => ?_⟩
  rw [Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, ← emissionProduct_append]
  exact hmean (w++u)

/-- Restrict the word operator to the centered future column space. -/
def centeredWordOperator (π : Fin d → ℝ) (u : List (Fin b)) :
    futureCentered M π →L[ℝ] futureCentered M π :=
  (((emissionProduct M u).mulVecLin).restrict
    (fun _ hv => futureCentered_mulVec M (u := u) hv)).toContinuousLinearMap

/-- The restricted word operators multiply across cuts. -/
theorem centeredWordOperator_append (π : Fin d → ℝ) (u v : List (Fin b)) :
    centeredWordOperator M π (u++v) =
      (centeredWordOperator M π u).comp (centeredWordOperator M π v) := by
  apply ContinuousLinearMap.ext
  intro f
  apply Subtype.ext
  change emissionProduct M (u++v) *ᵥ f.val =
    emissionProduct M u *ᵥ (emissionProduct M v *ᵥ f.val)
  rw [emissionProduct_append, Matrix.mulVec_mulVec]

end

end Agafonov.Algthermo.StorageGibbs
