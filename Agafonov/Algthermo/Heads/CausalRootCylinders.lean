module
public import Agafonov.Algthermo.Heads.FairRootCylinders
public import Agafonov.Algthermo.SelectorFreshWords
@[expose] public section

/-!
# Fresh coordinates after a causal source prefix

The stopped selector arguments in *Selection-based multi-head
Kamae–Weiss* (§§3.9.2–3) reveal a physical prefix and then query
fresh rank and discarded-letter roots. A prescribed prefix pins
exactly its replayed queries, even when some addresses repeat.
-/

namespace Agafonov.Algthermo.Heads

open Algthermo MeasureTheory
open scoped ENNReal

/-- The physical prefix of a causal reader is the cylinder of its
queried coordinates on the prescribed word. -/
theorem causalRootCylinder_eq {I : Type*} (read : List (Fin 2) → I)
    (x : ℕ → Fin 2) (n : ℕ) :
    {ω : I → Fin 2 | freshQueryWord read ω n = prefixList x n} =
      {ω | ∀ j : Fin n, ω (read (prefixList x j.val)) = x j.val} := by
  ext ω
  change freshQueryWord read ω n = prefixList x n ↔ _
  rw [freshQueryWord_iff]
  exact ⟨fun h i => h i.val i.isLt,fun h j hj => h ⟨j,hj⟩⟩

/-- A fixed causal prefix leaves every injective list of unread root
coordinates uniformly distributed jointly with that prefix. -/
theorem causalRootCylinder_fresh_mass {I : Type*} [DecidableEq I]
    {α : Type*} [Fintype α] (read : List (Fin 2) → I)
    (x : ℕ → Fin 2) (n : ℕ) (a : α → I) (v : α → Fin 2)
    (ha : Function.Injective a) (hnew : ∀ j < n, ∀ i, read (prefixList x j) ≠ a i) :
    fairRootLaw I {ω | freshQueryWord read ω n = prefixList x n ∧ (∀ i, ω (a i) = v i)} =
      fairRootLaw I {ω | freshQueryWord read ω n = prefixList x n} *
        ((2 : ℝ≥0∞)⁻¹)^Fintype.card α := by
  have he : {ω : I → Fin 2 | freshQueryWord read ω n = prefixList x n ∧ (∀ i, ω (a i) = v i)} =
      {ω | (∀ j : Fin n, ω (read (prefixList x j.val)) = x j.val) ∧ (∀ i, ω (a i) = v i)} := by
    ext ω
    exact and_congr (Iff.of_eq (congrArg (fun S : Set (I → Fin 2) => ω ∈ S)
      (causalRootCylinder_eq read x n))) Iff.rfl
  rw [he,causalRootCylinder_eq]
  exact fairRoot_query_mass (fun j : Fin n => read (prefixList x j.val)) a
    (fun j => x j.val) v ha (fun j i => hnew j.val j.isLt i)

/-- A reader using distinct coordinates on the prescribed finite word
gives that word its uniform mass under the infinite root law as well. -/
theorem causalRootCylinder_uniform {I : Type*} [DecidableEq I] (read : List (Fin 2) → I)
    (x : ℕ → Fin 2) (n : ℕ)
    (hread : Function.Injective (fun j : Fin n => read (prefixList x j.val))) :
    fairRootLaw I {ω | freshQueryWord read ω n = prefixList x n} = ((2 : ℝ≥0∞)⁻¹)^n := by
  rw [causalRootCylinder_eq]
  simpa only [Fintype.card_fin] using fairRoot_injective_mass
    (fun j : Fin n => read (prefixList x j.val)) (fun j => x j.val) hread

end Agafonov.Algthermo.Heads
