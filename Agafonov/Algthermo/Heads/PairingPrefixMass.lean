module
public import Agafonov.Algthermo.Heads.PairingDataRoots
@[expose] public section

/-!
# Exact data-prefix mass at fixed flags

For the adaptive three-head separation (§7.2), a finite prefix
of the data columns imposes one compatibility equation at each
internal copy and one fresh fair constraint at each remaining
copy. This formula separates the flag restrictions from the
independent data-root probabilities.
-/

namespace Agafonov.Algthermo.Heads

open MeasureTheory
open scoped Classical ENNReal

noncomputable section

/-- The exterior copies use distinct roots independent of the
observed first-column data. -/
def exteriorCopyRoots (address : ℕ → Sum ℕ ℕ) (a b : Finset ℕ) : Finset ℕ :=
  b.filter (fun j => ∀ i ∈ a, address j ≠ Sum.inl i)

/-- Prescribed first- and second-column data agree on any
shared data roots. -/
def copyRootCompatibility (address : ℕ → Sum ℕ ℕ) (mask : ℕ → Fin 2) (a b : Finset ℕ)
    (u : a → Fin 2) (v : b → Fin 2) : Prop :=
  ∀ i : a, ∀ j : b, address j.val = Sum.inl i.val → u i+mask j.val = v j

/-- An injective list of copy roots meets the first-column
prescription exactly at the compatible interior copies.
Each exterior root contributes one further fair letter. -/
theorem copyRoot_prefix_mass (address : ℕ → Sum ℕ ℕ) (mask : ℕ → Fin 2)
    (hinj : Function.Injective address) (a b : Finset ℕ) (u : a → Fin 2) (v : b → Fin 2) :
    fairRootLaw (Sum ℕ ℕ) {z |
      (∀ i : a, z (Sum.inl i.val) = u i) ∧ (∀ j : b, z (address j.val)+mask j.val = v j)} =
      if copyRootCompatibility address mask a b u v then
        fairRootLaw (Sum ℕ ℕ) {z | ∀ i : a, z (Sum.inl i.val) = u i} *
          ((2 : ℝ≥0∞)⁻¹)^(exteriorCopyRoots address a b).card
      else 0 := by
  let C := exteriorCopyRoots address a b
  let res (j : C) : b := ⟨j.val,(Finset.mem_filter.mp j.property).1⟩
  let W := {z : Sum ℕ ℕ → Fin 2 |
    (∀ i : a, z (Sum.inl i.val) = u i) ∧ (∀ j : b, z (address j.val)+mask j.val = v j)}
  have hx (j : ℕ) (hj : j ∈ b) :
      j ∈ C ∨ ∃ i : a, address j = Sum.inl i.val := by
    by_cases h : ∃ i : a, address j = Sum.inl i.val
    · exact Or.inr h
    · exact Or.inl (Finset.mem_filter.mpr ⟨hj,fun i hi hlink => h ⟨⟨i,hi⟩,hlink⟩⟩)
  by_cases hcompat : copyRootCompatibility address mask a b u v
  · rw [ite_eq_left hcompat]
    have hset : W = {z : Sum ℕ ℕ → Fin 2 |
        (∀ i : a, z (Sum.inl i.val) = u i) ∧
        (∀ j : C, z (address j.val) = v (res j)-mask j.val)} := by
      ext z
      constructor
      · rintro ⟨ha,hb⟩
        exact ⟨ha,fun j => eq_sub_iff_add_eq.mpr (hb (res j))⟩
      · rintro ⟨ha,hb⟩
        refine ⟨ha,fun j => ?_⟩
        rcases hx j.val j.property with he | ⟨i,hi⟩
        · exact eq_sub_iff_add_eq.mp (hb ⟨j.val,he⟩)
        · rw [hi,ha i]
          exact hcompat i j hi
    change fairRootLaw (Sum ℕ ℕ) W = _
    rw [hset]
    have hf := fairRoot_query_mass (fun i : a => (Sum.inl i.val : Sum ℕ ℕ))
      (fun j : C => address j.val) u (fun j => v (res j)-mask j.val)
      (fun _ _ h => Subtype.ext (hinj h))
      (fun i j h => (Finset.mem_filter.mp j.property).2 i.val i.property h.symm)
    simpa only [Fintype.card_coe] using hf
  · rw [ite_eq_right hcompat]
    have hset : W = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      rintro z ⟨ha,hb⟩
      apply hcompat
      intro i j hij
      have h := hb j
      rwa [hij,ha i] at h
    change fairRootLaw (Sum ℕ ℕ) W = _
    rw [hset,measure_empty]

/-- Conditional on the flag streams, each exterior copy contributes
one factor of one half, and each interior copy requires compatibility. -/
theorem pairingData_prefix_mass (A B : ℕ → Fin 2) (a b : Finset ℕ)
    (u : a → Fin 2) (v : b → Fin 2) :
    let U (z : Sum ℕ ℕ → Fin 2) (i : ℕ) := z (Sum.inl i)
    let V (z : Sum ℕ ℕ → Fin 2) (i : ℕ) := z (Sum.inr i)
    fairRootLaw (Sum ℕ ℕ) {z |
      (∀ i : a, U z i.val = u i) ∧ (∀ j : b, pairingCopy A B (U z) (V z) j.val = v j)} =
      if copyRootCompatibility (pairingDataAddress A B) (pairingDataMask A B) a b u v then
        fairRootLaw (Sum ℕ ℕ) {z | ∀ i : a, U z i.val = u i} *
          ((2 : ℝ≥0∞)⁻¹)^(exteriorCopyRoots (pairingDataAddress A B) a b).card
      else 0 := by
  intro U V
  have he (z : Sum ℕ ℕ → Fin 2) (j : b) :
      pairingCopy A B (U z) (V z) j.val =
        z (pairingDataAddress A B j.val)+pairingDataMask A B j.val := by
    rw [pairingCopy_dataAddress]
    cases pairingDataAddress A B j.val <;> rfl
  simp_rw [he]
  exact copyRoot_prefix_mass (pairingDataAddress A B) (pairingDataMask A B)
    (pairingDataAddress_injective A B) a b u v

end
end Agafonov.Algthermo.Heads
