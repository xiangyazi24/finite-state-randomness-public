module
public import Agafonov.Algthermo.Heads.PairingPrefixMass
public import Agafonov.Algthermo.Heads.PairingReferenceTape
@[expose] public section

/-!
# Comparing actual and independently masked pairing prefixes

The flag-column argument for the adaptive three-head separation
(§7.2) first erases a power-of-two copy's correlation in the
reference law. In a fixed data prefix, each erased internal
constraint costs at most a factor of two in the likelihood ratio.
-/

namespace Agafonov.Algthermo.Heads

open MeasureTheory
open scoped ENNReal Classical

noncomputable section

/-- The prescribed data coordinates in a physical prefix at
fixed flag streams. -/
def pairingDataCylinder (address : ℕ → Sum ℕ ℕ) (mask : ℕ → Fin 2)
    (a b : Finset ℕ) (u : a → Fin 2) (v : b → Fin 2) : Set (Sum ℕ ℕ → Fin 2) :=
  {z | (∀ i : a, z (Sum.inl i.val) = u i) ∧ (∀ j : b, z (address j.val)+mask j.val = v j)}

/-- Actual copy masks have prefix mass at most a factor of two
per power-of-two copy compared with the reference prefix mass. -/
theorem pairingPrefix_compare (A B : ℕ → Fin 2) (a b : Finset ℕ)
    (u : a → Fin 2) (v : b → Fin 2) :
    let k := (b.filter (pairingPowerCopy A B)).card
    fairRootLaw (Sum ℕ ℕ)
        (pairingDataCylinder (pairingDataAddress A B) (pairingDataMask A B) a b u v) ≤
      (2 : ℝ≥0∞)^k * fairRootLaw (Sum ℕ ℕ)
        (pairingDataCylinder (pairingReferenceAddress A B) (fun _ => 0) a b u v) := by
  intro k
  unfold pairingDataCylinder
  rw [copyRoot_prefix_mass _ _ (pairingDataAddress_injective A B) a b u v,
    copyRoot_prefix_mass (pairingReferenceAddress A B) (fun _ => 0)
      (pairingReferenceAddress_injective A B) a b u v]
  by_cases h : copyRootCompatibility (pairingDataAddress A B) (pairingDataMask A B) a b u v
  · have h' : copyRootCompatibility (pairingReferenceAddress A B) (fun _ => 0) a b u v := by
      intro i j he
      obtain ⟨hij,hpow⟩ := (pairingReferenceAddress_link A B i.val j.val).mp he
      have hv := h i j ((pairingDataAddress_link A B i.val j.val).mpr hij)
      rwa [pairingDataMask_zero_of_unmasked A B j.val hpow] at hv
    rw [ite_eq_left h,ite_eq_left h']
    let c := exteriorCopyRoots (pairingDataAddress A B) a b
    let d := exteriorCopyRoots (pairingReferenceAddress A B) a b
    have hsub : d ⊆ c ∪ b.filter (pairingPowerCopy A B) := by
      intro j hj
      obtain ⟨hb,hleft⟩ := Finset.mem_filter.mp hj
      by_cases hp : pairingPowerCopy A B j
      · exact Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨hb,hp⟩))
      · apply Finset.mem_union.mpr
        apply Or.inl
        refine Finset.mem_filter.mpr ⟨hb,fun i hi hroot => hleft i hi ?_⟩
        simpa only [pairingReferenceAddress,ite_eq_right hp] using hroot
    have hcard : d.card ≤ c.card+k :=
      (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    let f : ℝ≥0∞ := (2 : ℝ≥0∞)⁻¹
    let P := fairRootLaw (Sum ℕ ℕ) {z | ∀ i : a, z (Sum.inl i.val) = u i}
    change P*f^c.card ≤ (2 : ℝ≥0∞)^k*(P*f^d.card)
    have hf : f ≤ 1 := by dsimp [f]; norm_num
    have hp : f^(c.card+k) ≤ f^d.card := pow_le_pow_of_le_one (by positivity) hf hcard
    have htwo : (2 : ℝ≥0∞)^k*f^k = 1 := by
      rw [← mul_pow,show (2 : ℝ≥0∞)*f = 1 by exact ENNReal.mul_inv_cancel (by norm_num) (by norm_num),
        one_pow]
    calc
      _ = P*f^c.card*((2 : ℝ≥0∞)^k*f^k) := by rw [htwo,mul_one]
      _ = (2 : ℝ≥0∞)^k*(P*f^(c.card+k)) := by rw [pow_add]; ac_rfl
      _ ≤ _ := by gcongr
  · rw [ite_eq_right h]
    exact zero_le

/-- The reference data likelihood of a prescribed prefix depends
only on the flags through the endpoints of internal links. -/
theorem pairingReference_prefix_local (A B A' B' : ℕ → Fin 2) (N : ℕ)
    (a b : Finset ℕ) (u : a → Fin 2) (v : b → Fin 2)
    (ha : ∀ i ∈ a, i < N) (hb : ∀ j ∈ b, j < N)
    (hA : ∀ i < N, A i = A' i) (hB : ∀ i < N, B i = B' i) :
    fairRootLaw (Sum ℕ ℕ) (pairingDataCylinder (pairingReferenceAddress A B) (fun _ => 0) a b u v) =
      fairRootLaw (Sum ℕ ℕ) (pairingDataCylinder (pairingReferenceAddress A' B') (fun _ => 0) a b u v) := by
  have he (i j : ℕ) (hi : i ∈ a) (hj : j ∈ b) :
      pairingReferenceAddress A B j = Sum.inl i ↔ pairingReferenceAddress A' B' j = Sum.inl i :=
    pairingReferenceAddress_prefix_eq A B A' B' N i j (ha i hi) (hb j hj) hA hB
  have hC : exteriorCopyRoots (pairingReferenceAddress A B) a b =
      exteriorCopyRoots (pairingReferenceAddress A' B') a b := by
    ext j
    by_cases hj : j ∈ b
    · simp only [exteriorCopyRoots,Finset.mem_filter,hj,true_and]
      exact forall₂_congr (fun i hi => (he i j hi hj).not)
    · simp [exteriorCopyRoots,hj]
  have hcompat : copyRootCompatibility (pairingReferenceAddress A B) (fun _ => 0) a b u v ↔
      copyRootCompatibility (pairingReferenceAddress A' B') (fun _ => 0) a b u v := by
    unfold copyRootCompatibility
    constructor <;> intro h i j hij
    · exact h i j ((he i.val j.val i.property j.property).2 hij)
    · exact h i j ((he i.val j.val i.property j.property).1 hij)
  unfold pairingDataCylinder
  rw [copyRoot_prefix_mass (pairingReferenceAddress A B) (fun _ => 0)
      (pairingReferenceAddress_injective A B) a b u v,
    copyRoot_prefix_mass (pairingReferenceAddress A' B') (fun _ => 0)
      (pairingReferenceAddress_injective A' B') a b u v,hC]
  exact if_congr hcompat rfl rfl

end
end Agafonov.Algthermo.Heads
