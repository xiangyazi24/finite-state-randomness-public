module
public import Agafonov.Algthermo.Heads.FairRootFiber
@[expose] public section

/-!
# Bounded finite experiments after a fair prefix

The erased blind replay (§2.3) uses a deterministic transient
collar. A separate finite continuation test can be chosen for
each collar word, with one bound uniform over passing collars.
-/

namespace Agafonov.Algthermo.Heads

open MeasureTheory
open scoped BigOperators ENNReal Classical

noncomputable section

/-- The fair measure of a prefix-dependent continuation test is
bounded by the common fair suffix bound on passing prefixes. -/
theorem fairRoot_finiteContinuation_le (n m : ℕ) (good : (Fin n → Fin 2) → Prop)
    (test : (Fin n → Fin 2) → (Fin m → Fin 2) → Prop) (δ : ℝ≥0∞)
    (h : ∀ v, good v → fairRootLaw ℕ {x | test v (fun i => x i.val)} ≤ δ) :
    fairRootLaw ℕ {x | good (fun i => x i.val) ∧
      test (fun i => x i.val) (fun i => x (n+i.val))} ≤ δ := by
  let μ := fairRootLaw ℕ
  let P (v : Fin n → Fin 2) : Set (ℕ → Fin 2) := {x | ∀ i : Fin n, x i.val = v i}
  let E (v : Fin n → Fin 2) : Set (ℕ → Fin 2) :=
    if good v then P v ∩ {x | test v (fun i => x (n+i.val))} else ∅
  have hsub : {x | good (fun i : Fin n => x i.val) ∧
      test (fun i => x i.val) (fun i => x (n+i.val))} ⊆ ⋃ v, E v := by
    rintro x ⟨hx,ht⟩
    refine Set.mem_iUnion.mpr ⟨fun i => x i.val,?_⟩
    simpa only [E,ite_eq_left hx] using (show x ∈ P (fun i => x i.val) ∩
      {z | test (fun i => x i.val) (fun i => z (n+i.val))} from ⟨fun _ => rfl,ht⟩)
  have hmass (v : Fin n → Fin 2) : μ (P v) = ((2 : ℝ≥0∞)⁻¹)^n := by
    simpa only [μ,P,Fintype.card_fin] using fairRoot_injective_mass
      (fun i : Fin n => i.val) v (fun _ _ e => Fin.ext e)
  have hrow (v : Fin n → Fin 2) : μ (E v) ≤ μ (P v)*δ := by
    by_cases hv : good v
    · simp only [E,ite_eq_left hv]
      have hfinite (x y : ℕ → Fin 2) (he : ∀ i ∈ Finset.range n, x i = y i) : x ∈ P v ↔ y ∈ P v := by
        have H (i : Fin n) := he i.val (Finset.mem_range.mpr i.isLt)
        simp only [P,Set.mem_ofPred_eq,H]
      have hshift := fairRoot_finiteEvent_test (Finset.range n) (P v) hfinite
        (fun i : Fin m => n+i.val) (fun _ _ e => Fin.ext (Nat.add_left_cancel e))
        (fun i hi => by have := Finset.mem_range.mp hi; omega) (test v)
      have hbase := fairRoot_finiteEvent_test (∅ : Finset ℕ) Set.univ (fun _ _ _ => Iff.rfl)
        (fun i : Fin m => i.val) (fun _ _ e => Fin.ext e) (fun i => Finset.notMem_empty i.val) (test v)
      simp only [Set.univ_inter,measure_univ,one_mul] at hbase
      rw [hshift,← hbase]
      have H := h v hv
      gcongr
    · simp only [E,ite_eq_right hv,measure_empty,zero_le]
  have htotal : (∑ v : Fin n → Fin 2, μ (P v)) = 1 := by
    simp only [hmass,Finset.sum_const,Finset.card_univ,Fintype.card_fun,Fintype.card_fin,nsmul_eq_mul,
      Nat.cast_pow,Nat.cast_ofNat,← mul_pow]
    rw [ENNReal.mul_inv_cancel (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by norm_num),one_pow]
  calc
    _ ≤ ∑ v, μ (E v) := (measure_mono hsub).trans (measure_iUnion_fintype_le _ _)
    _ ≤ ∑ v, μ (P v)*δ := Finset.sum_le_sum (fun v _ => hrow v)
    _ = _ := by rw [← Finset.sum_mul,htotal,one_mul]

end
end Agafonov.Algthermo.Heads
