module
public import Agafonov.Holzer.UniformLemmaSeven
public import Agafonov.Holzer.UniformMachineReg
public import Agafonov.Holzer.UniformRegToIndexed
public import Agafonov.Holzer.UniformIndexDerive
@[expose] public section

/-!
# Indexed arithmetic, unconditionally

Register computability and logspace-indexed computability coincide. This
discharges the arithmetic suppliers of Holzer's Lemma 7.
-/

namespace Agafonov.Holzer

/-- A logspace-indexed function is register computable. -/
theorem regComp_of_lindexed {r : ℕ} {g : (Fin r → ℕ) → ℕ} (h : LIndexed r g) :
    RegComp r g := by
  classical
  obtain ⟨⟨D, e, hD, hb⟩, hG⟩ := h
  obtain ⟨k, _, hk⟩ := holzerLogspaceToHeads_holds.1 _ hG
  obtain ⟨_, _, _, q, M, hdet, _, hM⟩ := hk
  have hdet' := hdet rfl
  have hacc : RegComp (r + 1)
      (fun y => if HolzerUniformAccepts M (holzerTuple y) then 1 else 0) :=
    regComp_accept M hdet'
  have hnorm : RegComp r (fun a => holzerIndexNorm a) :=
    RegComp.of_eq (fun a => by simp [holzerIndexNorm, List.sum_ofFn])
      (RegComp.add (RegComp.const r 1) (RegComp.finsum (fun i => RegComp.coord r i)))
  have hbound : RegComp r (fun a => D * holzerIndexNorm a ^ e) :=
    RegComp.mul (RegComp.const r D) (RegComp.powc hnorm e)
  have hs := RegComp.search hbound hacc
  refine RegComp.of_eq (fun a => ?_) hs
  have key : ∀ j : ℕ, (if HolzerUniformAccepts M
      (holzerTuple (Fin.snoc (α := fun _ => ℕ) a j : Fin (r + 1) → ℕ)) then 1 else 0) ≠ 0 ↔
      j = g a := by
    intro j
    have hq := holzerIndexGraph_query g a j
    rw [holzerIndexQuery_tuple, ← hM] at hq
    by_cases h : HolzerUniformAccepts M
        (holzerTuple (Fin.snoc (α := fun _ => ℕ) a j : Fin (r + 1) → ℕ))
    · rw [ite_eq_left h]
      exact ⟨fun _ => hq.mp h, fun _ => one_ne_zero⟩
    · rw [ite_eq_right h]
      exact ⟨fun h0 => absurd rfl h0, fun hj => absurd (hq.mpr hj) h⟩
  unfold holzerIndexSearch
  split
  · rename_i h
    have hsp := Nat.find_spec h
    exact (key _).mp hsp.2
  · rename_i h
    exact absurd ⟨g a, hb a, (key _).mpr rfl⟩ h

theorem holzerIndexedBasic_holds : HolzerIndexedBasicStatement :=
  ⟨fun r c => lindexed_of_regComp (RegComp.const r c),
    fun r i => lindexed_of_regComp (RegComp.coord r i)⟩

theorem holzerIndexedPrimitive_holds : HolzerIndexedPrimitiveStatement :=
  ⟨lindexed_of_regComp RegComp.add2, lindexed_of_regComp RegComp.mul2,
    lindexed_of_regComp RegComp.sub2, lindexed_of_regComp RegComp.div2,
    lindexed_of_regComp RegComp.mod2, lindexed_of_regComp RegComp.lt2,
    lindexed_of_regComp RegComp.eq2⟩

theorem holzerIndexedComposition_holds : HolzerIndexedCompositionStatement :=
  fun _ _ _ _ hf hg => lindexed_of_regComp
    (RegComp.comp (regComp_of_lindexed hf) (fun i => regComp_of_lindexed (hg i)))

theorem holzerIndexedSearch_holds : HolzerIndexedSearchStatement :=
  fun _ _ _ hb ht => lindexed_of_regComp
    (RegComp.search (regComp_of_lindexed hb) (regComp_of_lindexed ht))

/-- The indexed arithmetic closure (Holzer, Lemma 7 and Theorem 8), unconditionally. -/
theorem holzerIndexedArithmetic_holds : HolzerIndexedArithmeticStatement :=
  holzerIndexedArithmetic_of_suppliers holzerIndexedBasic_holds holzerIndexedPrimitive_holds
    holzerIndexedComposition_holds holzerIndexedSearch_holds

/-- Holzer, Lemma 7, unconditionally, for the indexed projection reductions. -/
theorem holzerLemmaSeven_holds : HolzerLemmaSevenStatement HolzerIndexedProjectionRed :=
  holzerLemmaSeven_of_indexed holzerIndexedArithmetic_holds

end Agafonov.Holzer
