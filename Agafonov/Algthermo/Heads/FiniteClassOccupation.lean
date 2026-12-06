module
public import Agafonov.Algthermo.Heads.FiniteClassBands
public import Agafonov.Algthermo.Heads.ConditionalHitTail
@[expose] public section

/-!
# Stride-row occupation of integer bands

For the restricted blind separator (§2.3), sample the
finite-class additive displacement at separated physical
times. Each conditional band probability is bounded by the
same finite-class atom estimate after the preceding prefix.
-/

namespace Agafonov.Algthermo.Heads

open Algthermo MeasureTheory Multihead
open scoped ENNReal Classical

noncomputable section

/-- The finite-class occupation of one band on a stride row obeys
the exponential conditional-indicator estimate. -/
theorem finiteClassStrideBand_tail {Q : Type} (step : Q → Fin 2 → Q) (wt : Q → Fin 2 → ℤ)
    (C : Finset Q) (hC : ClosedLetterClass step C)
    (hbad : ¬ ∃ d : ℝ, ∃ V : Q → ℝ, ∀ q ∈ C, ∀ a, (wt q a : ℝ) = d+V (step q a)-V q) :
    ∃ B : ℝ, 0 < B ∧ ∀ (s : C) (a d w n : ℕ) (y : ℤ) (t : ℝ),
      let κ := (w : ℝ)*B/Real.sqrt ((d : ℝ)+1)
      let hit (z : ℕ → Fin 2) (i : ℕ) :=
        y ≤ finiteClassPrefixWeight step wt hC s z (a+(i+1)*d) ∧
          finiteClassPrefixWeight step wt hC s z (a+(i+1)*d) < y+w
      fairRootLaw ℕ {z | 2*κ*n+t ≤ (bandHitCount (fun i : Fin n => decide (hit z i.val)) : ℝ)} ≤
        ENNReal.ofReal ((2 : ℝ)^(-t)) := by
  obtain ⟨B,hB,hA⟩ := finiteClassPrefixBand_bound step wt C hC hbad
  refine ⟨B,hB,?_⟩
  intro s a d w n y t κ hit
  let E (i : ℕ) : Set (ℕ → Fin 2) := {z | hit z i}
  have hprefix (x z : ℕ → Fin 2) (N m : ℕ) (hm : m ≤ N)
      (h : ∀ i : Fin N, x i.val = z i.val) :
      prefixList x m = prefixList z m := by
    unfold prefixList
    apply congrArg List.ofFn
    funext i
    exact h ⟨i.val,i.isLt.trans_le hm⟩
  have hE (i : ℕ) : MeasurableSet (E i) := by
    apply measurableSet_of_finite_root_read (Finset.range (a+(i+1)*d))
    intro x z h
    have he := hprefix x z _ _ le_rfl (fun j => h j.val (Finset.mem_range.mpr j.isLt))
    simp only [E,Set.mem_ofPred_eq,hit,finiteClassPrefixWeight,he]
  have hset : {z : ℕ → Fin 2 | 2*κ*n+t ≤ (bandHitCount (fun i : Fin n => decide (hit z i.val)) : ℝ)} =
      {z : ℕ → Fin 2 | 2*κ*n+t ≤ (bandHitCount (fun i : Fin n => @decide (z ∈ E i.val) (Classical.propDecidable (z ∈ E i.val))) : ℝ)} := by
    ext z
    have hword : (fun i : Fin n => decide (hit z i.val)) = (fun i : Fin n => @decide (z ∈ E i.val) (Classical.propDecidable (z ∈ E i.val))) := by
      funext i
      by_cases h : hit z i.val <;> simp [E,h]
    change 2*κ*n+t ≤ (bandHitCount (fun i : Fin n => decide (hit z i.val)) : ℝ) ↔
      2*κ*n+t ≤ (bandHitCount (fun i : Fin n => @decide (z ∈ E i.val) (Classical.propDecidable (z ∈ E i.val))) : ℝ)
    rw [hword]
  rw [hset]
  apply conditionalHitCount_tail_real (fairRootLaw ℕ) E hE κ (by unfold κ; positivity)
  intro j v
  let N := a+j*d
  have hwindow : a+(j+1)*d = N+d := by dsimp [N]; ring
  change fairRootLaw ℕ (hitPattern E v ∩ E j) ≤ _
  rw [show E j = {z | y ≤ finiteClassPrefixWeight step wt hC s z (N+d) ∧
        finiteClassPrefixWeight step wt hC s z (N+d) < y+w} by simp only [E,hit,hwindow]]
  apply finiteClassPrefixBand_inter_le step wt hC s N d w y
  · intro q b
    have H := hA q d w b
    unfold κ
    rwa [mul_div_assoc,ENNReal.ofReal_mul (Nat.cast_nonneg _),ENNReal.ofReal_natCast]
  · intro x z h
    apply forall_congr'
    intro i
    have hN : a+(i.val+1)*d ≤ N :=
      Nat.add_le_add_left (Nat.mul_le_mul_right d i.isLt) a
    have H := hprefix x z N _ hN h
    simp only [E,Set.mem_ofPred_eq,hit,finiteClassPrefixWeight,H]

end
end Agafonov.Algthermo.Heads
