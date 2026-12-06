module
public import Agafonov.Algthermo.Heads.FiniteWalkConcentration
public import Agafonov.Algthermo.SelectorFreeCycles
@[expose] public section

/-!
# The common retained-count drift of the adaptive free graph

In *Selection-based multi-head Kamae–Weiss* (§3.14), the
source and front worlds are read in different retained parities.
The physical retained-count estimate is uniform from every
entering vertex in their common original communicating class.
-/

namespace Agafonov.Algthermo.Heads

open Algthermo
open scoped Classical

noncomputable section

abbrev CorridorLabel := Fin 2 × Fin 2

def corridorLabelEquiv : CorridorLabel ≃ Fin 4 := finProdFinEquiv

private def corridorClassStep {q : ℕ} (R : SelectionRule 2 1 (Fin q)) {C : Finset (Fin q × Fin 2)}
    (hC : ClosedLetterClass (freeSelectorStep R) C) (s : C) (a : Fin 4) : C :=
  ⟨freeSelectorStep R s.val (corridorLabelEquiv.symm a),hC.2.1 s.val s.property _⟩

private theorem freeWalkCount_retained {q : ℕ} (R : SelectionRule 2 1 (Fin q))
    (C : Finset (Fin q × Fin 2)) (hC : ClosedLetterClass (freeSelectorStep R) C)
    (s : C) (w : List (Fin 4)) :
    freeWalkReward (corridorClassStep R hC)
      (fun z => ((R.accepts z.val.1).toNat : ℝ)) s w =
        (selectorFreeCount R s.val (w.map corridorLabelEquiv.symm) : ℝ) := by
  induction w generalizing s with
  | nil => simp [freeWalkReward,selectorFreeCount]
  | cons a w ih =>
    let b := corridorLabelEquiv.symm a
    let z := corridorClassStep R hC s a
    have hi := ih z
    change ((R.accepts s.val.1).toNat : ℝ)+_ = (selectorFreeCount R s.val ([b]++w.map corridorLabelEquiv.symm) : ℝ)
    rw [selectorFreeCount_append,Nat.cast_add,hi]
    have hs : (selectorFreeCount R s.val [b] : ℝ) = ((R.accepts s.val.1).toNat : ℝ) := by
      change ((if R.accepts s.val.1 then [b] else []).length : ℝ) = ((R.accepts s.val.1).toNat : ℝ)
      cases h : R.accepts s.val.1 <;> rfl
    rw [hs]
    rfl

/-- Finite uniformly labeled words have the same retained
drift for every entrance in the accepting free class. -/
theorem selectorFreeCount_drift_tail {q : ℕ} (R : SelectionRule 2 1 (Fin q))
    (C : Finset (Fin q × Fin 2)) (hC : ClosedLetterClass (freeSelectorStep R) C)
    (t : Fin q × Fin 2) (ht : t ∈ C) (haccept : R.accepts t.1 = true) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ M B : ℝ, 0 ≤ M ∧ 0 < B ∧
      ∀ s ∈ C, ∀ n : ℕ, 0 < n → ∀ τ σ : ℝ, 0 < τ → |σ| ≤ 1 →
        Agafonov.wordProb (q := 4) n (fun w => τ+2*M < σ*
          ((selectorFreeCount R s (List.ofFn (corridorLabelEquiv.symm ∘ w)) : ℝ)-δ*n)) ≤
            Real.exp (-τ^2/(2*(n : ℝ)*B^2)) := by
  let step := corridorClassStep R hC
  let keep (s : C) : ℝ := (R.accepts s.val.1).toNat
  have hpath (s : C) (w : List CorridorLabel) :
      ((w.map corridorLabelEquiv).foldl step s).val = w.foldl (freeSelectorStep R) s.val := by
    induction w generalizing s with
    | nil => rfl
    | cons a w ih =>
      rw [List.map_cons,List.foldl_cons,List.foldl_cons,ih]
      change List.foldl (freeSelectorStep R) (freeSelectorStep R s.val (corridorLabelEquiv.symm (corridorLabelEquiv a))) w = _
      rw [Equiv.symm_apply_apply]
  have hreach (s u : C) : ∃ w : List (Fin 4), w.foldl step s = u := by
    obtain ⟨w,hw⟩ := hC.2.2 s.val s.property u.val u.property
    exact ⟨w.map corridorLabelEquiv,Subtype.ext ((hpath s w).trans hw)⟩
  have ht' : 0 < keep ⟨t,ht⟩ := by norm_num [keep,haccept]
  obtain ⟨δ,hδ,M,B,hM,hB,H⟩ := freeWalkReward_azuma (by decide : 0 < 4) step hreach keep
    (fun _ => Nat.cast_nonneg _) ⟨t,ht⟩ ht'
  refine ⟨δ,hδ,M,B,hM,hB,?_⟩
  intro s hs n hn τ σ hτ hσ
  have he (w : Fin n → Fin 4) := freeWalkCount_retained R C hC ⟨s,hs⟩ (List.ofFn w)
  simp only [List.map_ofFn] at he
  simpa only [step,keep,he] using H ⟨s,hs⟩ n hn τ σ hτ hσ

end
end Agafonov.Algthermo.Heads
