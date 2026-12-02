import Agafonov.Algthermo.SelectionFiniteDriver
import Agafonov.Algthermo.AdaptiveHeadPadding
import Agafonov.Algthermo.SelectedHeadCount
import Agafonov.Algthermo.DiscrepancySelection

/-!
# Semantic implications for binary two-head selection

Translate a finite selector to its observation-language driver, apply
bounded-discrepancy transfer at the product head count, and use the
all-head witness to rule out a proper unbounded-discrepancy run.
The logical implication is separated from the two substantive inputs.
-/

namespace Agafonov.Algthermo

open Multihead

/-- The finite-driver translation specializes a discrepancy transfer
result to the physical flag of a binary two-head rule. -/
theorem finiteSelection_discrepancy_transfer
    (hTransfer : DiscrepancySelectionStatement)
    {q r : ℕ} (R : SelectionRule 2 1 (Fin q)) (hr : 0 < r)
    (x : ℕ → Fin 2) (hd : BoundedDiscrepancy (adaptiveFlag R x)) :
    (DimensionNormal (2*r) x →
      DimensionNormal r (output x (adaptiveFlag R x))) ∧
    (AdaptiveRandom (2*r) x →
      AdaptiveRandom r (output x (adaptiveFlag R x))) := by
  let G := finiteSelectionDriver (b:=2) (by omega) R
  let L := finiteSelectionLanguage R
  have hf : (fun n => history G x n ∈ L) = adaptiveFlag R x :=
    finiteSelectionDriver_flag R x
  have H :
      BoundedDiscrepancy (fun n => history G x n ∈ L) →
      (DimensionNormal (2*r) x →
        DimensionNormal r (output x (fun n => history G x n ∈ L))) ∧
      (AdaptiveRandom (2*r) x →
        AdaptiveRandom r (output x (fun n => history G x n ∈ L))) :=
    hTransfer (g:=2) (r:=r) (by omega) hr q G L
      (finiteSelectionLanguage_finiteAccepting R) x
  rw [hf] at H
  exact H hd

/-- The necessity of discrepancy on proper two-head-normal runs,
together with bounded-discrepancy preservation, implies the full
semantic equivalence. -/
theorem semanticSelection_of_discrepancy_necessity
    (hTransfer : DiscrepancySelectionStatement)
    (hNec : ∀ (q : ℕ) (R : SelectionRule 2 1 (Fin q)),
      TwoHeadPreserves R AllHeadNormal (DimensionNormal 2) →
        ∀ x, DimensionNormal 2 x → PositiveDensity (adaptiveFlag R x) →
          BoundedDiscrepancy (adaptiveFlag R x)) :
    SemanticSelectionStatement := by
  intro q R
  let P := TwoHeadPreserves R AllHeadNormal (DimensionNormal 2)
  let B := fun (X : (ℕ → Fin 2) → Prop) =>
    ∀ x, X x → PositiveDensity (adaptiveFlag R x) →
      BoundedDiscrepancy (adaptiveFlag R x)
  let U := ∀ r : ℕ, 0 < r →
    TwoHeadPreserves R (DimensionNormal (2*r)) (DimensionNormal r)
  let V := TwoHeadPreserves R AllHeadNormal AllHeadNormal
  change (P ↔ B AllHeadNormal) ∧
    (P ↔ B (DimensionNormal 2)) ∧ (P ↔ U) ∧ (P ↔ V)
  have hPB : P → B (DimensionNormal 2) := hNec q R
  have hBA : B (DimensionNormal 2) → B AllHeadNormal := by
    intro h x hx hd
    exact h x (hx 2 (by omega)) hd
  have hAP : B AllHeadNormal → P := by
    intro h x hx hproper
    exact (finiteSelection_discrepancy_transfer hTransfer R
      (r:=2) (by omega) x (h x hx hproper)).1
      (hx (2*2) (by omega))
  have hBU : B (DimensionNormal 2) → U := by
    intro h r hr x hx hproper
    have hb := h x (dimensionNormal_two_of_product hr x hx) hproper
    exact (finiteSelection_discrepancy_transfer hTransfer R hr x hb).1 hx
  have hUV : U → V := by
    intro h x hx hproper r hr
    exact h r hr x (hx (2*r) (Nat.mul_pos (by omega) hr)) hproper
  have hVP : V → P := by
    intro h x hx hproper
    exact h x hx hproper 2 (by omega)
  refine ⟨?_,?_,?_,?_⟩
  · exact ⟨fun h => hBA (hPB h),hAP⟩
  · exact ⟨hPB,fun h => hAP (hBA h)⟩
  · exact ⟨fun h => hBU (hPB h),fun h => hVP (hUV h)⟩
  · exact ⟨fun h => hUV (hBU (hPB h)),hVP⟩

/-- The two substantive selection theorems together imply the five-way
semantic equivalence. This implication is a composition lemma; its
inputs must be established by the discrepancy and witness proofs. -/
theorem semanticSelection_of_discrepancy_and_witness
    (hTransfer : DiscrepancySelectionStatement)
    (hWitness : SelectionWitnessStatement) : SemanticSelectionStatement := by
  apply semanticSelection_of_discrepancy_necessity hTransfer
  intro q R hp x hx hproper
  by_cases hd : BoundedDiscrepancy (adaptiveFlag R x)
  · exact hd
  · obtain ⟨_e,he⟩ := hWitness q R
    obtain ⟨y,_hyword,hy,hydensity,hydim,_hyrandom,_hybd,_hymotion⟩ :=
      he x hx hproper hd 0
    have H : adim 2 {output y (adaptiveFlag R y)} = 1 :=
      hp y hy hydensity
    rw [H] at hydim
    exact (lt_irrefl (1 : ℝ) hydim).elim

/-- Once bounded-discrepancy transfer is established, the remaining
semantic implication is necessity on proper two-head-normal runs. -/
theorem semanticSelection_iff_necessity :
    SemanticSelectionStatement ↔
      (∀ (q : ℕ) (R : SelectionRule 2 1 (Fin q)),
      TwoHeadPreserves R AllHeadNormal (DimensionNormal 2) →
        ∀ x, DimensionNormal 2 x → PositiveDensity (adaptiveFlag R x) →
          BoundedDiscrepancy (adaptiveFlag R x)) := by
  constructor
  · intro h q R
    exact (h q R).2.1.mp
  · exact semanticSelection_of_discrepancy_necessity discrepancySelection

/-- The selection witness theorem suffices for the full
semantic characterization. -/
theorem semanticSelection_of_witness
    (hWitness : SelectionWitnessStatement) : SemanticSelectionStatement :=
  semanticSelection_of_discrepancy_and_witness discrepancySelection hWitness

/-- A one-state binary rule which retains every physical letter. -/
def semanticKeepAll : SelectionRule 2 1 (Fin 1) where
  start := 0
  accepts _ := true
  step s _ := (s,fun _ => false)

/-- The always-retaining flag counts exactly the physical length. -/
theorem semanticKeepAll_retained (x : ℕ → Fin 2) (n : ℕ) :
    retained (adaptiveFlag semanticKeepAll x) n = n := by
  classical
  have H : adaptiveFlag semanticKeepAll x = (fun _ : ℕ => True) := by
    funext t
    apply propext
    change true = true ↔ True
    exact ⟨fun _ => trivial,fun _ => rfl⟩
  rw [H]
  simp [retained]

/-- The always-retaining rule has discrepancy zero at slope one. -/
theorem semanticKeepAll_discrepancy (x : ℕ → Fin 2) :
    BoundedDiscrepancy (adaptiveFlag semanticKeepAll x) := by
  refine ⟨1,0,zero_lt_one,?_⟩
  intro n
  rw [semanticKeepAll_retained]
  simp

/-- At every rank the always-retaining output is the original tape. -/
theorem semanticKeepAll_output (x : ℕ → Fin 2) :
    output x (adaptiveFlag semanticKeepAll x) = x := by
  funext n
  have H := output_at_selected x (adaptiveFlag semanticKeepAll x) n
    (show adaptiveFlag semanticKeepAll x n from rfl)
  rw [semanticKeepAll_retained] at H
  exact H

/-- Keeping every letter transfers any implication between tape classes. -/
theorem semanticKeepAll_preserves {X Y : (ℕ → Fin 2) → Prop}
    (hXY : ∀ x, X x → Y x) : TwoHeadPreserves semanticKeepAll X Y := by
  intro x hx _hproper
  rw [semanticKeepAll_output]
  exact hXY x hx

/-- The always-retaining rule realizes all five positive semantic
conditions, independently of the general discrepancy and witness inputs. -/
theorem semanticKeepAll_positive :
    TwoHeadPreserves semanticKeepAll AllHeadNormal (DimensionNormal 2) ∧
    (∀ x, AllHeadNormal x → PositiveDensity (adaptiveFlag semanticKeepAll x) →
      BoundedDiscrepancy (adaptiveFlag semanticKeepAll x)) ∧
    (∀ x, DimensionNormal 2 x → PositiveDensity (adaptiveFlag semanticKeepAll x) →
      BoundedDiscrepancy (adaptiveFlag semanticKeepAll x)) ∧
    (∀ r : ℕ, 0 < r →
      TwoHeadPreserves semanticKeepAll (DimensionNormal (2*r)) (DimensionNormal r)) ∧
    TwoHeadPreserves semanticKeepAll AllHeadNormal AllHeadNormal := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · exact semanticKeepAll_preserves (fun _ hx => hx 2 (by omega))
  · intro x _ _
    exact semanticKeepAll_discrepancy x
  · intro x _ _
    exact semanticKeepAll_discrepancy x
  · intro r hr
    apply semanticKeepAll_preserves
    intro x hx
    exact dimensionNormal_of_more_heads (by omega) hr (by omega) x hx
  · exact semanticKeepAll_preserves (fun _ hx => hx)

end Agafonov.Algthermo

#print axioms Agafonov.Algthermo.finiteSelection_discrepancy_transfer
#print axioms Agafonov.Algthermo.semanticSelection_of_discrepancy_necessity
#print axioms Agafonov.Algthermo.semanticSelection_of_discrepancy_and_witness
#print axioms Agafonov.Algthermo.semanticSelection_iff_necessity
#print axioms Agafonov.Algthermo.semanticSelection_of_witness
#print axioms Agafonov.Algthermo.semanticKeepAll_retained
#print axioms Agafonov.Algthermo.semanticKeepAll_discrepancy
#print axioms Agafonov.Algthermo.semanticKeepAll_output
#print axioms Agafonov.Algthermo.semanticKeepAll_preserves
#print axioms Agafonov.Algthermo.semanticKeepAll_positive
