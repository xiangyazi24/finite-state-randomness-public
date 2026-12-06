module
public import Agafonov.Algthermo.Heads.SelectorPreparedBlockMatch
@[expose] public section

/-!
# Disjoint raw input coordinates for a withheld source block

The finite noncontact replay in *Selection-based multi-head
Kamae–Weiss* (§3.14.14) fixes the exterior pre-target roots.
The target raw vector, hidden physical source interval, and padding
coordinates beyond the stage are pairwise disjoint.
-/

namespace Agafonov.Algthermo.Heads

open Algthermo
open scoped Classical

noncomputable section

/-- All pre-target raw coordinates exterior to the physical hole. -/
def selectorHoleOutside (a c t : ℕ) : Finset ℕ := (Finset.range t).filter (fun i => i < a ∨ c ≤ i)

/-- The absolute raw address map, target vector first, hidden source
interval second, and unused terminal padding last. -/
def selectorHoleAddress (a c t H L : ℕ) : Fin ((L+1)+((c-a)+(L+1))) → ℕ :=
  Fin.addCases (fun i => t+i.val) (Fin.addCases (fun j => a+j.val) (fun j => H+1+j.val))

/-- The three physical regions of the prepared vector do not intersect. -/
theorem selectorHoleAddress_injective (a c t H L : ℕ) (hac : a ≤ c) (hct : c ≤ t) (hH : t+L ≤ H) :
    Function.Injective (selectorHoleAddress a c t H L) := by
  let D := c-a
  let hidden (j : Fin (D+(L+1))) : ℕ := Fin.addCases (fun x : Fin D => a+x.val) (fun x : Fin (L+1) => H+1+x.val) j
  have hhidden : Function.Injective hidden := by
    intro i j
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · intro h
      simp only [hidden,Fin.addCases_left] at h
      exact congrArg (fun i : Fin D => i.castAdd (L+1)) (Fin.ext (by omega))
    · intro h
      simp only [hidden,Fin.addCases_left,Fin.addCases_right] at h
      have hi := i.isLt
      dsimp [D] at hi
      omega
    · intro h
      simp only [hidden,Fin.addCases_left,Fin.addCases_right] at h
      have hj := j.isLt
      dsimp [D] at hj
      omega
    · intro h
      simp only [hidden,Fin.addCases_right] at h
      exact congrArg (fun i : Fin (L+1) => i.natAdd D) (Fin.ext (by omega))
  have hcross (i : Fin (L+1)) (j : Fin (D+(L+1))) : t+i.val ≠ hidden j := by
    refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · intro h
      simp only [hidden,Fin.addCases_left] at h
      have hj := j.isLt
      dsimp [D] at hj
      omega
    · intro h
      simp only [hidden,Fin.addCases_right] at h
      have hi := i.isLt
      omega
  intro i j
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> refine Fin.addCases (fun j => ?_) (fun j => ?_) j
  · intro h
    simp only [selectorHoleAddress,Fin.addCases_left] at h
    exact congrArg (fun i : Fin (L+1) => i.castAdd (D+(L+1))) (Fin.ext (by omega))
  · intro h
    exact (hcross i j (by simpa only [selectorHoleAddress,Fin.addCases_left,Fin.addCases_right,hidden] using h)).elim
  · intro h
    exact (hcross j i (by simpa only [selectorHoleAddress,Fin.addCases_left,Fin.addCases_right,hidden] using h.symm)).elim
  · intro h
    have he : hidden i = hidden j := by simpa only [selectorHoleAddress,Fin.addCases_right,hidden] using h
    exact congrArg (fun i : Fin (D+(L+1)) => i.natAdd (L+1)) (hhidden he)

/-- None of the prepared vector's raw coordinates belongs to the
fixed exterior view. -/
theorem selectorHoleAddress_fresh (a c t H L : ℕ) (hac : a ≤ c) (_hct : c ≤ t) (hH : t+L ≤ H)
    (i : Fin ((L+1)+((c-a)+(L+1)))) : selectorHoleAddress a c t H L i ∉ selectorHoleOutside a c t := by
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i
  · intro h
    simp only [selectorHoleAddress,Fin.addCases_left,selectorHoleOutside,Finset.mem_filter,Finset.mem_range] at h
    omega
  · refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · intro h
      simp only [selectorHoleAddress,Fin.addCases_right,Fin.addCases_left,selectorHoleOutside,Finset.mem_filter,Finset.mem_range] at h
      have hj := j.isLt
      omega
    · intro h
      simp only [selectorHoleAddress,Fin.addCases_right,selectorHoleOutside,Finset.mem_filter,Finset.mem_range] at h
      omega

/-- Extend the exterior view by zeros at the unobserved coordinates. -/
def selectorHoleExterior (a c t : ℕ) (v : selectorHoleOutside a c t → Fin 2) (i : ℕ) : Fin 2 :=
  if h : i ∈ selectorHoleOutside a c t then v ⟨i,h⟩ else 0

/-- Exterior reconstruction uses exactly the actual raw value at
any observed coordinate. -/
theorem selectorHoleExterior_eq (a c t : ℕ) (raw : ℕ → Fin 2) (i : ℕ) (hi : i < t)
    (hout : i < a ∨ c ≤ i) : selectorHoleExterior a c t (fun j => raw j.val) i = raw i := by
  have h : i ∈ selectorHoleOutside a c t := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi,hout⟩
  simp only [selectorHoleExterior,dite_eq_left h]

end
end Agafonov.Algthermo.Heads
