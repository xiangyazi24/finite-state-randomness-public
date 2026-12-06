module
public import Agafonov.Algthermo.Heads.BlindStageExperiment
public import Agafonov.Algthermo.Heads.BlindTargetWrite
@[expose] public section

/-!
# Physical stage geometry after copying

In the restricted separator (§2.2), the virtual target speed,
source centers and flank counts survive the permitted target
writes. Thus the prepared closure and stage length bounds hold
for the copied tape generated from a successful raw sample.
-/

namespace Agafonov.Algthermo.Heads

open Algthermo Multihead
open scoped Classical

private theorem finiteToggleFold_offset (s : Bool × ℕ) (p : ℕ) (w : List (Fin 2)) :
    w.foldl finiteToggleStep (s.1,p+s.2) =
      let r := w.foldl finiteToggleStep s
      (r.1,p+r.2) := by
  induction w generalizing s with
  | nil => cases s; rfl
  | cons a w ih =>
      have he : finiteToggleStep (s.1,p+s.2) a =
          ((finiteToggleStep s a).1,p+(finiteToggleStep s a).2) := by
        by_cases ha : a = 1 <;> simp [finiteToggleStep,ha,Nat.add_assoc]
      rw [List.foldl_cons,List.foldl_cons,he]
      exact ih _

/-- The raw joint supply predicate persists after any permitted
guarded writes in the target phase. -/
theorem blindStageSupply_afterWrite (s : Bool × ℕ) (N : ℕ) (z : BlindStageStreams)
    (permit : List (Fin 2) → ℕ → Bool) (h : blindStageSupplyGood s N z) :
    let m := (N/2-5)/16
    let x := blindTargetWrite z.1.1 z.1.2 m permit
    blindStageSupplyGood s N ((x,z.1.2),z.2) := by
  intro m x
  let raw := z.1.1
  let source := z.1.2
  let L := N/2-5
  have hcenter (i : ℕ) : blindVirtualCenter x i = blindVirtualCenter raw i := by
    unfold blindVirtualCenter blindSlotSource
    rw [blindTargetWrite_toggle_eq raw source m permit]
  have hslots : blindVirtualRetained x source m = blindVirtualRetained raw source m := by
    ext i
    have hg : blindSlotGuard x 0 i.val ↔ blindSlotGuard raw 0 i.val :=
      blindTargetWrite_guard_eq raw source m permit i.val
    simp only [blindVirtualRetained,blindVirtualGuards,Finset.mem_filter,Finset.mem_univ,true_and,
      hcenter,hg]
  have hfold : (prefixList x L).foldl finiteToggleStep (false,0) =
      (prefixList raw L).foldl finiteToggleStep (false,0) := by
    have H (u : ℕ → Fin 2) := toggleRun_word u 0 L
    simp only [Nat.zero_add,toggleRun] at H
    rw [← H x,← H raw]
    exact blindTargetWrite_toggle_eq raw source m permit L
  have hspeed : (prefixList x L).foldl finiteToggleStep (false,N+2) =
      (prefixList raw L).foldl finiteToggleStep (false,N+2) := by
    have H (u : ℕ → Fin 2) := finiteToggleFold_offset (false,0) (N+2) (prefixList u L)
    simp only [Nat.add_zero] at H
    rw [H x,H raw,hfold]
  refine ⟨h.1,h.2.1,?_,?_⟩
  · have H := h.2.2.1
    change 5*((prefixList x L).foldl finiteToggleStep (false,N+2)).2 ≤ 5*(N+2)+2*L
    rw [hspeed]
    exact H
  · rw [hslots]
    exact h.2.2.2

end Agafonov.Algthermo.Heads
