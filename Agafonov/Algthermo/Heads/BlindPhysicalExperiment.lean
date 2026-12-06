module
public import Agafonov.Algthermo.Heads.BlindPhysicalWriter
public import Agafonov.Algthermo.Heads.BlindStageFinish
public import Agafonov.Algthermo.Heads.BlindStageGain
@[expose] public section

/-!
# The written blind stage and its prepared closing zero

The restricted separator (§§2.2–2.5) samples its raw speed
and retention estimates before writing the target. Neutral
guarded writes preserve those estimates and the prepared
endpoint of the same stage.
-/

namespace Agafonov.Algthermo.Heads

open Algthermo
open scoped BigOperators Classical

noncomputable section

/-- The independently written stage has the transport entrance,
the raw slot supply and a prepared endpoint after its final zero. -/
theorem blindPhysicalWritten_geometry {m : ℕ} (k : Fin m → ℕ) (F : ∀ j, FeedbackTable (k j))
    (old src transport : ℕ → Fin 2) (input : ℕ → Bool × Fin 2) (N R : ℕ)
    (hN : 100 ≤ N) (hp : 5*(toggleRun old N).2 ≤ 3*N)
    (hgood : blindStageSupplyGood (toggleRun old N) N (((fun i => (input i).2),src),transport)) :
    let start := N+N/2+blindTransportCut (blindTransportPilot old src transport N) N
    let L := N/2-5
    let slots := L/16
    let E := start+L+1
    let x := blindPhysicalWrittenTape k F old src transport input N R
    let y (i : ℕ) := if i = E-1 then 0 else x i
    (∀ i < N, y i = old i) ∧ toggleRun y start = (false,N+2) ∧
      (toggleRun y E).1 = false ∧ 5*(toggleRun y E).2 ≤ 3*E ∧
      19*N ≤ 10*E ∧ E-N ≤ 13*L ∧
      (slots : ℝ)/8192 ≤ (((Finset.range slots).filter (blindSlotRetained y start)).card : ℝ) := by
  intro start L slots E x y
  let pilot := blindTransportPilot old src transport N
  have hstart : start ≤ 6*N := by
    have h := blindTransportCut_le pilot N
    dsimp [start,pilot] at h ⊢
    omega
  let e := fun j => blindBehavioralEntranceAt (F j) pilot start (6*N) hstart
  let raw := fun i => (input i).2
  let allow := blindPhysicalTargetAllow k F e (N/2) N R (fun i => (input i).1)
  let permit := blindQualifiedTargetPermit raw src slots allow
  let target := blindTargetWrite raw src slots permit
  let z : BlindStageStreams := ((target,src),transport)
  have hz : blindStageSupplyGood (toggleRun old N) N z :=
    blindStageSupply_afterWrite (toggleRun old N) N ((raw,src),transport) permit hgood
  have H := blindStageSupply_physical old z N hN hp hz
  change (∀ i < N, y i = old i) ∧ toggleRun y start = (false,N+2) ∧
    ((toggleRun y E).1 = false ∧ 5*(toggleRun y E).2 ≤ 3*E ∧ 19*N ≤ 10*E ∧ E-N ≤ 13*L) ∧
    (∀ i : Fin slots, blindSlotRetained y start i.val ↔ i ∈ blindVirtualRetained target src slots) ∧
    (slots : ℝ)/8192 ≤ ((blindVirtualRetained target src slots).card : ℝ) at H
  obtain ⟨hold,hentrance,⟨hphase,hpos,hlen,hsize⟩,hslots,hsupply⟩ := H
  refine ⟨hold,hentrance,hphase,hpos,hlen,hsize,hsupply.trans_eq ?_⟩
  have hi : Function.Injective (fun i : Fin slots => i.val) := Fin.val_injective
  have he : (blindVirtualRetained target src slots).image (fun i => i.val) =
      (Finset.range slots).filter (blindSlotRetained y start) := by
    ext i
    constructor
    · intro hi
      obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr j.isLt,(hslots j).2 hj⟩
    · intro hi
      obtain ⟨hcap,hr⟩ := Finset.mem_filter.mp hi
      let j : Fin slots := ⟨i,Finset.mem_range.mp hcap⟩
      exact Finset.mem_image.mpr ⟨j,(hslots j).1 hr,rfl⟩
  rw [← he,Finset.card_image_of_injective _ hi]

end
end Agafonov.Algthermo.Heads
