module
public import Agafonov.Algthermo.Heads.PairingDataBlock
public import Agafonov.Algthermo.Heads.PairingDataCells
@[expose] public section

/-!
# Charging finite block skips to distinct physical contacts

In the data-capital estimate of the adaptive three-head separation
(§7), a skipped factor is counted once at its later physical
endpoint. Disjoint leader blocks cannot charge the same endpoint.
-/

namespace Agafonov.Algthermo.Heads

open scoped BigOperators Classical

noncomputable section

private theorem repeatedReplayCell_has_source {I : Type*} (address : ℕ → Option I)
    (old : Finset ℕ) (N j : ℕ) (h : repeatedReplayCell address old N j) :
    ∃ a, address (N+j) = some a ∧
      ((∃ t ∈ old, address t = some a) ∨ ∃ i < j, address (N+i) = some a) := by
  cases ha : address (N+j) with
  | none => simp [repeatedReplayCell,ha] at h
  | some a =>
    refine ⟨a,rfl,?_⟩
    by_contra! hn
    exact h.2 ⟨a,ha,hn.1,hn.2⟩

private theorem pairingSkippedLeader_of_block {k : ℕ}
    (A B : ℕ → Fin 2) (start : ℕ → ℕ) (pos : Fin k → ℕ → ℕ) (N L j : ℕ)
    (hstart : start (N+j) = N)
    (h : repeatedReplayCell (pairingCellAddress A B) (oldReadWindow N L (fun i => pos i N)) N j) :
    pairingSkippedLeader A B start pos (L+1) (N+j) := by
  obtain ⟨a,ha,hold | hnew⟩ := repeatedReplayCell_has_source _ _ _ _ h
  · obtain ⟨t,ht,haddr⟩ := hold
    obtain ⟨htN,i,hlo,hhi⟩ := Finset.mem_filter.mp ht
    have htn := Finset.mem_range.mp htN
    change pos i N ≤ t at hlo
    change t ≤ pos i N+L at hhi
    exact ⟨a,ha,t,by omega,haddr,Or.inr ⟨i,by rwa [hstart],by rw [hstart]; omega,by rwa [hstart]⟩⟩
  · obtain ⟨i,hi,haddr⟩ := hnew
    exact ⟨a,ha,N+i,by omega,haddr,Or.inl (by rw [hstart]; omega)⟩

/-- Summing the skipped-cell charges on disjoint blocks is bounded by
the single contact count through their common horizon. The old read
window includes its right endpoint, hence the extra cell in the width. -/
theorem pairingDataSkipped_sum_le {k : ℕ} (x : PairingReferenceSpace)
    (h : pairingUnbounded (fun i => x.1 (0,i)) (fun i => x.1 (1,i)))
    (U L : ℕ) (B : Finset ℕ) (start : ℕ → ℕ) (pos : Fin k → ℕ → ℕ)
    (hend : ∀ N ∈ B, N+L ≤ U)
    (hstart : ∀ N ∈ B, ∀ j < L, start (N+j) = N) :
    (∑ N ∈ B, pairingDataSkipped (fun i => pos i N) N L x) ≤
      ((Finset.range U).filter (fun r => pairingLaterCell h r < U ∧
        pairingWindowContact (pairingEarlierCell h) (pairingLaterCell h) start pos (L+1) r)).card := by
  let A := fun i => x.1 (0,i)
  let F := fun i => x.1 (1,i)
  let S (N : ℕ) := ((Finset.range L).filter (fun j =>
    repeatedReplayCell (pairingCellAddress A F) (oldReadWindow N L (fun i => pos i N)) N j)).image
      (fun j => N+j)
  have hcard (N : ℕ) : (S N).card = pairingDataSkipped (fun i => pos i N) N L x := by
    unfold S pairingDataSkipped
    rw [Finset.card_image_of_injective _ (fun _ _ he => Nat.add_left_cancel he)]
  have hindex (N n : ℕ) (hN : N ∈ B) (hn : n ∈ S N) : start n = N := by
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hn
    exact hstart N hN j (Finset.mem_range.mp (Finset.mem_filter.mp hj).1)
  have hdis : (B : Set ℕ).PairwiseDisjoint S := by
    intro n hn m hm hne
    exact Finset.disjoint_left.mpr (fun z hz hz' => hne ((hindex n z hn hz).symm.trans (hindex m z hm hz')))
  have hsub : B.biUnion S ⊆ (Finset.range U).filter (pairingSkippedLeader A F start pos (L+1)) := by
    intro n hn
    obtain ⟨N,hN,hn⟩ := Finset.mem_biUnion.mp hn
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hn
    obtain ⟨hjL,hrep⟩ := Finset.mem_filter.mp hj
    have hj' := Finset.mem_range.mp hjL
    have hN' := hend N hN
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
      pairingSkippedLeader_of_block A F start pos N L j (hstart N hN j hj') hrep⟩
  calc
    _ = (B.biUnion S).card := by rw [Finset.card_biUnion hdis]; simp only [hcard]
    _ ≤ _ := (Finset.card_le_card hsub).trans (pairingSkippedLeader_card h start pos (L+1) U)

end
end Agafonov.Algthermo.Heads
