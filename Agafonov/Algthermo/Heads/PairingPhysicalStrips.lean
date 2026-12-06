module
public import Agafonov.Algthermo.Heads.PairingStripCutoff
public import Agafonov.Algthermo.Heads.StrideRowOccupancy
@[expose] public section

/-!
# Transferring the pairing walk bounds to physical gaps

The finite-window argument in the adaptive three-head separation
(§5) counts the actual paired endpoints. Rank order and the signed
walk identity give both a range bound and a linear strip count for
those endpoints.
-/

namespace Agafonov.Algthermo.Heads

open scoped Classical

noncomputable section

/-- The lag of the pair of index r is the absolute affine image of
the signed displacement after r+1 excursions. -/
theorem pairingCellGap_eq_walk {A B : ℕ → Fin 2} (h : pairingUnbounded A B)
    (hA : ∀ N, ∃ j, A (N+j) = 0) (hB : ∀ N, ∃ j, B (N+j) = 0) (r : ℕ) :
    pairingLaterCell h r-pairingEarlierCell h r =
      Int.natAbs (4*pairingExcursionWalk A B (r+1)+1) := by
  rw [pairingCellGap_eq,pairingRank_displacement_eq h hA hB,pairingExcursionWalk]

/-- A signed range bound implies the corresponding envelope of
physical pair gaps through the same rank horizon. -/
theorem pairingCellGap_range {A B : ℕ → Fin 2} (h : pairingUnbounded A B)
    (hA : ∀ N, ∃ j, A (N+j) = 0) (hB : ∀ N, ∃ j, B (N+j) = 0)
    (N R : ℕ) (hw : ∀ n ≤ N, |(pairingExcursionWalk A B n : ℝ)| ≤ (R : ℝ)) :
    ∀ r < N, pairingLaterCell h r-pairingEarlierCell h r ≤ 4*R+1 := by
  intro r hr
  rw [pairingCellGap_eq_walk h hA hB]
  have H := hw (r+1) hr
  have hd : -(R : ℤ) ≤ pairingExcursionWalk A B (r+1) ∧
      pairingExcursionWalk A B (r+1) ≤ (R : ℤ) := by exact_mod_cast (abs_le.mp H)
  omega

/-- The stride bounds give a uniform count of pairs in a physical
lag band on any interval of pair ranks. Excluding pairs outside the
physical horizon can only decrease the count. -/
theorem pairingCellGap_interval_le {A B : ℕ → Fin 2} (h : pairingUnbounded A B)
    (hA : ∀ N, ∃ j, A (N+j) = 0) (hB : ∀ N, ∃ j, B (N+j) = 0)
    (N d w : ℕ) (hd : 0 < d) (p t : ℝ) (hp : 0 ≤ p) (ht : 0 ≤ t)
    (hrow : ∀ a m z : ℕ, a ≤ N → m ≤ N → z ≤ N →
      (pairingStrideBandCount A B a m d z w : ℝ) ≤ p*(m : ℝ)+t) :
    ∀ a L z : ℕ, a+L ≤ N →
      (((Finset.Ico a (a+L)).filter (fun r => pairingLaterCell h r < N ∧
        z ≤ pairingLaterCell h r-pairingEarlierCell h r ∧
        pairingLaterCell h r-pairingEarlierCell h r < z+4*w)).card : ℝ) ≤
      p*L+d*(t+1) := by
  intro a L z hN
  let g (r : ℕ) := pairingLaterCell h r-pairingEarlierCell h r
  let hit (r : ℕ) := z ≤ g r ∧ g r < z+4*w
  by_cases hz : z ≤ N
  · apply (Nat.cast_le.mpr (Finset.card_le_card (show
      (Finset.Ico a (a+L)).filter (fun r => pairingLaterCell h r < N ∧ hit r) ⊆
      @Finset.filter ℕ hit (fun r => Classical.propDecidable (hit r)) (Finset.Ico a (a+L)) from by
        intro r hr
        have hh := Finset.mem_filter.mp hr
        simp only [Finset.mem_filter]
        exact ⟨hh.1,hh.2.2⟩))).trans
    apply strideRowOccupancy_le hit a L d hd p t hp ht
    intro r _ hr
    let m := (L-1-r)/d
    have h₁ : a+r+1 ≤ N := by omega
    have h₂ : m ≤ N := (Nat.div_le_self _ _).trans (by omega)
    have H := hrow (a+r+1) m z h₁ h₂ hz
    simpa only [pairingStrideBandCount,hit,g,pairingCellGap_eq_walk h hA hB,Nat.add_right_comm] using H
  · have he : (Finset.Ico a (a+L)).filter (fun r => pairingLaterCell h r < N ∧ hit r) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro r hr
      have H := (Finset.mem_filter.mp hr).2
      dsimp only [hit,g] at H
      omega
    change (((Finset.Ico a (a+L)).filter (fun r => pairingLaterCell h r < N ∧ hit r)).card : ℝ) ≤ _
    rw [he,Finset.card_empty,Nat.cast_zero]
    positivity

end
end Agafonov.Algthermo.Heads
