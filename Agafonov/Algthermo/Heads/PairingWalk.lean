module
public import Agafonov.Algthermo.Heads.PairingExcursionPartition
public import Agafonov.Algthermo.Heads.PairingRankGeometry
@[expose] public section

/-!
# The additive walk in pairing rank order

In the adaptive three-head separation (§§3.2 and 5), the physical
pair with a given rank is obtained at the last round of its
excursion. Its signed cursor displacement is the sum of excursion
displacements through that rank.
-/

namespace Agafonov.Algthermo.Heads

open Multihead

/-- The second cursor's excess over the first cursor's advance in one excursion. -/
def PairingExcursion.displacement (e : PairingExcursion) : ℤ :=
  (e.secondFlags.length : ℤ)-(e.firstFlags.length : ℤ)

private theorem pairingExcursion_rounds_pos (e : PairingExcursion) : 0 < e.rounds := by
  cases e <;> simp [PairingExcursion.rounds]

private theorem pairingRounds_pos (es : List PairingExcursion) (h : es ≠ []) :
    0 < (es.map PairingExcursion.rounds).sum := by
  cases es with
  | nil => exact (h rfl).elim
  | cons e es =>
      simp only [List.map_cons,List.sum_cons]
      exact (pairingExcursion_rounds_pos e).trans_le (Nat.le_add_right _ _)

private theorem pairingExcursions_last_sync (A B : ℕ → Fin 2) (es : List PairingExcursion)
    (hn : es ≠ [])
    (hA : prefixList A (es.flatMap PairingExcursion.firstFlags).length = es.flatMap PairingExcursion.firstFlags)
    (hB : prefixList B (es.flatMap PairingExcursion.secondFlags).length = es.flatMap PairingExcursion.secondFlags) :
    pairingSync A B ((es.map PairingExcursion.rounds).sum-1) := by
  induction es generalizing A B with
  | nil => exact (hn rfl).elim
  | cons e es ih =>
    simp only [List.flatMap_cons,List.length_append,prefix_add] at hA hB
    obtain ⟨ha,has⟩ := List.append_inj hA (prefix_length _ _)
    obtain ⟨hb,hbs⟩ := List.append_inj hB (prefix_length _ _)
    by_cases he : es = []
    · subst es
      simpa only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero] using
        matchingPairingExcursion_last_sync (show MatchingPairingExcursion A B e from ⟨ha,hb⟩)
    · let R := (es.map PairingExcursion.rounds).sum
      have hR : 0 < R := pairingRounds_pos es he
      have hs := ih _ _ he has hbs
      simp only [List.map_cons,List.sum_cons]
      change pairingSync A B (e.rounds+R-1)
      rw [show e.rounds+R-1 = e.rounds+(R-1) by omega]
      have hr := pairingExcursion_run A B e ha hb
      have hshift := pairingRun_shift A B e.rounds (R-1)
      dsimp only at hshift
      rw [hr] at hshift
      unfold pairingSync at hs ⊢
      rw [hshift]
      exact hs

private theorem pairingDisplacement_sum (es : List PairingExcursion) :
    ((es.flatMap PairingExcursion.secondFlags).length : ℤ)-
      ((es.flatMap PairingExcursion.firstFlags).length : ℤ) =
      (es.map PairingExcursion.displacement).sum := by
  induction es with
  | nil => rfl
  | cons e es ih =>
      simp only [List.flatMap_cons,List.length_append,Nat.cast_add,List.map_cons,List.sum_cons,
        PairingExcursion.displacement] at ih ⊢
      linarith only [ih]

/-- The two cursor positions of the pair with rank `r+1` give exactly
the excursion-sum displacement through that rank. -/
theorem pairingRank_displacement_eq {A B : ℕ → Fin 2} (h : pairingUnbounded A B)
    (hA : ∀ N, ∃ j, A (N+j) = 0) (hB : ∀ N, ∃ j, B (N+j) = 0) (r : ℕ) :
    (((pairingRun A B (pairingProductionRound h r+1)).2.1 : ℤ)-
      ((pairingRun A B (pairingProductionRound h r+1)).1 : ℤ)) =
      ((pairingExcursionPrefix A B (r+1)).map PairingExcursion.displacement).sum := by
  let es := pairingExcursionPrefix A B (r+1)
  let R := (es.map PairingExcursion.rounds).sum
  have hlen : es.length = r+1 := pairingExcursionPrefix_length A B (r+1)
  have hes : es ≠ [] := by intro he; rw [he,List.length_nil] at hlen; omega
  have hR : 0 < R := pairingRounds_pos es hes
  have hflags := (pairingExcursionPrefix_iff A B es hA hB).mp (by rw [hlen])
  have hsyn := pairingExcursions_last_sync A B es hes hflags.1 hflags.2
  have hrun := pairingExcursions_run A B es hflags.1 hflags.2
  change pairingRun A B R = _ at hrun
  have hrank : (pairingRun A B ((R-1)+1)).2.2 = r+1 := by
    rw [show R-1+1 = R by omega, hrun,hlen]
  rw [pairingProductionRound_eq h hsyn hrank,show R-1+1 = R by omega,hrun]
  exact pairingDisplacement_sum es

end Agafonov.Algthermo.Heads
