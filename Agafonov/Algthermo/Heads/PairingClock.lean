module
public import Agafonov.Algthermo.Heads.PairingTape
@[expose] public section

/-!
# Synchronization rate from runs of the pairing flags

In the pairing process of the adaptive three-head separation (§3),
an unequal pair leaves the zero cursor fixed. The next zero on the
other flag stream forces synchronization. A bound on runs of ones
therefore gives a deterministic lower bound on the pair clock.
-/

namespace Agafonov.Algthermo.Heads

open scoped Classical

/-- The completed pair clock advances exactly on synchronized rounds. -/
theorem pairingCount_succ (A B : ℕ → Fin 2) (j : ℕ) :
    (pairingRun A B (j+1)).2.2 =
      (pairingRun A B j).2.2 + if pairingSync A B j then 1 else 0 := by
  let s := pairingRun A B j
  change s.2.2 + (if A s.1 = B s.2.1 then 1 else 0) =
    s.2.2 + (if pairingSync A B j then 1 else 0)
  by_cases h : pairingSync A B j
  · have h' : A s.1 = B s.2.1 := h
    rw [ite_eq_left h,ite_eq_left h']
  · have h' : A s.1 ≠ B s.2.1 := h
    rw [ite_eq_right h,ite_eq_right h']

/-- The completed pair count is nondecreasing in the round number. -/
theorem pairingCount_mono (A B : ℕ → Fin 2) :
    Monotone (fun n => (pairingRun A B n).2.2) := by
  apply monotone_nat_of_le_succ
  intro n
  rw [pairingCount_succ]
  exact Nat.le_add_right _ _

/-- The two cursor addresses and the number of completed pairs are
bounded above by the number of elapsed rounds. -/
theorem pairingClock_le (A B : ℕ → Fin 2) (j : ℕ) :
    (pairingRun A B j).1 ≤ j ∧ (pairingRun A B j).2.1 ≤ j ∧ (pairingRun A B j).2.2 ≤ j := by
  induction j with
  | zero => simp [pairingRun]
  | succ j ih =>
    let s := pairingRun A B j
    change s.1 ≤ j ∧ s.2.1 ≤ j ∧ s.2.2 ≤ j at ih
    rw [pairingRun]
    change s.1 + (if A s.1 = B s.2.1 ∨ A s.1 = 1 then 1 else 0) ≤ j+1 ∧
      s.2.1 + (if A s.1 = B s.2.1 ∨ B s.2.1 = 1 then 1 else 0) ≤ j+1 ∧
      s.2.2 + (if A s.1 = B s.2.1 then 1 else 0) ≤ j+1
    exact ⟨Nat.add_le_add ih.1 (by split <;> decide),
      Nat.add_le_add ih.2.1 (by split <;> decide), Nat.add_le_add ih.2.2 (by split <;> decide)⟩

/-- Swapping the flag streams swaps the positions and retains the pair count. -/
theorem pairingRun_swap (A B : ℕ → Fin 2) (j : ℕ) :
    pairingRun B A j = ((pairingRun A B j).2.1,(pairingRun A B j).1,(pairingRun A B j).2.2) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    let s := pairingRun A B j
    rw [pairingRun, pairingRun, ih]
    change (s.2.1 + (if B s.2.1 = A s.1 ∨ B s.2.1 = 1 then 1 else 0),
        s.1 + (if B s.2.1 = A s.1 ∨ A s.1 = 1 then 1 else 0),
        s.2.2 + (if B s.2.1 = A s.1 then 1 else 0)) =
      (s.2.1 + (if A s.1 = B s.2.1 ∨ B s.2.1 = 1 then 1 else 0),
        s.1 + (if A s.1 = B s.2.1 ∨ A s.1 = 1 then 1 else 0),
        s.2.2 + (if A s.1 = B s.2.1 then 1 else 0))
    by_cases h : A s.1 = B s.2.1
    · simp [h]
    · have h' : B s.2.1 ≠ A s.1 := Ne.symm h
      simp [h,h']

private theorem pairingSync_swap (A B : ℕ → Fin 2) (j : ℕ) :
    pairingSync B A j ↔ pairingSync A B j := by
  unfold pairingSync
  rw [pairingRun_swap]
  exact eq_comm

private theorem pairing_stuck_second (A B : ℕ → Fin 2) (j d : ℕ)
    (hB : B (pairingRun A B j).2.1 = 0) (hn : ∀ u < d, ¬ pairingSync A B (j+u)) :
    pairingRun A B (j+d) =
      ((pairingRun A B j).1+d,(pairingRun A B j).2.1,(pairingRun A B j).2.2) ∧
        ∀ u < d, A ((pairingRun A B j).1+u) = 1 := by
  induction d with
  | zero => simp
  | succ d ih =>
    let s := pairingRun A B j
    change B s.2.1 = 0 at hB
    have hstep := hn d (Nat.lt_succ_self _)
    obtain ⟨hr,hones⟩ := ih (fun u hu => hn u (hu.trans (Nat.lt_succ_self d)))
    change pairingRun A B (j+d) = (s.1+d,s.2.1,s.2.2) at hr
    have ha : A (s.1+d) = 1 := by
      have hne : A (s.1+d) ≠ 0 := by simpa [pairingSync,hr,hB] using hstep
      generalize H : A (s.1+d) = a at hne ⊢
      fin_cases a <;> simp_all
    constructor
    · rw [Nat.add_succ, pairingRun, hr]
      change (s.1+d+(if A (s.1+d) = B s.2.1 ∨ A (s.1+d) = 1 then 1 else 0),
          s.2.1+(if A (s.1+d) = B s.2.1 ∨ B s.2.1 = 1 then 1 else 0),
          s.2.2+(if A (s.1+d) = B s.2.1 then 1 else 0)) =
        (s.1+(d+1),s.2.1,s.2.2)
      norm_num [ha,hB,Nat.add_assoc]
    · intro u hu
      by_cases hd : u < d
      · exact hones u hd
      · have he : u = d := by omega
        simpa only [he] using ha

/-- If each flag stream has a zero within the next `W` sequential cells
at every cursor address up to `N`, every `W`-round block starting
before `N` contains a synchronization. -/
theorem pairingSync_of_flag_zeros (A B : ℕ → Fin 2) (N W : ℕ) (hW : 0 < W)
    (hA : ∀ n ≤ N, ∃ u < W, A (n+u)=0) (hB : ∀ n ≤ N, ∃ u < W, B (n+u)=0)
    (j : ℕ) (hj : j ≤ N) : ∃ u < W, pairingSync A B (j+u) := by
  by_contra! hnone
  let s := pairingRun A B j
  by_cases hb : B s.2.1 = 0
  · obtain ⟨u,hu,hzero⟩ := hA s.1 ((pairingClock_le A B j).1.trans hj)
    have hone := (pairing_stuck_second A B j W hb hnone).2 u hu
    rw [hzero] at hone
    exact (by decide : (0 : Fin 2) ≠ 1) hone
  · have hsync := hnone 0 hW
    have ha : A s.1 = 0 := by
      have hne : A s.1 ≠ B s.2.1 := by simpa only [Nat.add_zero, pairingSync] using hsync
      generalize ha : A s.1 = a at hne ⊢
      generalize hb' : B s.2.1 = b at hb hne
      fin_cases a <;> fin_cases b <;> simp_all
    have haz : A (pairingRun B A j).2.1 = 0 := by rw [pairingRun_swap]; exact ha
    have hnot : ∀ u < W, ¬ pairingSync B A (j+u) :=
      fun u hu hs => hnone u hu ((pairingSync_swap A B (j+u)).1 hs)
    obtain ⟨u,hu,hzero⟩ := hB s.2.1 ((pairingClock_le A B j).2.1.trans hj)
    have hone := (pairing_stuck_second B A j W haz hnot).2 u hu
    rw [pairingRun_swap] at hone
    change B (s.2.1+u) = 1 at hone
    rw [hzero] at hone
    exact (by decide : (0 : Fin 2) ≠ 1) hone

/-- The pair count at a horizon `N` is at least the number of full
`W`-round blocks covered by the flag-run bound. -/
theorem pairingCount_ge_div_of_flag_zeros (A B : ℕ → Fin 2) (N W : ℕ) (hW : 0 < W)
    (hA : ∀ n ≤ N, ∃ u < W, A (n+u)=0) (hB : ∀ n ≤ N, ∃ u < W, B (n+u)=0) :
    N/W ≤ (pairingRun A B N).2.2 := by
  let C := fun j => (pairingRun A B j).2.2
  have hblock (i : ℕ) (hi : i*W ≤ N) : i ≤ C (i*W) := by
    induction i with
    | zero => exact Nat.zero_le _
    | succ i ih =>
      rw [Nat.succ_mul] at hi ⊢
      have hle : i*W ≤ N := (Nat.le_add_right _ _).trans hi
      obtain ⟨u,hu,hs⟩ := pairingSync_of_flag_zeros A B N W hW hA hB (i*W) hle
      have hm : C (i*W) ≤ C (i*W+u) := pairingCount_mono A B (Nat.le_add_right _ _)
      have hj : i*W+u+1 ≤ i*W+W := by omega
      have hplus : C (i*W+u+1) = C (i*W+u)+1 := by
        dsimp [C]
        rw [pairingCount_succ, ite_eq_left hs]
      have hlast : C (i*W+u+1) ≤ C (i*W+W) := pairingCount_mono A B hj
      rw [hplus] at hlast
      exact (Nat.succ_le_succ ((ih hle).trans hm)).trans hlast
  have h := Nat.div_mul_le_self N W
  exact (hblock (N/W) h).trans (pairingCount_mono A B h)

end Agafonov.Algthermo.Heads
