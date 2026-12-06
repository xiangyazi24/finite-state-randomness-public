module
public import Agafonov.Algthermo.StorageGibbs.QueueReplay
public import Agafonov.Algthermo.StorageGibbs.StageCosts
@[expose] public section

/-!
# The queue predictor's prefix cost

Dyadic capture and successive rotations give the finite-prefix cost
in the queue part of Theorem 7.6 of the half-barrier paper.
-/

namespace Agafonov.Algthermo.StorageGibbs

open Algthermo.Storage

noncomputable section

/-- The repeated-prefix stages of the frozen queue tape. -/
def queueStageWord (j : ℕ) : Word :=
  (List.replicate (2^j+1) (prefixList lexTape (2^j))).flatten

/-- There are exactly one capture and as many replay passes as there are
symbols in the capture. -/
theorem queueStageWord_length (j : ℕ) : (queueStageWord j).length = (2^j+1) * 2^j := by
  simp [queueStageWord, List.length_flatten, List.map_replicate, List.sum_replicate]

/-- A word of length at least two decomposes into its initial part and
its two terminal bits. -/
theorem word_terminal_pair (v : Word) (h : 2 ≤ v.length) :
    ∃ u : Word, ∃ a b : Bit, v = u ++ [a,b] := by
  cases hr : v.reverse with
  | nil =>
      have he : v = [] := by simpa using congrArg List.reverse hr
      simp [he] at h
  | cons b tail =>
      cases tail with
      | nil =>
          have he : v = [b] := by simpa using congrArg List.reverse hr
          simp [he] at h
      | cons a u =>
          refine ⟨u.reverse, a, b, ?_⟩
          rw [← List.reverse_reverse v, hr]
          simp [List.reverse_cons, List.append_assoc]

private theorem queueStageRun (j : ℕ) :
    ReadScore rotatingQueueGambler.control (fun c => rotatingQueueGambler.bet c.state c.top)
      (queuePassConfig .capture (queueClock (2^(j+1)-2)))
      (queueStageWord (j+1))
      (queuePassConfig .capture (queueClock (2^(j+2)-2))) (2^(j+1)) := by
  let y := prefixList lexTape (2^(j+1))
  have hy : y.length = 2^(j+1) := prefix_length _ _
  have hp : 2 ≤ 2^(j+1) := by rw [pow_succ]; have := Nat.two_pow_pos j; omega
  obtain ⟨u,a,b,hu⟩ := word_terminal_pair y (hp.trans_eq hy.symm)
  have hl : u.length + 2 = 2^(j+1) := by
    rw [hu] at hy
    simpa using hy
  have hl₀ : u.length = 2^(j+1)-2 := by omega
  have hl₁ : 2*u.length+2 = 2^(j+2)-2 := by
    rw [show j+2 = (j+1)+1 by omega, pow_succ]
    omega
  unfold queueStageWord
  change ReadScore _ _ _ (List.replicate (2^(j+1)+1) y).flatten _ _
  rw [hu]
  have hyl : (u ++ [a,b]).length = 2^(j+1) := by rw [← hu]; exact hy
  have hs := queueStage_score u a b
  dsimp only at hs
  rw [hl₁, hyl, hl₀] at hs
  exact hs

private theorem queueAssemblyRun (j : ℕ) :
    ReadScore rotatingQueueGambler.control (fun c => rotatingQueueGambler.bet c.state c.top)
      rotatingQueueGambler.control.initial (stageAssembly queueStageWord j)
      (queuePassConfig .capture (queueClock (2^(j+1)-2))) (2^(j+1)-2) := by
  induction j with
  | zero => exact ReadScore.nil _
  | succ j ih =>
      rw [stageAssembly_succ]
      have hq := ih.append (queueStageRun j)
      have hp : 2 ≤ 2^(j+1) := by rw [pow_succ]; have := Nat.two_pow_pos j; omega
      have he : 2^(j+1)-2+2^(j+1) = 2^(j+1+1)-2 := by
        rw [pow_succ 2 (j+1)]
        omega
      simpa only [he, Nat.add_assoc] using hq

/-- The concrete queue gambler has the prescribed positive square-root
cost on every positive-length prefix of the frozen queue tape. -/
theorem queueCost : sublinearCost rotatingQueueGambler.wordMass queueTape := by
  have hlen (j : ℕ) : (2^(j+1))^2 ≤ (queueStageWord (j+1)).length := by
    rw [queueStageWord_length, pow_two]
    exact Nat.mul_le_mul_right _ (Nat.le_succ _)
  have hpos (j : ℕ) : 0 < (queueStageWord (j+1)).length :=
    (by positivity : 0 < (2^(j+1) : ℕ)^2).trans_le (hlen j)
  change sublinearCost (mass rotatingQueueGambler.control .early
    (fun c => rotatingQueueGambler.bet c.state c.top)) (concatenate queueStageWord)
  refine sublinearCost_of_stage_mass _ _ _ hlen ?_
  intro j
  have h := queueAssemblyRun j
  rw [← prefixList_concatenate_endpoint queueStageWord hpos j] at h
  have hmass := mass_of_readScore (fun _ => rfl) (concatenate queueStageWord)
    (stageAssembly queueStageWord j).length h
  rw [prefixList_concatenate_endpoint queueStageWord hpos j] at hmass
  rw [hmass]
  exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.sub_le _ _)

end

end Agafonov.Algthermo.StorageGibbs
