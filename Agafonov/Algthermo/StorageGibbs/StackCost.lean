module
public import Agafonov.Algthermo.StorageGibbs.StackCapture
public import Agafonov.Algthermo.StorageGibbs.QueueCost
@[expose] public section

/-!
# The two-stack predictor's prefix cost

The clocks, successive reverse/forward sweeps and complete-stage
mass bound give the two-stack cost in Theorem 7.6 of the half-barrier paper.
-/

namespace Agafonov.Algthermo.StorageGibbs

open Algthermo.Storage

noncomputable section

/-- The frozen stage starts with a capture and follows it by pairs of
reverse and forward copies of the captured word. -/
def stackStageWord (j : ℕ) : Word :=
  let y := prefixList lexTape (2^j)
  y ++ (List.replicate (2^j) (y.reverse ++ y)).flatten

/-- The captured length and the number of replay pairs determine the stage length. -/
theorem stackStageWord_length (j : ℕ) : (stackStageWord j).length = 2^j + 2^j * (2^j + 2^j) := by
  simp [stackStageWord, List.length_flatten, List.map_replicate, List.sum_replicate]

/-- Every stage has at least the square of its captured length. -/
theorem stackStageWord_quadratic (j : ℕ) : (2^j)^2 ≤ (stackStageWord j).length := by
  rw [stackStageWord_length, pow_two]
  exact (Nat.mul_le_mul_left _ (Nat.le_add_right _ _)).trans (Nat.le_add_left _ _)

private def captureSide : ℕ → Bool
  | 0 => false
  | n+1 => !(captureSide n)

private theorem stackStageRun (j : ℕ) :
    ReadScore transferStackGambler.control
      (fun c => transferStackGambler.bet c.1 c.2.1.head? c.2.2.head?)
      (stackPassConfig (captureSide j) .capture (stackClock (2^(j+1)-2)) [])
      (stackStageWord (j+1))
      (stackPassConfig (captureSide (j+1)) .capture (stackClock (2^(j+2)-2)) []) (2^(j+1)) := by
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
  change ReadScore _ _ _ (y ++ (List.replicate (2^(j+1)) (y.reverse ++ y)).flatten) _ _
  rw [hu]
  have hyl : (u ++ [a,b]).length = 2^(j+1) := by rw [← hu]; exact hy
  have hs := stackStage_score (captureSide j) u a b
  dsimp only at hs
  rw [hl₁,hyl,hl₀] at hs
  simpa only [captureSide] using hs

private theorem stackAssemblyRun (j : ℕ) :
    ReadScore transferStackGambler.control
      (fun c => transferStackGambler.bet c.1 c.2.1.head? c.2.2.head?)
      transferStackGambler.control.initial (stageAssembly stackStageWord (j+1))
      (stackPassConfig (captureSide (j+1)) .capture (stackClock (2^(j+2)-2)) []) (2^(j+2)-2) := by
  induction j with
  | zero =>
      have hy : prefixList lexTape 2 = [lexTape 0, lexTape 1] := by
        simp [prefixList, List.ofFn_succ, List.ofFn_zero]
      simpa [stageAssembly, stackStageWord, hy, captureSide] using
        stackSeed_score (lexTape 0) (lexTape 1)
  | succ j ih =>
      rw [stageAssembly_succ]
      have hq := ih.append (stackStageRun (j+1))
      have hp : 2 ≤ 2^(j+2) := by
        rw [show j+2 = j+1+1 by omega, pow_succ]
        have := Nat.two_pow_pos (j+1)
        omega
      have he : 2^(j+2)-2+2^(j+2) = 2^(j+2+1)-2 := by
        rw [pow_succ 2 (j+2)]
        omega
      simpa only [he, Nat.add_assoc] using hq

/-- The concrete two-stack gambler has the prescribed positive square-root
cost on every positive-length prefix of the frozen two-stack tape. -/
theorem stackCost : sublinearCost transferStackGambler.wordMass twoStackTape := by
  have hpos (j : ℕ) : 0 < (stackStageWord (j+1)).length :=
    (by positivity : 0 < (2^(j+1) : ℕ)^2).trans_le (stackStageWord_quadratic _)
  change sublinearCost (mass transferStackGambler.control .early
    (fun c => transferStackGambler.bet c.1 c.2.1.head? c.2.2.head?)) (concatenate stackStageWord)
  refine sublinearCost_of_stage_mass _ _ _ (fun j => stackStageWord_quadratic (j+1)) ?_
  intro j
  cases j with
  | zero =>
      change (1/2 : ℝ)^(2 : ℕ) ≤
        mass transferStackGambler.control .early _ []
      have hr : ReadScore transferStackGambler.control
          (fun c => transferStackGambler.bet c.1 c.2.1.head? c.2.2.head?)
          transferStackGambler.control.initial (prefixList (concatenate stackStageWord) 0)
          transferStackGambler.control.initial 0 := ReadScore.nil _
      have h := mass_of_readScore (fun _ => rfl) _ _ hr
      rw [prefix_zero, pow_zero] at h
      rw [h]
      norm_num
  | succ j =>
      have h := stackAssemblyRun j
      rw [← prefixList_concatenate_endpoint stackStageWord hpos (j+1)] at h
      rw [← prefixList_concatenate_endpoint stackStageWord hpos (j+1),
        mass_of_readScore (fun _ => rfl) _ _ h]
      exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.sub_le _ _)

end

end Agafonov.Algthermo.StorageGibbs
