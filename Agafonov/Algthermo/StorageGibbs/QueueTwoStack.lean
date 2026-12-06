module
public import Agafonov.Algthermo.StorageGibbs.RepeatedPrefixNormality
public import Agafonov.Algthermo.StorageGibbs.StackCost
public import Agafonov.Algthermo.StorageGibbs.StorageCost
@[expose] public section

/-!
# Queue and two-stack optimality on normal tapes

The repeated-prefix normality, square-root costs and dimension
consequences in Theorem 7.6 of the half-barrier paper.
-/

namespace Agafonov.Algthermo.StorageGibbs

open Algthermo.Storage

noncomputable section

private theorem pairCopies_flatten (j : ℕ) (v w : Word) :
    ((List.replicate j [v,w]).flatten).flatten = (List.replicate j (v ++ w)).flatten := by
  induction j with
  | zero => rfl
  | succ j ih => simp only [List.replicate_succ, List.flatten_cons,
      List.flatten_append, List.flatten_nil, List.append_nil, ih]

/-- The frozen two-stack tape is normal. -/
theorem twoStackTape_isNormal : IsNormal twoStackTape := by
  let chunks (j : ℕ) : List Word :=
    let y := prefixList lexTape (2^j)
    y :: (List.replicate (2^j) [y.reverse,y]).flatten
  have he (j : ℕ) : (chunks j).flatten = stackStageWord j := by
    simp only [chunks, List.flatten_cons, pairCopies_flatten, stackStageWord]
  change IsNormal (concatenate stackStageWord)
  rw [show stackStageWord = (fun j => (chunks j).flatten) by funext j; exact (he j).symm]
  refine repeatedPrefix_isNormal lexTape lexTape_isNormal chunks ?_ ?_
  · intro j v hv
    simp only [chunks, List.mem_cons, List.mem_flatten] at hv
    rcases hv with h | ⟨l, hl, hv⟩
    · exact Or.inl h
    · rw [List.eq_of_mem_replicate hl] at hv
      simpa [or_comm] using hv
  · intro j
    rw [he]
    exact stackStageWord_quadratic _

/-- The empty prefix of a real-time storage gambler has mass one. -/
theorem realTime_mass_empty {C : Type} (M : Control C) (bet : C → Wager)
    (h : ∀ c, M.silent c = false) : mass M .early bet [] = 1 := by
  let x : Tape := fun _ => 0
  have hr : ReadScore M bet M.initial (prefixList x 0) M.initial 0 := ReadScore.nil _
  simpa only [prefix_zero, pow_zero] using mass_of_readScore h x 0 hr

end

end Agafonov.Algthermo.StorageGibbs

namespace Agafonov.Algthermo.Storage

open Algthermo.StorageGibbs

/-- Real-time queues and two stacks achieve zero dimension on the two
frozen normal tapes, with positive prefix masses and the stated cost. -/
theorem queueTwoStack_holds : queueTwoStackStatement := by
  have hmQ : rotatingQueueGambler.wordMass ∈ Set.range QueueGambler.wordMass :=
    Set.mem_range_self rotatingQueueGambler
  have hmS : transferStackGambler.wordMass ∈ Set.range TwoStackGambler.wordMass :=
    Set.mem_range_self transferStackGambler
  have hQ : ∀ s, dimension s (Set.range QueueGambler.wordMass) queueTape = 0 :=
    dimension_zero_of_sublinearCost hmQ
      (by unfold QueueGambler.wordMass; rw [realTime_mass_empty _ _ (fun _ => rfl)]; norm_num)
      queueCost
  have hS : ∀ s, dimension s (Set.range TwoStackGambler.wordMass) twoStackTape = 0 :=
    dimension_zero_of_sublinearCost hmS
      (by unfold TwoStackGambler.wordMass; rw [realTime_mass_empty _ _ (fun _ => rfl)]; norm_num)
      stackCost
  exact ⟨⟨rotatingQueueGambler,queueCost⟩, ⟨transferStackGambler,stackCost⟩,
    queueTape_isNormal, twoStackTape_isNormal, fun s => ⟨hQ s,hS s⟩,
    bestConstant_zero_of_normal queueTape_isNormal (hQ false),
    bestConstant_zero_of_normal twoStackTape_isNormal (hS false)⟩

end Agafonov.Algthermo.Storage
