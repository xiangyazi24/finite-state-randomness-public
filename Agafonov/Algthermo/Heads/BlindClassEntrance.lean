module
public import Agafonov.Algthermo.Heads.BlindDrift
public import Agafonov.Algthermo.QuotaReplayQueue
public import Agafonov.Algthermo.SelectorCycles
public import Agafonov.RecurrentComponent
@[expose] public section

/-!
# A common entrance word for the erased blind chain

In the restricted blind separator (§2.3), bounded erased records
form a finite graph. One finite leader word puts every possible
entrance in a closed class, so disjoint trials of this word bound
the transient part of the local atom estimate.
-/

namespace Agafonov.Algthermo.Heads

open Algthermo
open scoped Classical

private def blindRegisterValue {k : ℕ} (q : ReplayRegister (Fin 2 × Bool) k × Bool) : BlindDriftState :=
  (q.1.val,q.2)

private def blindRegisterSelector (k : ℕ) (F : List (Fin 2 × Bool) → Fin 2 → Bool) :
    Selector (Fin 2) (ReplayRegister (Fin 2 × Bool) k × Bool) where
  start := (⟨[],by simp⟩,false)
  keep _ := false
  step q b :=
    let next := blindDriftStep k F (blindRegisterValue q) b
    (⟨next.1,by simp [next,blindDriftStep]⟩,next.2)

private theorem blindRegister_run (k : ℕ) (F : List (Fin 2 × Bool) → Fin 2 → Bool)
    (q : ReplayRegister (Fin 2 × Bool) k × Bool) (w : List (Fin 2)) :
    blindRegisterValue ((blindRegisterSelector k F).run q w) =
      w.foldl (blindDriftStep k F) (blindRegisterValue q) := by
  induction w generalizing q with
  | nil => rfl
  | cons b w ih => exact ih ((blindRegisterSelector k F).step q b)

/-- A nonempty common leader word sends every bounded record state
into some nonempty closed communicating class. -/
theorem blindDrift_closed_word (k : ℕ) (F : List (Fin 2 × Bool) → Fin 2 → Bool) :
    ∃ w : List (Fin 2), w ≠ [] ∧ ∀ s : BlindDriftState, s.1.length ≤ k →
      ∃ C : Finset BlindDriftState, ClosedLetterClass (blindDriftStep k F) C ∧
        w.foldl (blindDriftStep k F) s ∈ C := by
  classical
  let Q := ReplayRegister (Fin 2 × Bool) k × Bool
  let M := blindRegisterSelector k F
  let all : List Q := (Finset.univ : Finset Q).toList
  have hcover (q : Q) : q ∈ all := by simp [all]
  have hreach (q : Q) := M.exists_closedState_of_cover all q (fun r _ => hcover r)
  obtain ⟨w,hw⟩ := M.exists_closed_word_of_list hreach all
  refine ⟨w++[0],by simp,?_⟩
  intro s hs
  let q : Q := (⟨s.1,hs⟩,s.2)
  let z := M.run q (w++[0])
  have hclosed : M.ClosedState z := by
    rw [show z = M.run (M.run q w) [0] from M.run_append q w [0]]
    exact (hw q (hcover q)).run [0]
  let D := Finset.univ.filter (M.Reaches z)
  let C := D.image (blindRegisterValue (k:=k))
  have hz : z ∈ D := Finset.mem_filter.mpr ⟨Finset.mem_univ _,Selector.Reaches.refl M z⟩
  have hC : ClosedLetterClass (blindDriftStep k F) C := by
    refine ⟨⟨blindRegisterValue z,Finset.mem_image_of_mem _ hz⟩,?_,?_⟩
    · intro v hv b
      obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp hv
      apply Finset.mem_image.mpr
      refine ⟨M.step r b,?_ ,rfl⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (Finset.mem_filter.mp hr).2.trans ⟨[b],rfl⟩⟩
    · intro u hu v hv
      obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp hu
      obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hv
      have hrs := hclosed r (Finset.mem_filter.mp hr).2
      obtain ⟨l,hl⟩ := hrs.trans (Finset.mem_filter.mp ht).2
      exact ⟨l,(blindRegister_run k F r l).symm.trans (congrArg blindRegisterValue hl)⟩
  refine ⟨C,hC,?_⟩
  have he : blindRegisterValue z = (w++[0]).foldl (blindDriftStep k F) s :=
    blindRegister_run k F q (w++[0])
  exact he ▸ Finset.mem_image_of_mem blindRegisterValue hz

end Agafonov.Algthermo.Heads
