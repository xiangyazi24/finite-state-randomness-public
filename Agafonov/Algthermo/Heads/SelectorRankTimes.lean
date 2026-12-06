module
public import Agafonov.Algthermo.Heads.SelectorCopyFootprintRanges
@[expose] public section

/-!
# Physical stopping times of retained ranks

The predictable lag estimates of *Selection-based multi-head
Kamae–Weiss* (§3.9.3) use physical stopping times on a causal tape.
Once a later retained rank is reached, every earlier rank and its
physical time are determined by that stopping word.
-/

namespace Agafonov.Algthermo.Heads

open Algthermo Multihead

/-- Every rank already consumed in a word has a retained pre-read
position before the end of the word. -/
theorem selectorRankStop_take_exists {q : ℕ} (S : Selector (Fin 2) (Fin q))
    (s : Fin q) (w : List (Fin 2)) (r : ℕ) (hr : r < (S.select s w).length) :
    ∃ n < w.length, selectorRankStop S s r (w.take n) := by
  induction w generalizing s r with
  | nil => simp [Selector.select] at hr
  | cons b w ih =>
    cases hk : S.keep s
    · have hr' : r < (S.select (S.step s b) w).length := by
        simpa [Selector.select,hk] using hr
      obtain ⟨n,hn,hs⟩ := ih (S.step s b) r hr'
      refine ⟨n+1,by simp only [List.length_cons]; omega,?_⟩
      simpa [selectorRankStop,List.take_succ_cons,Selector.select,Selector.run,hk] using hs
    · cases r with
      | zero => exact ⟨0,by simp,⟨rfl,hk⟩⟩
      | succ r =>
        have H : (S.select s (b::w)).length = (S.select (S.step s b) w).length+1 := by
          simp [Selector.select,hk]
        rw [H] at hr
        obtain ⟨n,hn,hs⟩ := ih (S.step s b) r (by omega)
        refine ⟨n+1,by simp only [List.length_cons]; omega,?_⟩
        unfold selectorRankStop at hs ⊢
        simp [List.take_succ_cons,Selector.select,Selector.run,hk,hs.1,hs.2]

private theorem physicalPrefix_take {A : Type*} (x : ℕ → A) (M n : ℕ) (hn : n ≤ M) :
    (prefixList x M).take n = prefixList x n := by
  have h := prefix_add x n (M-n)
  rw [Nat.add_sub_of_le hn] at h
  rw [h,List.take_left' (prefix_length _ _)]

/-- The retained rank seen before reading at physical time n. -/
def selectorCopyAtRank {q : ℕ} (S : Selector (Fin 2) (Fin q)) (s : Fin q)
    (g : ℕ → ℕ) (x : SelectorCopyRoots → Fin 2) (r n : ℕ) : Prop :=
  selectorRankStop S s r (freshQueryWord (selectorCopyRoot S s g) x n)

/-- At a fixed rank the retained physical position is unique. -/
theorem selectorCopyAtRank_unique {q : ℕ} (S : Selector (Fin 2) (Fin q)) (s : Fin q)
    (g : ℕ → ℕ) (x : SelectorCopyRoots → Fin 2) (r n m : ℕ)
    (hn : selectorCopyAtRank S s g x r n) (hm : selectorCopyAtRank S s g x r m) : n = m := by
  let tape := freshQueryTape (selectorCopyRoot S s g) x
  let u := prefixList tape n
  let v := prefixList tape m
  have hu : selectorRankStop S s r u := by simpa only [u,tape,freshQueryTape_word,selectorCopyAtRank] using hn
  have hv : selectorRankStop S s r v := by simpa only [v,tape,freshQueryTape_word,selectorCopyAtRank] using hm
  have hut : tape ∈ {f | prefixList f u.length = u} := by
    change prefixList tape u.length = u
    rw [show u.length = n from prefix_length _ _]
  have hvt : tape ∈ {f | prefixList f v.length = v} := by
    change prefixList tape v.length = v
    rw [show v.length = m from prefix_length _ _]
  by_contra hne
  have huv : u ≠ v := fun h => hne ((prefix_length _ _).symm.trans
    ((congrArg List.length h).trans (prefix_length _ _)))
  exact Set.disjoint_left.mp (selectorRankStop_cylinders_disjoint S s r u v hu hv huv) hut hvt

/-- Every earlier rank occurs strictly before a prescribed later
retained rank. -/
theorem selectorCopyAtRank_exists_before {q : ℕ} (S : Selector (Fin 2) (Fin q)) (s : Fin q)
    (g : ℕ → ℕ) (x : SelectorCopyRoots → Fin 2) (r r' n : ℕ) (hle : r < r')
    (hn : selectorCopyAtRank S s g x r' n) :
    ∃ m < n, selectorCopyAtRank S s g x r m := by
  let tape := freshQueryTape (selectorCopyRoot S s g) x
  let w := prefixList tape n
  have hw : selectorRankStop S s r' w := by simpa only [w,tape,freshQueryTape_word,selectorCopyAtRank] using hn
  obtain ⟨m,hm,hstop⟩ := selectorRankStop_take_exists S s w r (hle.trans_eq hw.1.symm)
  have hlen : w.length = n := prefix_length _ _
  rw [hlen] at hm
  rw [show w.take m = prefixList tape m from physicalPrefix_take tape n m hm.le,
    show prefixList tape m = freshQueryWord (selectorCopyRoot S s g) x m from freshQueryTape_word _ _ _] at hstop
  exact ⟨m,hm,hstop⟩

/-- Realizations of a fixed stopping word give the same earlier
retained ranks at every earlier physical time. -/
theorem selectorCopyAtRank_congr_prefix {q : ℕ} (S : Selector (Fin 2) (Fin q)) (s : Fin q)
    (g : ℕ → ℕ) (x y : SelectorCopyRoots → Fin 2) (M r n : ℕ) (hn : n ≤ M)
    (he : freshQueryWord (selectorCopyRoot S s g) x M = freshQueryWord (selectorCopyRoot S s g) y M) :
    selectorCopyAtRank S s g x r n ↔ selectorCopyAtRank S s g y r n := by
  let X := freshQueryTape (selectorCopyRoot S s g) x
  let Y := freshQueryTape (selectorCopyRoot S s g) y
  have h : prefixList X M = prefixList Y M := by simpa only [X,Y,freshQueryTape_word] using he
  have hn' : prefixList X n = prefixList Y n := by
    simpa only [physicalPrefix_take _ _ _ hn] using congrArg (List.take n) h
  unfold selectorCopyAtRank
  rw [← freshQueryTape_word _ x,← freshQueryTape_word _ y]
  exact Iff.of_eq (congrArg (selectorRankStop S s r) hn')

end Agafonov.Algthermo.Heads
