-- Agafonov/Algthermo/QuotaObservedBlocks.lean
import Agafonov.Algthermo.OrderedQuotaLaws
import Agafonov.Algthermo.QuotaAffineRanks
import Agafonov.Algthermo.QuotaFiniteControl

/-!
# Observed quota blocks
During a finite macro interval the state is updated by its prescribed
side reads and the leader letters seen so far. The retained word is
normalized only after specifying the interval's quota.
-/

namespace Agafonov.Algthermo

open scoped Classical
noncomputable section

def quotaObservedSelector {b k : ℕ} {Q : Type}
    (R : SelectionRule b k Q) (s : Q)
    (side : ℕ → List (Fin b) → Fin b → Fin k → Fin b) :
    Selector (Fin b) (Q × List (Fin b)) where
  start := (s,[])
  keep z := R.accepts z.1
  step z a := ((R.step z.1 (side z.2.length z.2 a,a)).1,z.2++[a])

/-- Actual observation reads reproduce the actual selector state
and the actual selected word on every subinterval of the block. -/
theorem quotaObservedSelector_realization {b k : ℕ} {Q : Type}
    (R : SelectionRule b k Q) (x : ℕ → Fin b) (n L : ℕ)
    (side : ℕ → List (Fin b) → Fin b → Fin k → Fin b)
    (hside : ∀ u < L, ∀ i,
      side u (prefixList (fun j => x (n+j)) u) (x (n+u)) i =
        x ((R.run x (n+u)).2 i)) :
    let M := quotaObservedSelector R (R.run x n).1 side
    let y := fun j => x (n+j)
    let P := fun j => R.accepts (R.run x (n+j)).1 = true
    ∀ u ≤ L,
      M.run M.start (prefixList y u)=((R.run x (n+u)).1,prefixList y u) ∧
      M.select M.start (prefixList y u)=selectedWord y P u := by
  let M := quotaObservedSelector R (R.run x n).1 side
  let y := fun j => x (n+j)
  let P := fun j => R.accepts (R.run x (n+j)).1 = true
  change ∀ u ≤ L,
    M.run M.start (prefixList y u)=((R.run x (n+u)).1,prefixList y u) ∧
    M.select M.start (prefixList y u)=selectedWord y P u
  intro u
  induction u with
  | zero =>
      intro _
      constructor
      · change M.run M.start [] = ((R.run x n).1, [])
        rfl
      · simp [selectedWord]
  | succ u ih =>
      intro hu
      obtain ⟨hr,hs⟩ := ih (by omega)
      have hv : side u (prefixList y u) (y u)=
          (fun i => x ((R.run x (n+u)).2 i)) := by
        funext i
        exact hside u (by omega) i
      constructor
      · rw [AdaptiveMultiheadGambler.prefixList_snoc' y u,Selector.run_append,hr]
        change ((R.step (R.run x (n+u)).1
            (side (prefixList y u).length (prefixList y u) (y u),y u)).1,
            prefixList y u++[y u]) =
          ((R.run x (n+(u+1))).1,prefixList y u++[y u])
        rw [prefix_length, hv, show n + (u + 1) = n + u + 1 by omega]
        rfl
      · rw [AdaptiveMultiheadGambler.prefixList_snoc' y u,Selector.select_append,
          hs,hr,selectedWord_succ]
        apply congrArg (fun v : List (Fin b) => selectedWord y P u ++ v)
        by_cases hp : P u
        · rw [if_pos hp]
          have hk : M.keep ((R.run x (n+u)).1, prefixList y u) = true := hp
          simp only [Selector.select, hk, ↓reduceIte]
        · rw [if_neg hp]
          have hk : ¬ M.keep ((R.run x (n+u)).1, prefixList y u) = true := hp
          simp only [Selector.select, if_neg hk]

/-- When the actual interval already has the prescribed quota,
normalization retains the actual output-rank block. -/
theorem quotaObservedTuple_realization {b k : ℕ} {Q : Type}
    (R : SelectionRule b k Q) (x : ℕ → Fin b) (n L K : ℕ) (hk : K ≤ L)
    (side : ℕ → List (Fin b) → Fin b → Fin k → Fin b)
    (hside : ∀ u < L, ∀ i,
      side u (prefixList (fun j => x (n+j)) u) (x (n+u)) i =
        x ((R.run x (n+u)).2 i))
    (hcount : retained (fun j => R.accepts (R.run x j).1 = true) (n+L) =
      retained (fun j => R.accepts (R.run x j).1 = true) n+K) :
    let M := quotaObservedSelector R (R.run x n).1 side
    let P := fun j => R.accepts (R.run x j).1 = true
    quotaBlockTuple M hk M.start (fun j => x (n+j.val)) =
      (fun j : Fin K => output x P (retained P n+j.val)) := by
  let M := quotaObservedSelector R (R.run x n).1 side
  let P := fun j => R.accepts (R.run x j).1 = true
  change quotaBlockTuple M hk M.start (fun j => x (n+j.val)) =
    (fun j : Fin K => output x P (retained P n+j.val))
  have H := (quotaObservedSelector_realization R x n L side hside L le_rfl).2
  change M.select M.start (prefixList (fun j => x (n+j)) L) =
    selectedWord (fun j => x (n+j)) (fun j => P (n+j)) L at H
  rw [selectedWord_interval_rank x P n L K hcount] at H
  have Hlen : (M.select M.start (List.ofFn (fun j : Fin L => x (n+j.val)))).length=K := by
    change (M.select M.start (prefixList (fun j => x (n+j)) L)).length=K
    rw [H,prefix_length]
  apply List.ofFn_injective
  rw [quotaBlockTuple_word M hk M.start,
    quotaBlockSelect_agrees M K M.start _ Hlen]
  exact H

end
end Agafonov.Algthermo

#print axioms Agafonov.Algthermo.quotaObservedSelector_realization
#print axioms Agafonov.Algthermo.quotaObservedTuple_realization
