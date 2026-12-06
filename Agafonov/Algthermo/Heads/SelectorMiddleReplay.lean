module
public import Agafonov.Algthermo.Heads.SelectorCopyZones
public import Agafonov.Algthermo.Heads.SelectorCausalFootprint
@[expose] public section

/-!
# Replay of the middle zone without the observed source roots

In the selector-cycle noncontact estimate (§3.9.2), the fixed
source exit and target time determine how many selected and
discarded coordinates the middle has used. The entire middle
word is determined by the initial cylinder and its fresh vector.
-/

namespace Agafonov.Algthermo.Heads

open Algthermo Multihead

/-- Restarting the actual rank-copy word uses the source addresses
at its consumed selected and discarded offsets. -/
theorem selectorCopyWord_append_boundary {q : ℕ} (S : Selector (Fin 2) (Fin q))
    (s : Fin q) (g : ℕ → ℕ) (x : SelectorCopyRoots → Fin 2) (N m : ℕ) :
    let u := freshQueryWord (selectorCopyRoot S s g) x N
    let k := (S.select s u).length
    freshQueryWord (selectorCopyRoot S s g) x (N+m) =
      u++selectorCausalWord S (S.run s u)
        (fun i => x (.inl (rankCopyRoot g (k+i)))) (fun i => x (.inr (N-k+i))) m := by
  intro u k
  let a i := x (.inl (.inl i))
  let b i := x (.inl (.inr i))
  have hroot (i : ℕ) : rankCopyTape g a b i = x (.inl (rankCopyRoot g i)) := by
    rw [rankCopyTape_at_root]
    cases rankCopyRoot g i <;> rfl
  unfold k u
  rw [selectorCopyWord_eq_causal,selectorCopyWord_eq_causal,selectorCausalWord_append_boundary]
  simp_rw [← hroot]
  rfl

/-- The middle continuation agrees on the true word whenever its
new even and discarded roots match and the initial source prefix
has the same queried values. -/
theorem selectorMiddleWord_agrees {q : ℕ} (S : Selector (Fin 2) (Fin q))
    (s entry : Fin q) (g : ℕ → ℕ) (base : List (Fin 2))
    (a R L D m : ℕ) (hlag : L < g a) (hspace : a+2*g a < R)
    (hflat : ∀ j, a ≤ j → j ≤ R+L → g j = g a)
    (hbase : (S.select s base).length = 2*(R-g a))
    (x y : SelectorCopyRoots → Fin 2)
    (hB : ∀ i ∈ selectorCopyQueries S s g base, x i = y i)
    (hE : ∀ i < g a-L,
      x (.inl (.inl (R-g a+L+i))) = y (.inl (.inl (R-g a+L+i))))
    (hD : ∀ i < m-2*(g a-L), x (.inr (D+i)) = y (.inr (D+i))) :
    let start := R-g a+L
    let middle (z : SelectorCopyRoots → Fin 2) :=
      selectorCausalWord S entry
        (fun i => z (.inl (rankCopyRoot g (2*start+i)))) (fun i => z (.inr (D+i))) m
    (S.select entry (middle x)).length = 2*(g a-L) → middle x = middle y := by
  intro start middle hcount
  unfold middle
  apply selectorCausalWord_congr_of_counts
  · intro i hi
    change i < (S.select entry (middle x)).length at hi
    rw [hcount] at hi
    have hp : i/2 < g a-L := by omega
    by_cases h : i%2 = 0
    · have he : rankCopyRoot g (2*start+i) = .inl (start+i/2) := by
        rw [rankCopyRoot,ite_eq_left (by omega : (2*start+i)%2 = 0)]
        congr 1
        omega
      rw [he]
      exact hE _ hp
    · have he : 2*start+i = 2*(start+i/2)+1 := by omega
      rw [he]
      apply hB
      exact selectorZone_middle_odd_mem S s g base a R L (start+i/2) hlag hspace hflat hbase
        (Nat.le_add_right _ _) (by dsimp [start]; omega)
  · intro i hi
    change i < m-(S.select entry (middle x)).length at hi
    rw [hcount] at hi
    exact hD i hi

end Agafonov.Algthermo.Heads
