module
public import Agafonov.Algthermo.Heads.SelectorCycleLag
public import Agafonov.Algthermo.Heads.SelectorCopyFootprintRanges
@[expose] public section

/-!
# Source, middle and target roots in one selector phase

The finite noncontact replay of *Selection-based multi-head
Kamae–Weiss* (§3.9.2) splits selected pair ranks into three zones.
The source exposes the even roots that the target copies. The
middle's odd roots all precede that source zone.
-/

namespace Agafonov.Algthermo.Heads

open Algthermo

/-- The observed even roots of the source zone. -/
def selectorZoneSourceRoot (R lag L : ℕ) (i : Fin L) : SelectorCopyRoots :=
  Sum.inl (Sum.inl (R-lag+i.val))

/-- The observed vector queries distinct roots. -/
theorem selectorZoneSourceRoot_injective (R lag L : ℕ) :
    Function.Injective (selectorZoneSourceRoot R lag L) := by
  intro i j h
  exact Fin.ext (Nat.add_left_cancel (Sum.inl.inj (Sum.inl.inj h)))

/-- The observed vector is unread at the source-zone entrance. -/
theorem selectorZoneSourceRoot_unread {q : ℕ} (S : Selector (Fin 2) (Fin q))
    (s : Fin q) (g : ℕ → ℕ) (w : List (Fin 2)) (R lag L : ℕ)
    (h : (S.select s w).length = 2*(R-lag)) (i : Fin L) :
    selectorZoneSourceRoot R lag L i ∉ selectorCopyQueries S s g w :=
  selectorCopyQueries_even_fresh S s g w (R-lag) _ h (Nat.le_add_right _ _)

/-- At odd ranks strictly before the target, every copy of the middle
zone uses a root already read before the source entrance. -/
theorem selectorZone_middle_odd_mem {q : ℕ} (S : Selector (Fin 2) (Fin q))
    (s : Fin q) (g : ℕ → ℕ) (w : List (Fin 2)) (a R L i : ℕ)
    (hlag : L < g a) (hspace : a+2*g a < R)
    (hflat : ∀ j, a ≤ j → j ≤ R+L → g j = g a)
    (hcount : (S.select s w).length = 2*(R-g a))
    (hlo : R-g a+L ≤ i) (hhi : i < R) :
    Sum.inl (rankCopyRoot g (2*i+1)) ∈ selectorCopyQueries S s g w := by
  rw [rankCopyRoot_plateau g a i (by omega) (fun j hj hji => hflat j hj (by omega))]
  apply selectorCopyQueries_even_mem
  omega

/-- Every even root in the middle's fresh vector is unread at any
source exit with the prescribed selected count. -/
theorem selectorZone_middle_even_unread {q : ℕ} (S : Selector (Fin 2) (Fin q))
    (s : Fin q) (g : ℕ → ℕ) (w : List (Fin 2)) (R lag L : ℕ)
    (hcount : (S.select s w).length = 2*(R-lag+L)) (i : ℕ)
    (hi : R-lag+L ≤ i) :
    Sum.inl (Sum.inl i) ∉ selectorCopyQueries S s g w :=
  selectorCopyQueries_even_fresh S s g w _ _ hcount hi

/-- The odd target ranks read the observed source vector in order. -/
theorem selectorZone_target_odd_eq (g : ℕ → ℕ) (a R L : ℕ)
    (hspace : a+g a < R) (hflat : ∀ j, a ≤ j → j ≤ R+L → g j = g a)
    (i : Fin L) :
    Sum.inl (rankCopyRoot g (2*(R+i.val)+1)) = selectorZoneSourceRoot R (g a) L i := by
  have hi := i.isLt
  rw [rankCopyRoot_plateau g a (R+i.val) (by omega) (fun j hj hji => hflat j hj (by omega))]
  unfold selectorZoneSourceRoot
  congr 2
  omega

end Agafonov.Algthermo.Heads
