module
public import Agafonov.Algthermo.SelectorRankCopies
@[expose] public section

/-!
# Copy addresses between changes of the prescribed lag

The rank-copy source of *Selection-based multi-head Kamae–Weiss*
(§3.7.2) uses a lag that is constant in each phase. Once enough pairs
of the phase have passed, the running copy count has caught up with
the prescription. The source address then has an exact formula.
-/

namespace Agafonov.Algthermo.Heads

open Algthermo

/-- During a constant-lag interval, the copy count is the larger
of the inherited count and the value prescribed at the last pair. -/
theorem rankCopyCount_plateau (g : ℕ → ℕ) (a d : ℕ)
    (h : ∀ j < d, g (a+j) = g a) :
    rankCopyCount g (a+d) =
      if d = 0 then rankCopyCount g a
      else max (rankCopyCount g a) (a+d-g a) := by
  induction d with
  | zero => simp
  | succ d ih =>
    have hg := h d (Nat.lt_succ_self d)
    have hprev := ih (fun j hj => h j (hj.trans (Nat.lt_succ_self d)))
    rw [Nat.add_succ, rankCopyCount, hg, ite_eq_right (Nat.succ_ne_zero d), hprev]
    by_cases hd : d = 0
    · simp only [ite_eq_left hd, Nat.add_succ]
    · simp only [ite_eq_right hd, max_assoc, Nat.add_succ]
      rw [max_eq_right (by omega : a+d-g a ≤ (a+d).succ-g a)]

/-- At an interior odd rank sufficiently far from the start of a
constant-lag phase, the copy uses the prescribed even-rank letter. -/
theorem rankCopyTape_plateau (g : ℕ → ℕ) (E O : ℕ → Fin 2) (a i : ℕ)
    (hlate : a+g a < i) (hflat : ∀ j, a ≤ j → j ≤ i → g j = g a) :
    rankCopyTape g E O (2*i+1) = E (i-g a) := by
  have hcount (j : ℕ) (hlo : a+g a < j) (hhi : j ≤ i+1) :
      rankCopyCount g j = j-g a := by
    have hja : a+(j-a) = j := by omega
    have hpos : j-a ≠ 0 := by omega
    have hflat' (k : ℕ) (hk : k < j-a) : g (a+k) = g a :=
      hflat _ (by omega) (by omega)
    have hc := rankCopyCount_plateau g a (j-a) hflat'
    rw [hja, ite_eq_right hpos, max_eq_right ((rankCopyCount_le g a).trans (by omega))] at hc
    exact hc
  have ha := hcount i hlate (by omega)
  have hb := hcount (i+1) (by omega) le_rfl
  unfold rankCopyTape
  rw [ite_eq_right (by omega : (2*i+1)%2 ≠ 0), show (2*i+1)/2=i by omega, ha, hb,
    ite_eq_right (by omega : i+1-g a ≠ i-g a)]

end Agafonov.Algthermo.Heads
