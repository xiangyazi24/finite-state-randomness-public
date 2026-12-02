import Agafonov.Algthermo.QuotaFiniteControl
import Agafonov.Algthermo.SelectorCycles

/-!
# Finite selection rules as observation-language drivers

The accepted observation language of a finite rule has finitely many
residuals. Its physical observation history is unchanged by attaching
uniform wagers to the rule, so the acceptance flag is preserved at
every pre-read time.
-/

namespace Agafonov.Algthermo

open Multihead
open scoped BigOperators

/-- Attach uniform rational wagers without changing the rule's transition
or any of its movement instructions. -/
def finiteSelectionDriver {b k q : ℕ} (hb : 2 ≤ b)
    (R : SelectionRule b k (Fin q)) :
    AdaptiveMultiheadGambler (Fin b) (Fin q) k where
  alphabet_card := by simpa only [Fintype.card_fin] using hb
  start := R.start
  step s v a := R.step s (v,a)
  bet _ a := (uniformAdaptive hb k).bet 0 a
  bet_nonneg _ a := (uniformAdaptive hb k).bet_nonneg 0 a
  bet_sum _ := (uniformAdaptive hb k).bet_sum 0

/-- The driver and rule have the same state and every physical position. -/
theorem finiteSelectionDriver_run {b k q : ℕ} (hb : 2 ≤ b)
    (R : SelectionRule b k (Fin q)) (x : ℕ → Fin b) (n : ℕ) :
    (finiteSelectionDriver hb R).run x n = R.run x n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      exact congrArg (fun st : Fin q × (Fin k → ℕ) =>
        let z := R.step st.1 (fun i => x (st.2 i),x n)
        (z.1,fun i => st.2 i + (z.2 i).toNat)) ih

/-- The language of virtual words accepted when started at a given state. -/
def finiteSelectionStateLanguage {b k q : ℕ}
    (R : SelectionRule b k (Fin q)) (s : Fin q) :
    Set (List (View b k)) :=
  {w | R.accepts (w.foldl (fun t v => (R.step t v).1) s) = true}

/-- The language recognized by the finite rule from its actual start. -/
def finiteSelectionLanguage {b k q : ℕ}
    (R : SelectionRule b k (Fin q)) : Set (List (View b k)) :=
  {w | R.accepts (R.virtualState w) = true}

/-- Each right residual is determined by the terminal virtual state. -/
theorem finiteSelectionLanguage_rightQuotient {b k q : ℕ}
    (R : SelectionRule b k (Fin q)) (w : List (View b k)) :
    residual (finiteSelectionLanguage R) w =
      finiteSelectionStateLanguage R (R.virtualState w) := by
  ext v
  change R.accepts (R.virtualState (w ++ v)) = true ↔
    R.accepts (v.foldl (fun t a => (R.step t a).1)
      (R.virtualState w)) = true
  simp only [SelectionRule.virtualState,List.foldl_append]

/-- In particular the accepting residuals form a finite set. -/
theorem finiteSelectionLanguage_finiteAccepting {b k q : ℕ}
    (R : SelectionRule b k (Fin q)) :
    FiniteAccepting (finiteSelectionLanguage R) := by
  unfold FiniteAccepting
  apply ((Set.finite_univ : (Set.univ : Set (Fin q)).Finite).image
    (finiteSelectionStateLanguage R)).subset
  rintro _ ⟨w,_,rfl⟩
  exact ⟨R.virtualState w,Set.mem_univ _,(finiteSelectionLanguage_rightQuotient R w).symm⟩

/-- Attaching the fair wagers leaves the physical observation history
unchanged at all times. -/
theorem finiteSelectionDriver_history {b k q : ℕ} (hb : 2 ≤ b)
    (R : SelectionRule b k (Fin q)) (x : ℕ → Fin b) (n : ℕ) :
    history (finiteSelectionDriver hb R) x n =
      prefixList (selectionObservation R x) n := by
  unfold history
  apply congrArg (fun f : ℕ → View b k => prefixList f n)
  funext t
  change ((fun i => x (((finiteSelectionDriver hb R).run x t).2 i)),x t) =
    ((fun i => x ((R.run x t).2 i)),x t)
  rw [finiteSelectionDriver_run hb R x t]

/-- The terminal virtual state of the driver's history is the original
physical selection state. -/
theorem finiteSelectionDriver_history_state {b k q : ℕ} (hb : 2 ≤ b)
    (R : SelectionRule b k (Fin q)) (x : ℕ → Fin b) (n : ℕ) :
    R.virtualState (history (finiteSelectionDriver hb R) x n) =
      (R.run x n).1 := by
  rw [finiteSelectionDriver_history hb R x n]
  exact selectionVirtual_run R x n

/-- The language flag and the binary two-head selection flag are identical,
so they also define the same density, discrepancy and selected output. -/
theorem finiteSelectionDriver_flag {q : ℕ}
    (R : SelectionRule 2 1 (Fin q)) (x : ℕ → Fin 2) :
    (fun n => history (finiteSelectionDriver (b:=2) (by omega) R) x n ∈
      finiteSelectionLanguage R) = adaptiveFlag R x := by
  funext n
  apply propext
  change R.accepts (R.virtualState
      (history (finiteSelectionDriver (b:=2) (by omega) R) x n)) = true ↔
    R.accepts (R.run x n).1 = true
  rw [finiteSelectionDriver_history_state]

end Agafonov.Algthermo

#print axioms Agafonov.Algthermo.finiteSelectionDriver_run
#print axioms Agafonov.Algthermo.finiteSelectionLanguage_rightQuotient
#print axioms Agafonov.Algthermo.finiteSelectionLanguage_finiteAccepting
#print axioms Agafonov.Algthermo.finiteSelectionDriver_history
#print axioms Agafonov.Algthermo.finiteSelectionDriver_history_state
#print axioms Agafonov.Algthermo.finiteSelectionDriver_flag
