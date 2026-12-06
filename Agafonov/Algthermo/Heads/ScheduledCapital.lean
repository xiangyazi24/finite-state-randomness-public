module
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Card
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Basic.Real.Basic
@[expose] public section

/-!
# Fair capital on scheduled fresh data cells

The three-head separation (§7.3) charges a wager only when the
leader's data root is fresh. At previously observed roots and
fixed flag cells the controller still updates, with factor one.
The order of fresh cells can be fixed from the pairing environment.
-/

namespace Agafonov.Algthermo.Heads

open scoped BigOperators

/-- Number of independent letters consumed by a schedule. -/
def freshScheduleCount : List Bool → ℕ
  | [] => 0
  | false::w => freshScheduleCount w
  | true::w => freshScheduleCount w+1

/-- Follow the controller through both kinds of cells. The fresh-cell
step consumes its next root, while an intervening step can depend
on the full state and receives no capital factor. -/
def freshScheduleCapital {Q : Type*}
    (step : ℕ → Q → Fin 2 → Q) (forced : ℕ → Q → Q) (factor : ℕ → Q → Fin 2 → ℝ) :
    (schedule : List Bool) → ℕ → Q → (Fin (freshScheduleCount schedule) → Fin 2) → ℝ
  | [], _, _, _ => 1
  | false::w, i, state, root =>
      freshScheduleCapital step forced factor w (i+1) (forced i state)
        (fun j => root ⟨j.val, j.isLt⟩)
  | true::w, i, state, root =>
      let bit := root ⟨0,by simp [freshScheduleCount]⟩
      factor i state bit *
        freshScheduleCapital step forced factor w (i+1) (step i state bit)
          (fun j => root ⟨j.val+1,by
            have h := j.isLt
            simp only [freshScheduleCount] at *
            omega⟩)

/-- The sum of the masked block capital equals the number of
assignments to fresh roots. The controller may depend arbitrarily
on all letters it has seen. -/
theorem freshScheduleCapital_sum {Q : Type*}
    (step : ℕ → Q → Fin 2 → Q) (forced : ℕ → Q → Q) (factor : ℕ → Q → Fin 2 → ℝ)
    (hfair : ∀ i state, ∑ b : Fin 2, factor i state b = 2)
    (schedule : List Bool) (i : ℕ) (state : Q) :
    (∑ root : Fin (freshScheduleCount schedule) → Fin 2,
      freshScheduleCapital step forced factor schedule i state root) =
        (2 : ℝ)^freshScheduleCount schedule := by
  classical
  induction schedule generalizing i state with
  | nil =>
    simp [freshScheduleCapital, freshScheduleCount]
    change Fintype.card (Fin 0 → Fin 2) = 1
    simp only [Fintype.card_fun, Fintype.card_fin, pow_zero]
  | cons b w ih =>
    cases b
    · change (∑ root : Fin (freshScheduleCount w) → Fin 2,
        freshScheduleCapital step forced factor w (i+1) (forced i state) root) = _
      exact ih (i+1) (forced i state)
    · let m := freshScheduleCount w
      let f (u : Fin (m+1) → Fin 2) :=
        factor i state (u 0) *
          freshScheduleCapital step forced factor w (i+1) (step i state (u 0)) (fun j => u j.succ)
      have he : (∑ root : Fin (freshScheduleCount (true::w)) → Fin 2,
          freshScheduleCapital step forced factor (true::w) i state root) = ∑ root, f root := by
        have hcard : freshScheduleCount (true::w) = m+1 := rfl
        let e := finCongr hcard
        exact Fintype.sum_equiv (Equiv.arrowCongr e (Equiv.refl _)) _ _ (by
          intro root
          simp only [f,Equiv.arrowCongr_apply,freshScheduleCapital]
          rfl)
      rw [he, ← (Fin.consEquiv (fun _ : Fin (m+1) => Fin 2)).sum_comp f,
        Fintype.sum_prod_type]
      simp only [Fin.consEquiv_apply,f,Fin.cons_zero,Fin.cons_succ,← Finset.mul_sum]
      change (∑ b : Fin 2, factor i state b * ∑ u : Fin (freshScheduleCount w) → Fin 2,
        freshScheduleCapital step forced factor w (i+1) (step i state b) u) = _
      simp_rw [ih]
      rw [← Finset.sum_mul,hfair,freshScheduleCount,pow_succ,mul_comm]

end Agafonov.Algthermo.Heads
