module
public import Agafonov.NonnegativeGambler
public import Agafonov.WeightedGambler
@[expose] public section

/-!
A source-presentation adapter, independent of any normality theorem.
Candidate compilation and endpoint audit passed in Slurm 6276; native Lake acceptance remains pending.
-/
namespace Agafonov
open scoped BigOperators Classical
noncomputable section

/-- Raw multiplier data. No row-fairness hypothesis is built into this presentation. -/
structure MultiplierPresentation (A : Type u) (Q : Type v) where
  step : Q → A → Q
  start : Q
  factor : Q → A → ℝ
  factor_nonneg : ∀ q a, 0 ≤ factor q a

namespace MultiplierPresentation
variable {A : Type u} {Q : Type v}

def run (M : MultiplierPresentation A Q) (q : Q) (w : List A) : Q :=
  List.foldl M.step q w

/-- Unit-initialized capital, with the factor chosen before the symbol is read. -/
def capital (M : MultiplierPresentation A Q) (q : Q) : List A → ℝ
  | [] => 1
  | a :: w => M.factor q a * M.capital (M.step q a) w

theorem capital_nonneg (M : MultiplierPresentation A Q) (q : Q) (w : List A) :
    0 ≤ M.capital q w := by
  induction w generalizing q with
  | nil => exact zero_le_one
  | cons a w ih => exact mul_nonneg (M.factor_nonneg q a) (ih _)

theorem capital_append (M : MultiplierPresentation A Q) (q : Q) (u w : List A) :
    M.capital q (u ++ w) = M.capital q u * M.capital (M.run q u) w := by
  induction u generalizing q with
  | nil => simp [capital, run]
  | cons a u ih => simp [capital, run, ih, mul_assoc]

theorem run_append_singleton (M : MultiplierPresentation A Q) (q : Q)
    (u : List A) (a : A) :
    M.run q (u ++ [a]) = M.step (M.run q u) a := by
  simp [run, List.foldl_append]

/-- A state is visible to unit capital if some finite history reaches it with positive capital. -/
def Live (M : MultiplierPresentation A Q) (q : Q) : Prop :=
  ∃ w : List A, M.run M.start w = q ∧ 0 < M.capital M.start w

theorem capital_eq_zero_of_not_live (M : MultiplierPresentation A Q) (w : List A)
    (h : ¬ M.Live (M.run M.start w)) : M.capital M.start w = 0 := by
  apply le_antisymm _ (M.capital_nonneg _ _)
  exact le_of_not_gt (fun hp => h ⟨w, rfl, hp⟩)

/-- Only invisible rows change. The transition graph and the start state are identical. -/
def normalized (M : MultiplierPresentation A Q) : MultiplierPresentation A Q where
  step := M.step
  start := M.start
  factor q a := if M.Live q then M.factor q a else 1
  factor_nonneg q a := by
    by_cases h : M.Live q
    · simpa only [ite_eq_left h] using M.factor_nonneg q a
    · simp only [ite_eq_right h, zero_le_one]

theorem normalized_run (M : MultiplierPresentation A Q) (q : Q) (w : List A) :
    M.normalized.run q w = M.run q w := rfl

theorem capital_mul_normalized_factor (M : MultiplierPresentation A Q)
    (u : List A) (a : A) :
    M.capital M.start u * M.normalized.factor (M.run M.start u) a =
      M.capital M.start (u ++ [a]) := by
  rw [M.capital_append]
  simp only [capital, mul_one]
  by_cases h : M.Live (M.run M.start u)
  · simp only [normalized, ite_eq_left h]
  · rw [M.capital_eq_zero_of_not_live u h]
    simp

/-- The prefix-weighted suffix identity avoids asserting equality from invisible states. -/
theorem capital_mul_normalized_suffix (M : MultiplierPresentation A Q)
    (u w : List A) :
    M.capital M.start u * M.normalized.capital (M.run M.start u) w =
      M.capital M.start (u ++ w) := by
  induction w generalizing u with
  | nil => simp [capital]
  | cons a w ih =>
      calc
        M.capital M.start u * M.normalized.capital (M.run M.start u) (a :: w) =
            (M.capital M.start u * M.normalized.factor (M.run M.start u) a) *
              M.normalized.capital (M.step (M.run M.start u) a) w := by
                change _ * (_ * _) = (_ * _) * _
                exact (mul_assoc _ _ _).symm
        _ = M.capital M.start (u ++ [a]) *
              M.normalized.capital (M.run M.start (u ++ [a])) w := by
                rw [M.capital_mul_normalized_factor, M.run_append_singleton]
        _ = M.capital M.start ((u ++ [a]) ++ w) := ih (u ++ [a])
        _ = M.capital M.start (u ++ (a :: w)) := by simp

theorem normalized_capital_start (M : MultiplierPresentation A Q) (w : List A) :
    M.normalized.capital M.normalized.start w = M.capital M.start w := by
  change M.normalized.capital M.start w = M.capital M.start w
  simpa only [capital, run, List.foldl_nil, one_mul, List.nil_append] using
    M.capital_mul_normalized_suffix [] w

section Uniform
variable [Fintype A]

/-- Fairness is required only of the actual start-capital function at every finite word. -/
def IsUniformMartingale (M : MultiplierPresentation A Q) : Prop :=
  ∀ w : List A, (∑ a, M.capital M.start (w ++ [a])) =
    (Fintype.card A : ℝ) * M.capital M.start w

theorem fair_of_live (M : MultiplierPresentation A Q) (hM : M.IsUniformMartingale)
    (q : Q) (hq : M.Live q) : ∑ a, M.factor q a = (Fintype.card A : ℝ) := by
  obtain ⟨w, hw, hp⟩ := hq
  have h := hM w
  simp only [capital_append, capital, mul_one, ← Finset.mul_sum, hw] at h
  apply mul_left_cancel₀ (ne_of_gt hp)
  exact h.trans (mul_comm _ _)

/-- The canonical uniform all-state-fair gambler, without changing its states. -/
def toNonnegativeGambler (M : MultiplierPresentation A Q) (hM : M.IsUniformMartingale) :
    NonnegativeGambler A Q where
  step := M.step
  start := M.start
  factor := M.normalized.factor
  factor_nonneg := M.normalized.factor_nonneg
  fair q := by
    by_cases hq : M.Live q
    · simpa only [normalized, ite_eq_left hq] using M.fair_of_live hM q hq
    · simp [normalized, hq]

theorem toNonnegativeGambler_run (M : MultiplierPresentation A Q)
    (hM : M.IsUniformMartingale) (q : Q) (w : List A) :
    (M.toNonnegativeGambler hM).run q w = M.run q w := rfl

theorem toNonnegativeGambler_capital (M : MultiplierPresentation A Q)
    (hM : M.IsUniformMartingale) (q : Q) (w : List A) :
    (M.toNonnegativeGambler hM).capital q w = M.normalized.capital q w := by
  induction w generalizing q with
  | nil => rfl
  | cons a w ih =>
      change M.normalized.factor q a *
          (M.toNonnegativeGambler hM).capital (M.step q a) w =
        M.normalized.factor q a * M.normalized.capital (M.step q a) w
      rw [ih]

theorem toNonnegativeGambler_capital_start (M : MultiplierPresentation A Q)
    (hM : M.IsUniformMartingale) (w : List A) :
    (M.toNonnegativeGambler hM).capital (M.toNonnegativeGambler hM).start w =
      M.capital M.start w := by
  rw [M.toNonnegativeGambler_capital]
  exact M.normalized_capital_start w

end Uniform

section Weighted
variable {b : ℕ}

/-- This is a pointwise identity at every word, including words of probability zero. -/
def IsWeightedMartingale (M : MultiplierPresentation (Fin b) Q)
    (p : LetterDistribution b) : Prop :=
  ∀ w : List (Fin b), (∑ a, p.prob a * M.capital M.start (w ++ [a])) =
    M.capital M.start w

theorem weighted_fair_of_live (M : MultiplierPresentation (Fin b) Q)
    (p : LetterDistribution b) (hM : M.IsWeightedMartingale p)
    (q : Q) (hq : M.Live q) : ∑ a, p.prob a * M.factor q a = 1 := by
  obtain ⟨w, hw, hp⟩ := hq
  have h := hM w
  simp only [capital_append, capital, mul_one, hw] at h
  simp_rw [mul_left_comm (p.prob _) (M.capital M.start w), ← Finset.mul_sum] at h
  apply mul_left_cancel₀ (ne_of_gt hp)
  simpa only [mul_one] using h

/-- The weighted canonical target needs no full-support assumption for normalization. -/
def toWeightedGambler (M : MultiplierPresentation (Fin b) Q)
    (p : LetterDistribution b) (hM : M.IsWeightedMartingale p) : WeightedGambler p Q where
  step := M.step
  start := M.start
  factor := M.normalized.factor
  factor_nonneg := M.normalized.factor_nonneg
  fair q := by
    by_cases hq : M.Live q
    · simpa only [normalized, ite_eq_left hq] using M.weighted_fair_of_live p hM q hq
    · simpa [normalized, hq] using p.sum_eq_one

theorem toWeightedGambler_run (M : MultiplierPresentation (Fin b) Q)
    (p : LetterDistribution b) (hM : M.IsWeightedMartingale p)
    (q : Q) (w : List (Fin b)) :
    (M.toWeightedGambler p hM).run q w = M.run q w := by
  induction w generalizing q with
  | nil => rfl
  | cons a w ih => exact ih (M.step q a)

theorem toWeightedGambler_capital (M : MultiplierPresentation (Fin b) Q)
    (p : LetterDistribution b) (hM : M.IsWeightedMartingale p)
    (q : Q) (w : List (Fin b)) :
    (M.toWeightedGambler p hM).capital q w = M.normalized.capital q w := by
  induction w generalizing q with
  | nil => rfl
  | cons a w ih =>
      change M.normalized.factor q a *
          (M.toWeightedGambler p hM).capital (M.step q a) w =
        M.normalized.factor q a * M.normalized.capital (M.step q a) w
      rw [ih]

theorem toWeightedGambler_capital_start (M : MultiplierPresentation (Fin b) Q)
    (p : LetterDistribution b) (hM : M.IsWeightedMartingale p) (w : List (Fin b)) :
    (M.toWeightedGambler p hM).capital (M.toWeightedGambler p hM).start w =
      M.capital M.start w := by
  rw [M.toWeightedGambler_capital]
  exact M.normalized_capital_start w

end Weighted
end MultiplierPresentation
end
end Agafonov
