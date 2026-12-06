module
public import Agafonov.RationalWeightedGambler
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Ring
@[expose] public section

/-!
# Finite-state wagers under periodic padding

Pulling a gambler back along fixed zero padding simulates the skipped
transitions but drops their wagers.  The resulting rational gambler
has at least the original probability mass on each padded word.

Corollary 4.4.
-/

namespace Agafonov.Algthermo.Pushdown

open Agafonov

open scoped BigOperators

noncomputable section

variable {α : LetterDistribution 2}

/-- Move to the next source-letter phase. -/
def sourcePaddingPhase {p : ℕ} (hp : 0 < p) (i : Fin p) : Fin p :=
  if h : i.val + 1 < p then ⟨i.val + 1, h⟩ else ⟨0, hp⟩

/-- Padding emitted just after the last retained phase. -/
def fillerAfter {p : ℕ} (skipped : ℕ) (i : Fin p) : List (Fin 2) :=
  if i.val + 1 < p then [] else List.replicate skipped 0

/-- Expansion of a source word entered at the indicated phase.
The padding after the final letter is included when it closes a block. -/
def padFromPhase {p : ℕ} (hp : 0 < p) (skipped : ℕ) (i : Fin p) :
    List (Fin 2) → List (Fin 2)
  | [] => []
  | a :: w => a :: (fillerAfter skipped i ++ padFromPhase hp skipped (sourcePaddingPhase hp i) w)

/-- Simulate padding transitions without making their bets. -/
def pullPadGambler {p : ℕ} (hp : 0 < p) (skipped : ℕ)
    {Q : Type} (F : WeightedGambler α Q) : WeightedGambler α (Q × Fin p) where
  step z a := (F.run (F.step z.1 a) (fillerAfter skipped z.2), sourcePaddingPhase hp z.2)
  start := (F.start, ⟨0, hp⟩)
  factor z a := F.factor z.1 a
  factor_nonneg z a := F.factor_nonneg z.1 a
  fair z := F.fair z.1

theorem pullPadGambler_rational {p : ℕ} (hp : 0 < p) (skipped : ℕ)
    {Q : Type} (F : WeightedGambler α Q) (h : F.RationalWagers) :
    (pullPadGambler hp skipped F).RationalWagers := fun z a => h z.1 a

def startedMass {Q : Type} (F : WeightedGambler α Q)
    (z : Q) (w : List (Fin 2)) : ℝ :=
  α.wordMass w * F.capital z w

private theorem startedMass_cons {Q : Type} (F : WeightedGambler α Q)
    (z : Q) (a : Fin 2) (w : List (Fin 2)) :
    startedMass F z (a :: w) = F.wager z a * startedMass F (F.step z a) w := by
  unfold startedMass WeightedGambler.wager
  rw [LetterDistribution.wordMass_cons, WeightedGambler.capital]
  ring

theorem startedMass_append {Q : Type} (F : WeightedGambler α Q)
    (z : Q) (u v : List (Fin 2)) :
    startedMass F z (u ++ v) = startedMass F z u * startedMass F (F.run z u) v := by
  unfold startedMass
  rw [LetterDistribution.wordMass_append, WeightedGambler.capital_append]
  ring

private theorem wager_nonneg_one {Q : Type} (F : WeightedGambler α Q)
    (z : Q) (a : Fin 2) : 0 ≤ F.wager z a ∧ F.wager z a ≤ 1 := by
  have hn (b : Fin 2) : 0 ≤ F.wager z b := mul_nonneg (α.nonneg b) (F.factor_nonneg z b)
  have h := F.fair z
  rw [Fin.sum_univ_two] at h
  change F.wager z 0 + F.wager z 1 = 1 at h
  refine ⟨hn a, ?_⟩
  fin_cases a
  · rw [← h]
    exact le_add_of_nonneg_right (hn 1)
  · rw [← h]
    exact le_add_of_nonneg_left (hn 0)

theorem startedMass_nonneg {Q : Type} (F : WeightedGambler α Q)
    (z : Q) (w : List (Fin 2)) : 0 ≤ startedMass F z w :=
  mul_nonneg (α.wordMass_nonneg w) (F.capital_nonneg z w)

theorem startedMass_le_one {Q : Type} (F : WeightedGambler α Q)
    (z : Q) (w : List (Fin 2)) : startedMass F z w ≤ 1 := by
  induction w generalizing z with
  | nil => simp [startedMass, LetterDistribution.wordMass_nil, WeightedGambler.capital]
  | cons a w ih =>
      rw [startedMass_cons]
      exact (mul_le_mul_of_nonneg_left (ih _) (wager_nonneg_one F z a).1).trans
        (by simpa only [mul_one] using (wager_nonneg_one F z a).2)

/-- On any correctly padded word, ignoring the deterministic padding
wagers can only increase the mass. -/
theorem pullPadGambler_mass_le {p : ℕ} (hp : 0 < p) (skipped : ℕ)
    {Q : Type} (F : WeightedGambler α Q) (w : List (Fin 2)) :
    startedMass F F.start (padFromPhase hp skipped ⟨0, hp⟩ w) ≤
      startedMass (pullPadGambler hp skipped F) (pullPadGambler hp skipped F).start w := by
  have H : ∀ (z : Q) (i : Fin p),
      startedMass F z (padFromPhase hp skipped i w) ≤
        startedMass (pullPadGambler hp skipped F) (z, i) w := by
    induction w with
    | nil =>
      intro z i
      rfl
    | cons a w ih =>
      intro z i
      rw [padFromPhase, startedMass_cons F z a, startedMass_append,
        startedMass_cons (pullPadGambler hp skipped F) (z, i) a]
      change F.wager z a * (startedMass F (F.step z a) (fillerAfter skipped i) *
          startedMass F (F.run (F.step z a) (fillerAfter skipped i))
            (padFromPhase hp skipped (sourcePaddingPhase hp i) w)) ≤
        F.wager z a * startedMass (pullPadGambler hp skipped F)
          (F.run (F.step z a) (fillerAfter skipped i), sourcePaddingPhase hp i) w
      apply mul_le_mul_of_nonneg_left _ (wager_nonneg_one F z a).1
      exact (mul_le_of_le_one_left (startedMass_nonneg F _ _)
        (startedMass_le_one F _ _)).trans (ih _ _)
  exact H F.start ⟨0, hp⟩

end

end Agafonov.Algthermo.Pushdown
