import Agafonov.Algthermo.ObservationSelection
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Tactic.Ring

/-!
# Finite accepted classes and autonomous-clock wagers

For the selection-based multi-head Kamae–Weiss theorem, the accepting
right residuals form the finite active betting set. A finite bank of
positive rational virtual accounts can be normalized into a fair
pre-read wager while the positional transition remains autonomous.

The finite-window capital-rate estimate is a separate analytic lemma.
-/

namespace Agafonov.Algthermo

open Multihead
open scoped BigOperators

noncomputable section

/-- The empty continuation tests whether a history is accepted. -/
theorem accepted_iff_empty_continuation {α : Type*}
    (L : Set (List α)) (u : List α) :
    u ∈ L ↔ ([] : List α) ∈ residual L u := by
  simp [residual]

/-- Extending a history acts by taking a second right residual. -/
theorem quotient_append {α : Type*}
    (L : Set (List α)) (u v : List α) :
    residual L (u ++ v) = residual (residual L u) v := by
  ext w
  simp [residual, List.append_assoc]

/-- An attained right residual is accepting exactly when the
corresponding observation history belongs to the language. -/
theorem accepted_quotient_iff {α : Type*}
    (L : Set (List α)) (u : List α) :
    residual L u ∈ residual L '' L ↔ u ∈ L := by
  constructor
  · rintro ⟨v, hv, heq⟩
    have hvnil : ([] : List α) ∈ residual L v :=
      (accepted_iff_empty_continuation L v).mp hv
    have hunil : ([] : List α) ∈ residual L u := by
      rw [← heq]
      exact hvnil
    exact (accepted_iff_empty_continuation L u).mpr hunil
  · intro hu
    exact ⟨u, hu, rfl⟩

/-- Enumerate the finitely many accepting residual classes as a finset. -/
noncomputable def acceptedQuotientFinset {α : Type*}
    (L : Set (List α)) (hL : FiniteAccepting L) :
    Finset (Set (List α)) := by
  classical
  exact hL.toFinset

/-- Finite accepting classes recognize acceptance at every history,
including the empty history. -/
theorem acceptedQuotientFinset_mem {α : Type*}
    (L : Set (List α)) (hL : FiniteAccepting L)
    (u : List α) :
    residual L u ∈ acceptedQuotientFinset L hL ↔ u ∈ L := by
  classical
  change residual L u ∈ hL.toFinset ↔ u ∈ L
  rw [Set.Finite.mem_toFinset]
  exact accepted_quotient_iff L u

/-- One observation step from each state in a finite bank. -/
private def advanceStates {Q A : Type*} [Fintype A]
    [DecidableEq Q] (step : Q → A → Q)
    (S : Finset Q) : Finset Q :=
  S.biUnion (fun q => (Finset.univ : Finset A).image (step q))

private theorem advanceStates_mem {Q A : Type*} [Fintype A]
    [DecidableEq Q] (step : Q → A → Q)
    (S : Finset Q) (q : Q) (a : A) (hq : q ∈ S) :
    step q a ∈ advanceStates step S := by
  classical
  apply Finset.mem_biUnion.mpr
  exact ⟨q, hq, Finset.mem_image.mpr ⟨a, Finset.mem_univ _, rfl⟩⟩

/-- States reached after exactly the prescribed number of observations. -/
private def statesAfter {Q A : Type*} [Fintype A]
    [DecidableEq Q] (step : Q → A → Q)
    (S : Finset Q) : ℕ → Finset Q
  | 0 => S
  | n + 1 => advanceStates step (statesAfter step S n)

/-- The state of any finite virtual run belongs to a finite
reachable-state bank. This is the finiteness step of Lemma A. -/
theorem statesAfter_contains {Q A : Type*} [Fintype A]
    [DecidableEq Q] (step : Q → A → Q)
    (S : Finset Q) (q : Q) (hq : q ∈ S) (w : List A) :
    w.foldl step q ∈ statesAfter step S w.length := by
  classical
  induction w using List.reverseRecOn with
  | nil =>
      simpa [statesAfter] using hq
  | append_singleton w a ih =>
      have hnext :
          step (w.foldl step q) a ∈ statesAfter step S (w.length + 1) := by
        change step (w.foldl step q) a ∈
          advanceStates step (statesAfter step S w.length)
        exact advanceStates_mem step _ _ a ih
      simpa [List.foldl_append] using hnext

/-- A fixed observation window has finitely many possible virtual states. -/
private def statesWithin {Q A : Type*} [Fintype A]
    [DecidableEq Q] (step : Q → A → Q)
    (S : Finset Q) (k : ℕ) : Finset Q :=
  (Finset.range (k + 1)).biUnion (statesAfter step S)

/-- All virtual runs of length at most k use the same finite bank. -/
theorem statesWithin_contains {Q A : Type*} [Fintype A]
    [DecidableEq Q] (step : Q → A → Q)
    (S : Finset Q) (q : Q) (hq : q ∈ S)
    (k : ℕ) (w : List A) (hw : w.length ≤ k) :
    w.foldl step q ∈ statesWithin step S k := by
  classical
  apply Finset.mem_biUnion.mpr
  exact ⟨w.length, Finset.mem_range.mpr (by omega),
    statesAfter_contains step S q hq w⟩

/-- The potential after observing a proposed letter is the sum of a
constant account and the capital of finitely many virtual accounts. -/
def finiteWindowWager {b : ℕ} {R : Type*} [Fintype R]
    (c : ℚ) (v : R → ℚ) (g : R → Fin b → ℚ)
    (a : Fin b) : ℚ :=
  (c + ∑ r : R, (v r * g r a)) /
    ((b : ℚ) * (c + ∑ r : R, v r))

/-- The sum of all proposed post-read potentials is the alphabet
size times the pre-read potential. -/
theorem finiteWindowPotential_fair {b : ℕ} {R : Type*} [Fintype R]
    (c : ℚ) (v : R → ℚ) (g : R → Fin b → ℚ)
    (hg : ∀ r, (∑ a : Fin b, g r a) = (b : ℚ)) :
    (∑ a : Fin b, (c + ∑ r : R, (v r * g r a))) =
      (b : ℚ) * (c + ∑ r : R, v r) := by
  classical
  calc
    _ = (∑ _a : Fin b, c) +
          ∑ a : Fin b, ∑ r : R, (v r * g r a) := by
            rw [Finset.sum_add_distrib]
    _ = (b : ℚ) * c + ∑ r : R, (v r * (b : ℚ)) := by
          rw [Finset.sum_comm]
          rw [Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul]
          congr 1
          apply Finset.sum_congr rfl
          intro r _
          rw [← Finset.mul_sum, hg r]
    _ = (b : ℚ) * (c + ∑ r : R, v r) := by
          rw [← Finset.sum_mul]
          ring

/-- The finite-bank mixture is a strictly positive rational wager
even if some individual virtual account has zero capital. -/
theorem finiteWindowWager_pos {b : ℕ} {R : Type*} [Fintype R]
    (hb : 2 ≤ b) (c : ℚ) (v : R → ℚ)
    (g : R → Fin b → ℚ)
    (hc : 0 < c) (hv : ∀ r, 0 ≤ v r)
    (hg : ∀ r a, 0 ≤ g r a) (a : Fin b) :
    0 < finiteWindowWager c v g a := by
  classical
  have hbpos : (0 : ℚ) < (b : ℚ) := by
    have hb0 : 0 < b := by omega
    exact_mod_cast hb0
  have hbefore : 0 < c + ∑ r : R, v r :=
    add_pos_of_pos_of_nonneg hc (Finset.sum_nonneg (fun r _ => hv r))
  have hafter : 0 < c + ∑ r : R, (v r * g r a) :=
    add_pos_of_pos_of_nonneg hc
      (Finset.sum_nonneg (fun r _ => mul_nonneg (hv r) (hg r a)))
  exact div_pos hafter (mul_pos hbpos hbefore)

/-- Normalizing the virtual accounts defines a probability distribution.
The wager is computed before the observed letter is used for updates. -/
theorem finiteWindowWager_sum {b : ℕ} {R : Type*} [Fintype R]
    (hb : 2 ≤ b) (c : ℚ) (v : R → ℚ)
    (g : R → Fin b → ℚ)
    (hc : 0 < c) (hv : ∀ r, 0 ≤ v r)
    (hg : ∀ r, (∑ a : Fin b, g r a) = (b : ℚ)) :
    (∑ a : Fin b, finiteWindowWager c v g a) = 1 := by
  classical
  have hbpos : (0 : ℚ) < (b : ℚ) := by
    have hb0 : 0 < b := by omega
    exact_mod_cast hb0
  have hbefore : 0 < c + ∑ r : R, v r :=
    add_pos_of_pos_of_nonneg hc (Finset.sum_nonneg (fun r _ => hv r))
  have hden : (b : ℚ) * (c + ∑ r : R, v r) ≠ 0 :=
    (mul_pos hbpos hbefore).ne'
  calc
    (∑ a : Fin b, finiteWindowWager c v g a) =
        (∑ a : Fin b, (c + ∑ r : R, (v r * g r a))) /
          ((b : ℚ) * (c + ∑ r : R, v r)) := by
            unfold finiteWindowWager
            simp_rw [div_eq_mul_inv]
            rw [Finset.sum_mul]
    _ = 1 := by
      rw [finiteWindowPotential_fair c v g hg]
      exact div_self hden

/-- Change the betting computation without modifying the autonomous
positional clock or the number of trailing heads. -/
def withAutonomousClock {b t q k m : ℕ}
    (G : MultiheadGambler (Fin b) (Fin t) (Fin q) k)
    (initial : Fin m)
    (update : Fin m → (Fin k → Fin b) → Fin b → Fin m)
    (wager : Fin m → Fin b → ℚ)
    (hw0 : ∀ s a, 0 ≤ wager s a)
    (hw1 : ∀ s, (∑ a : Fin b, wager s a) = 1) :
    MultiheadGambler (Fin b) (Fin t) (Fin m) k where
  alphabet_card := G.alphabet_card
  nextPosition := G.nextPosition
  move := G.move
  nextBet := update
  bet := wager
  bet_nonneg := hw0
  bet_sum := hw1
  startPosition := G.startPosition
  startBet := initial
  initialCapital := 1
  initialCapital_nonneg := zero_le_one

/-- Changing the computation never changes the autonomous clock state. -/
theorem withAutonomousClock_positionState {b t q k m : ℕ}
    (G : MultiheadGambler (Fin b) (Fin t) (Fin q) k)
    (initial : Fin m)
    (update : Fin m → (Fin k → Fin b) → Fin b → Fin m)
    (wager : Fin m → Fin b → ℚ)
    (hw0 : ∀ s a, 0 ≤ wager s a)
    (hw1 : ∀ s, (∑ a : Fin b, wager s a) = 1)
    (n : ℕ) :
    (withAutonomousClock G initial update wager hw0 hw1).positionState n =
      G.positionState n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      change G.nextPosition
          ((withAutonomousClock G initial update wager hw0 hw1).positionState n) =
        G.nextPosition (G.positionState n)
      rw [ih]

/-- Every physical trailing-head address is unchanged by replacing
the finite betting computation. -/
theorem withAutonomousClock_position {b t q k m : ℕ}
    (G : MultiheadGambler (Fin b) (Fin t) (Fin q) k)
    (initial : Fin m)
    (update : Fin m → (Fin k → Fin b) → Fin b → Fin m)
    (wager : Fin m → Fin b → ℚ)
    (hw0 : ∀ s a, 0 ≤ wager s a)
    (hw1 : ∀ s, (∑ a : Fin b, wager s a) = 1)
    (n : ℕ) (i : Fin k) :
    (withAutonomousClock G initial update wager hw0 hw1).position n i =
      G.position n i := by
  induction n with
  | zero => rfl
  | succ n ih =>
      change
        (withAutonomousClock G initial update wager hw0 hw1).position n i +
          (G.move
            ((withAutonomousClock G initial update wager hw0 hw1).positionState n)
            i).toNat =
        G.position n i + (G.move (G.positionState n) i).toNat
      rw [ih, withAutonomousClock_positionState]

end

end Agafonov.Algthermo

#print axioms Agafonov.Algthermo.accepted_iff_empty_continuation
#print axioms Agafonov.Algthermo.quotient_append
#print axioms Agafonov.Algthermo.accepted_quotient_iff
#print axioms Agafonov.Algthermo.acceptedQuotientFinset_mem
#print axioms Agafonov.Algthermo.statesAfter_contains
#print axioms Agafonov.Algthermo.statesWithin_contains
#print axioms Agafonov.Algthermo.finiteWindowPotential_fair
#print axioms Agafonov.Algthermo.finiteWindowWager_pos
#print axioms Agafonov.Algthermo.finiteWindowWager_sum
#print axioms Agafonov.Algthermo.withAutonomousClock_positionState
#print axioms Agafonov.Algthermo.withAutonomousClock_position
