import Agafonov.Algthermo.ClockedLanguageSelection
import Mathlib.Tactic.FieldSimp

/-!
# Finite-window bank capital with an autonomous clock

A strictly positive rational reserve and finitely many nonnegative
virtual accounts define a legal pre-read wager. When their values
satisfy the finite-window update equation, the capital of the
resulting clocked gambler is exactly the ratio of bank potentials.

The update equation is an invariant for a finite window; it does not
assert an infinite-horizon finite-state representation of unbounded
virtual account values.
-/

namespace Agafonov.Algthermo

open Multihead
open scoped BigOperators

noncomputable section

/-- A constant reserve together with the current values of a finite
bank of virtual accounts. -/
def finiteWindowPotential {R : Type*} [Fintype R]
    (c : ℚ) (v : R → ℚ) : ℚ :=
  c + ∑ r : R, v r

/-- The reserve keeps the bank potential positive, including when
the virtual bank is empty. -/
theorem finiteWindowPotential_pos {R : Type*} [Fintype R]
    (c : ℚ) (v : R → ℚ)
    (hc : 0 < c) (hv : ∀ r, 0 ≤ v r) :
    0 < finiteWindowPotential c v := by
  unfold finiteWindowPotential
  exact add_pos_of_pos_of_nonneg hc
    (Finset.sum_nonneg (fun r _ => hv r))

/-- One pre-read wager transforms the bank potential into the
post-read potential whenever the virtual accounts obey their
multiplicative update equations. -/
theorem finiteWindowPotential_step
    {b k m : ℕ} {R : Type*} [Fintype R]
    (hb : 2 ≤ b) (c : ℚ)
    (v : Fin m → R → ℚ)
    (g : Fin m → R → Fin b → ℚ)
    (update : Fin m → (Fin k → Fin b) → Fin b → Fin m)
    (hc : 0 < c) (hv : ∀ s r, 0 ≤ v s r)
    (hupdate : ∀ s obs a r,
      v (update s obs a) r = v s r * g s r a)
    (s : Fin m) (obs : Fin k → Fin b) (a : Fin b) :
    finiteWindowPotential c (v s) *
      ((b : ℚ) * finiteWindowWager c (v s) (g s) a) =
        finiteWindowPotential c (v (update s obs a)) := by
  let V : ℚ := finiteWindowPotential c (v s)
  let W : ℚ := c + ∑ r : R, v s r * g s r a
  have hbq : (b : ℚ) ≠ 0 := by
    exact_mod_cast (show b ≠ 0 by omega)
  have hV : V ≠ 0 :=
    (finiteWindowPotential_pos c (v s) hc (hv s)).ne'
  have hden : (b : ℚ) * V ≠ 0 := mul_ne_zero hbq hV
  have hsum :
      (∑ r : R, v s r * g s r a) =
        ∑ r : R, v (update s obs a) r := by
    apply Finset.sum_congr rfl
    intro r _
    exact (hupdate s obs a r).symm
  calc
    finiteWindowPotential c (v s) *
        ((b : ℚ) * finiteWindowWager c (v s) (g s) a) =
      V * ((b : ℚ) * (W / ((b : ℚ) * V))) := rfl
    _ = W := by
      field_simp [hden]
    _ = finiteWindowPotential c (v (update s obs a)) := by
      dsimp [W, finiteWindowPotential]
      rw [hsum]

/-- Compile finite rational bank tables into the computational state
of a gambler without changing any positional-clock transition. -/
noncomputable def finiteWindowBankGambler
    {b t q k m : ℕ} {R : Type*} [Fintype R]
    (G : MultiheadGambler (Fin b) (Fin t) (Fin q) k)
    (initial : Fin m)
    (update : Fin m → (Fin k → Fin b) → Fin b → Fin m)
    (c : ℚ) (v : Fin m → R → ℚ)
    (g : Fin m → R → Fin b → ℚ)
    (hc : 0 < c) (hv : ∀ s r, 0 ≤ v s r)
    (hg : ∀ s r a, 0 ≤ g s r a)
    (hfair : ∀ s r, (∑ a : Fin b, g s r a) = (b : ℚ)) :
    MultiheadGambler (Fin b) (Fin t) (Fin m) k := by
  have hb : 2 ≤ b := by
    simpa only [Fintype.card_fin] using G.alphabet_card
  refine withAutonomousClock G initial update
    (fun s a => finiteWindowWager c (v s) (g s) a) ?_ ?_
  · intro s a
    exact (finiteWindowWager_pos hb c (v s) (g s)
      hc (hv s) (hg s) a).le
  · intro s
    exact finiteWindowWager_sum hb c (v s) (g s)
      hc (hv s) (hfair s)

/-- The compiled bank uses precisely the original positional states. -/
theorem finiteWindowBank_positionState
    {b t q k m : ℕ} {R : Type*} [Fintype R]
    (G : MultiheadGambler (Fin b) (Fin t) (Fin q) k)
    (initial : Fin m)
    (update : Fin m → (Fin k → Fin b) → Fin b → Fin m)
    (c : ℚ) (v : Fin m → R → ℚ)
    (g : Fin m → R → Fin b → ℚ)
    (hc : 0 < c) (hv : ∀ s r, 0 ≤ v s r)
    (hg : ∀ s r a, 0 ≤ g s r a)
    (hfair : ∀ s r, (∑ a : Fin b, g s r a) = (b : ℚ))
    (n : ℕ) :
    (finiteWindowBankGambler G initial update c v g
      hc hv hg hfair).positionState n = G.positionState n := by
  unfold finiteWindowBankGambler
  apply withAutonomousClock_positionState

/-- The compiled bank preserves every physical trailing-head address. -/
theorem finiteWindowBank_position
    {b t q k m : ℕ} {R : Type*} [Fintype R]
    (G : MultiheadGambler (Fin b) (Fin t) (Fin q) k)
    (initial : Fin m)
    (update : Fin m → (Fin k → Fin b) → Fin b → Fin m)
    (c : ℚ) (v : Fin m → R → ℚ)
    (g : Fin m → R → Fin b → ℚ)
    (hc : 0 < c) (hv : ∀ s r, 0 ≤ v s r)
    (hg : ∀ s r a, 0 ≤ g s r a)
    (hfair : ∀ s r, (∑ a : Fin b, g s r a) = (b : ℚ))
    (n : ℕ) (i : Fin k) :
    (finiteWindowBankGambler G initial update c v g
      hc hv hg hfair).position n i = G.position n i := by
  unfold finiteWindowBankGambler
  apply withAutonomousClock_position

/-- The real capital factor is the same bank-potential update as
the rational wager identity. -/
theorem finiteWindowBank_factor_step
    {b t q k m : ℕ} {R : Type*} [Fintype R]
    (G : MultiheadGambler (Fin b) (Fin t) (Fin q) k)
    (initial : Fin m)
    (update : Fin m → (Fin k → Fin b) → Fin b → Fin m)
    (c : ℚ) (v : Fin m → R → ℚ)
    (g : Fin m → R → Fin b → ℚ)
    (hc : 0 < c) (hv : ∀ s r, 0 ≤ v s r)
    (hg : ∀ s r a, 0 ≤ g s r a)
    (hfair : ∀ s r, (∑ a : Fin b, g s r a) = (b : ℚ))
    (hupdate : ∀ s obs a r,
      v (update s obs a) r = v s r * g s r a)
    (s : Fin m) (obs : Fin k → Fin b) (a : Fin b) :
    (finiteWindowPotential c (v s) : ℝ) *
      (finiteWindowBankGambler G initial update c v g
        hc hv hg hfair).factor s a =
      (finiteWindowPotential c (v (update s obs a)) : ℝ) := by
  have hb : 2 ≤ b := by
    simpa only [Fintype.card_fin] using G.alphabet_card
  have hrat :=
    finiteWindowPotential_step hb c v g update hc hv hupdate s obs a
  change (finiteWindowPotential c (v s) : ℝ) *
    ((Fintype.card (Fin b) : ℝ) *
      (finiteWindowWager c (v s) (g s) a : ℝ)) =
    (finiteWindowPotential c (v (update s obs a)) : ℝ)
  rw [Fintype.card_fin]
  exact_mod_cast hrat

/-- Throughout a virtual window, normalized capital times the
initial bank potential equals the current bank potential.
The wager uses the pre-read betting state at each step. -/
theorem finiteWindowBank_normalizedCapital
    {b t q k m : ℕ} {R : Type*} [Fintype R]
    (G : MultiheadGambler (Fin b) (Fin t) (Fin q) k)
    (initial : Fin m)
    (update : Fin m → (Fin k → Fin b) → Fin b → Fin m)
    (c : ℚ) (v : Fin m → R → ℚ)
    (g : Fin m → R → Fin b → ℚ)
    (hc : 0 < c) (hv : ∀ s r, 0 ≤ v s r)
    (hg : ∀ s r a, 0 ≤ g s r a)
    (hfair : ∀ s r, (∑ a : Fin b, g s r a) = (b : ℚ))
    (hupdate : ∀ s obs a r,
      v (update s obs a) r = v s r * g s r a)
    (x : ℕ → Fin b) (n : ℕ) :
    (finiteWindowBankGambler G initial update c v g
      hc hv hg hfair).normalizedCapital x n *
        (finiteWindowPotential c (v initial) : ℝ) =
      (finiteWindowPotential c
        (v ((finiteWindowBankGambler G initial update c v g
          hc hv hg hfair).betState x n)) : ℝ) := by
  let H : MultiheadGambler (Fin b) (Fin t) (Fin m) k :=
    finiteWindowBankGambler G initial update c v g hc hv hg hfair
  change H.normalizedCapital x n *
    (finiteWindowPotential c (v initial) : ℝ) =
      (finiteWindowPotential c (v (H.betState x n)) : ℝ)
  induction n with
  | zero =>
      change (1 : ℝ) * (finiteWindowPotential c (v initial) : ℝ) =
        (finiteWindowPotential c (v initial) : ℝ)
      ring
  | succ n ih =>
      let s : Fin m := H.betState x n
      let obs : Fin k → Fin b := fun i => x (H.position n i)
      have hfactor :
          (finiteWindowPotential c (v s) : ℝ) *
            H.factor s (x n) =
          (finiteWindowPotential c (v (update s obs (x n))) : ℝ) :=
        finiteWindowBank_factor_step G initial update c v g
          hc hv hg hfair hupdate s obs (x n)
      change (H.normalizedCapital x n * H.factor s (x n)) *
        (finiteWindowPotential c (v initial) : ℝ) =
        (finiteWindowPotential c (v (update s obs (x n))) : ℝ)
      calc
        _ = (H.normalizedCapital x n *
              (finiteWindowPotential c (v initial) : ℝ)) *
            H.factor s (x n) := by ring
        _ = (finiteWindowPotential c (v s) : ℝ) *
            H.factor s (x n) := by rw [ih]
        _ = (finiteWindowPotential c
              (v (update s obs (x n))) : ℝ) := hfactor

end

end Agafonov.Algthermo

#print axioms Agafonov.Algthermo.finiteWindowPotential_pos
#print axioms Agafonov.Algthermo.finiteWindowPotential_step
#print axioms Agafonov.Algthermo.finiteWindowBank_positionState
#print axioms Agafonov.Algthermo.finiteWindowBank_position
#print axioms Agafonov.Algthermo.finiteWindowBank_factor_step
#print axioms Agafonov.Algthermo.finiteWindowBank_normalizedCapital
