import Agafonov.MultiheadGales
import Mathlib.Logic.Equiv.Defs
import Mathlib.Data.Fintype.BigOperators

/-!
# Alphabet transport for multi-head gamblers

Huang, Li, Lutz, and Lutz, Multi-Head Finite-State Dimension,
Theorem 5.1, item 6.1 of the K1973-21 Lean plan.

An alphabet equivalence transports every observed symbol back to the
original alphabet before the betting transition and wager are evaluated.
The positional dynamics and all stored start data remain unchanged.
-/

namespace Agafonov
namespace MultiheadGambler

open scoped BigOperators

variable {α β T Q : Type*} {k : ℕ}
variable [Fintype α] [Fintype β] [Fintype T] [Fintype Q]

/-- Transport a gambler across an alphabet equivalence, as in
Theorem 5.1, item 6.1. The new machine decodes each observed symbol
before applying the original betting transition or wager. -/
def reindexAlphabet (G : MultiheadGambler α T Q k) (e : α ≃ β) :
    MultiheadGambler β T Q k where
  alphabet_card := by
    rw [← Fintype.card_congr e]
    exact G.alphabet_card
  nextPosition := G.nextPosition
  nextBet q v a := G.nextBet q (e.symm ∘ v) (e.symm a)
  move := G.move
  bet q a := G.bet q (e.symm a)
  bet_nonneg := by
    intro q a
    exact G.bet_nonneg q (e.symm a)
  bet_sum := by
    intro q
    calc
      (∑ a : β, G.bet q (e.symm a)) =
          ∑ a : α, G.bet q a := by
        exact Fintype.sum_equiv e.symm
          (fun a : β => G.bet q (e.symm a))
          (fun a : α => G.bet q a)
          (fun _ => rfl)
      _ = 1 := G.bet_sum q
  startPosition := G.startPosition
  startBet := G.startBet
  initialCapital := G.initialCapital
  initialCapital_nonneg := G.initialCapital_nonneg

private theorem reindexAlphabet_positionState
    (G : MultiheadGambler α T Q k) (e : α ≃ β) (n : ℕ) :
    (G.reindexAlphabet e).positionState n = G.positionState n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      change G.nextPosition ((G.reindexAlphabet e).positionState n) =
        G.nextPosition (G.positionState n)
      rw [ih]

/-- Alphabet transport leaves every trailing-head position unchanged
(Theorem 5.1, item 6.1). -/
theorem reindexAlphabet_position (G : MultiheadGambler α T Q k)
    (e : α ≃ β) (n : ℕ) (i : Fin k) :
    (G.reindexAlphabet e).position n i = G.position n i := by
  induction n with
  | zero => rfl
  | succ n ih =>
      change (G.reindexAlphabet e).position n i +
          (G.move ((G.reindexAlphabet e).positionState n) i).toNat =
        G.position n i + (G.move (G.positionState n) i).toNat
      rw [ih, reindexAlphabet_positionState G e n]

/-- The betting state on an encoded stream is the original betting
state on the decoded stream (Theorem 5.1, item 6.1). -/
theorem reindexAlphabet_betState (G : MultiheadGambler α T Q k)
    (e : α ≃ β) (x : ℕ → α) (n : ℕ) :
    (G.reindexAlphabet e).betState (e ∘ x) n = G.betState x n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      change G.nextBet ((G.reindexAlphabet e).betState (e ∘ x) n)
        (fun i => e.symm (e (x ((G.reindexAlphabet e).position n i))))
        (e.symm (e (x n))) =
        G.nextBet (G.betState x n)
          (fun i => x (G.position n i)) (x n)
      rw [ih]
      have hobs :
          (fun i => e.symm (e (x ((G.reindexAlphabet e).position n i)))) =
            (fun i => x (G.position n i)) := by
        funext i
        rw [G.reindexAlphabet_position e n i]
        simp
      rw [hobs]
      simp

private theorem reindexAlphabet_factor
    (G : MultiheadGambler α T Q k) (e : α ≃ β)
    (q : Q) (a : α) :
    (G.reindexAlphabet e).factor q (e a) = G.factor q a := by
  change (Fintype.card β : ℝ) * (G.bet q (e.symm (e a)) : ℝ) =
    (Fintype.card α : ℝ) * (G.bet q a : ℝ)
  rw [← Fintype.card_congr e]
  simp

/-- Normalized stream capital is invariant under alphabet transport
(Theorem 5.1, item 6.1). -/
theorem reindexAlphabet_normalizedCapital (G : MultiheadGambler α T Q k)
    (e : α ≃ β) (x : ℕ → α) (n : ℕ) :
    (G.reindexAlphabet e).normalizedCapital (e ∘ x) n =
      G.normalizedCapital x n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      change (G.reindexAlphabet e).normalizedCapital (e ∘ x) n *
          (G.reindexAlphabet e).factor
            ((G.reindexAlphabet e).betState (e ∘ x) n) (e (x n)) =
        G.normalizedCapital x n *
          G.factor (G.betState x n) (x n)
      rw [ih, G.reindexAlphabet_betState e x n,
        reindexAlphabet_factor G e (G.betState x n) (x n)]

/-- Finite-word capital with arbitrary supplied initial capital is
preserved on corresponding prefixes (Theorem 5.1, item 6.1). -/
theorem reindexAlphabet_finiteCapital (G : MultiheadGambler α T Q k)
    (e : α ≃ β) (x : ℕ → α) (c0 : ℝ) (n : ℕ) :
    (G.reindexAlphabet e).finiteCapital c0 (prefixList (e ∘ x) n) =
      G.finiteCapital c0 (prefixList x n) := by
  change c0 * (G.reindexAlphabet e).finiteNormalizedCapital
      (prefixList (e ∘ x) n) =
    c0 * G.finiteNormalizedCapital (prefixList x n)
  rw [(G.reindexAlphabet e).finiteNormalizedCapital_prefix (e ∘ x) n,
    G.reindexAlphabet_normalizedCapital e x n,
    G.finiteNormalizedCapital_prefix x n]

/-- The explicit-capital gale agrees on corresponding prefixes after
alphabet transport (Theorem 5.1, item 6.1). -/
theorem reindexAlphabet_gale_prefix (G : MultiheadGambler α T Q k)
    (e : α ≃ β) (x : ℕ → α) (c0 s : ℝ) (n : ℕ) :
    (G.reindexAlphabet e).gale c0 s (prefixList (e ∘ x) n) =
      G.gale c0 s (prefixList x n) := by
  simp only [gale, prefix_length]
  rw [G.reindexAlphabet_finiteCapital e x c0 n,
    Fintype.card_congr e]

omit [Fintype β] in
/-- Reindexing along the composite of an equivalence and its inverse
does not change betting states or normalized capital
(Theorem 5.1, item 6.1). -/
theorem reindexAlphabet_symm_trans_identity
    (G : MultiheadGambler α T Q k) (e : β ≃ α)
    (x : ℕ → α) (n : ℕ) :
    (G.reindexAlphabet (e.symm.trans e)).betState x n =
        G.betState x n ∧
      (G.reindexAlphabet (e.symm.trans e)).normalizedCapital x n =
        G.normalizedCapital x n := by
  have hx : (e.symm.trans e) ∘ x = x := by
    funext t
    simp
  constructor
  · calc
      (G.reindexAlphabet (e.symm.trans e)).betState x n =
          (G.reindexAlphabet (e.symm.trans e)).betState
            ((e.symm.trans e) ∘ x) n := by
              exact congrArg
                (fun y : ℕ → α =>
                  (G.reindexAlphabet (e.symm.trans e)).betState y n)
                hx.symm
      _ = G.betState x n :=
        G.reindexAlphabet_betState (e.symm.trans e) x n
  · calc
      (G.reindexAlphabet (e.symm.trans e)).normalizedCapital x n =
          (G.reindexAlphabet (e.symm.trans e)).normalizedCapital
            ((e.symm.trans e) ∘ x) n := by
              exact congrArg
                (fun y : ℕ → α =>
                  (G.reindexAlphabet (e.symm.trans e)).normalizedCapital y n)
                hx.symm
      _ = G.normalizedCapital x n :=
        G.reindexAlphabet_normalizedCapital (e.symm.trans e) x n

end MultiheadGambler
end Agafonov

#print axioms Agafonov.MultiheadGambler.reindexAlphabet_position
#print axioms Agafonov.MultiheadGambler.reindexAlphabet_betState
#print axioms Agafonov.MultiheadGambler.reindexAlphabet_normalizedCapital
#print axioms Agafonov.MultiheadGambler.reindexAlphabet_finiteCapital
#print axioms Agafonov.MultiheadGambler.reindexAlphabet_gale_prefix
#print axioms Agafonov.MultiheadGambler.reindexAlphabet_symm_trans_identity
