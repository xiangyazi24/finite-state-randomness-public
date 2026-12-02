import Agafonov.Algthermo.CounterBlockKernel
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.NormNum

/-!
# Causal probability bounds for storage machines

A wager at a consumed history can be completed by the initial
wager if the history has no snapshot. The completed probability
tree is normalized. On a defined word it agrees with the actual
storage mass, and on an undefined word it dominates that mass.
-/

namespace Agafonov.Algthermo.Storage

open scoped BigOperators Classical

noncomputable section

/-- A total causal wager, using the initial configuration only when
the requested snapshot is undefined. -/
def storageHistoryWager {C : Type} (M : Control C) (τ : Timing)
    (bet : C → Wager) (w : Word) : Wager :=
  bet ((M.snapshot τ w w.length).getD M.initial)

/-- On a defined tape window, the completed causal probability tree
has exactly the original mass. -/
theorem storageMass_eq_causal_of_defined {C : Type}
    (M : Control C) (τ : Timing) (bet : C → Wager)
    (x : Tape) (n : ℕ) (hd : M.Defined τ (prefixList x n)) :
    mass M τ bet (prefixList x n) =
      causalWagerMass (storageHistoryWager M τ bet) [] (prefixList x n) := by
  rw [causalWagerMass_prefix]
  unfold mass
  rw [if_pos hd]
  calc
    _ = ∏ r : Fin (prefixList x n).length,
        ((storageHistoryWager M τ bet (prefixList x r.val)).weight
          (x r.val) : ℝ) := by
      apply Finset.prod_congr rfl
      intro r _
      have hr : r.val ≤ n := r.isLt.le.trans (le_of_eq (prefix_length x n))
      have hsame := Control.snapshot_window_eq M τ x r.val n r.val le_rfl hr
      have hB : storageHistoryWager M τ bet (prefixList x r.val) =
          bet ((M.snapshot τ (prefixList x n) r.val).getD M.initial) := by
        exact congrArg (fun o : Option C => bet (o.getD M.initial))
          ((congrArg (M.snapshot τ (prefixList x r.val))
            (prefix_length x r.val)).trans hsame)
      have ha : (prefixList x n).get r = x r.val := by simp [prefixList]
      rw [hB, ha]
      cases hs : M.snapshot τ (prefixList x n) r.val with
      | none =>
          have h := hd r.val r.isLt.le
          rw [hs] at h
          cases h
      | some c => rfl
    _ = _ := congrArg (fun l : ℕ => ∏ r : Fin l,
      ((storageHistoryWager M τ bet (prefixList x r.val)).weight
        (x r.val) : ℝ)) (prefix_length x n)

private theorem word_as_tape_window (w : Word) :
    prefixList (fun i => (w[i]?).getD 0) w.length = w := by
  apply List.ext_getElem
  · exact prefix_length _ _
  · intro i hi hj
    have H : w[i]? = some w[i] := List.getElem?_eq_getElem hj
    change (List.ofFn (fun j : Fin w.length => (w[j.val]?).getD 0))[i] = w[i]
    simp only [List.getElem_ofFn, H, Option.getD_some]

/-- A possibly undefined finite word has no more mass than the
completed normalized causal tree. -/
theorem storageMass_le_causal {C : Type}
    (M : Control C) (τ : Timing) (bet : C → Wager) (w : Word) :
    mass M τ bet w ≤ causalWagerMass (storageHistoryWager M τ bet) [] w := by
  by_cases hd : M.Defined τ w
  · let x : Tape := fun i => (w[i]?).getD 0
    have hw : prefixList x w.length = w := word_as_tape_window w
    have hx : M.Defined τ (prefixList x w.length) := by rw [hw]; exact hd
    have he := storageMass_eq_causal_of_defined M τ bet x w.length hx
    rw [hw] at he
    exact he.le
  · unfold mass
    rw [if_neg hd]
    exact causalWagerMass_nonneg _ _ _

/-- The actual mass of all binary words of any fixed length is
at most one, without requiring termination on every word. -/
theorem storageMass_level_le_one {C : Type}
    (M : Control C) (τ : Timing) (bet : C → Wager) (n : ℕ) :
    (∑ v : Fin n → Bit, mass M τ bet (List.ofFn v)) ≤ 1 := by
  calc
    _ ≤ ∑ v : Fin n → Bit,
        causalWagerMass (storageHistoryWager M τ bet) [] (List.ofFn v) :=
      Finset.sum_le_sum (fun v _ => storageMass_le_causal M τ bet (List.ofFn v))
    _ = 1 := causalWagerMass_sum (storageHistoryWager M τ bet) [] n

/-- Restricting a tape window cannot decrease its mass. The undefined
long-word case is included, even for unbounded silent computations. -/
theorem storageMass_tape_mono {C : Type}
    (M : Control C) (τ : Timing) (bet : C → Wager)
    (x : Tape) (a n : ℕ) (han : a ≤ n) :
    mass M τ bet (prefixList x n) ≤ mass M τ bet (prefixList x a) := by
  by_cases hd : M.Defined τ (prefixList x n)
  · have ha : M.Defined τ (prefixList x a) := by
      intro r hr
      have hra : r ≤ a := by simpa only [prefix_length] using hr
      rw [Control.snapshot_window_eq M τ x a n r hra (hra.trans han)]
      exact hd r (by rw [prefix_length]; exact hra.trans han)
    rw [storageMass_eq_causal_of_defined M τ bet x n hd,
      storageMass_eq_causal_of_defined M τ bet x a ha]
    simp only [causalWagerMass_prefix]
    let f : ℕ → ℝ := fun r =>
      ((storageHistoryWager M τ bet (prefixList x r)).weight (x r) : ℝ)
    change (∏ r : Fin n, f r.val) ≤ ∏ r : Fin a, f r.val
    rw [Fin.prod_univ_eq_prod_range f n, Fin.prod_univ_eq_prod_range f a]
    apply Finset.prod_le_prod_of_subset_of_le_one (Finset.range_mono han)
    · intro r _
      change (0 : ℝ) ≤
        ((storageHistoryWager M τ bet (prefixList x r)).weight (x r) : ℝ)
      exact Rat.cast_nonneg.mpr
        ((storageHistoryWager M τ bet (prefixList x r)).nonneg (x r))
    · intro r _ _
      change ((storageHistoryWager M τ bet (prefixList x r)).weight (x r) : ℝ) ≤ 1
      exact_mod_cast wager_weight_le_one
        (storageHistoryWager M τ bet (prefixList x r)) (x r)
  · have hz : mass M τ bet (prefixList x n) = 0 := by
      unfold mass
      rw [if_neg hd]
    rw [hz]
    exact (storage_mass_bounds M τ bet (prefixList x a)).1

/-- The pushdown word mass is nonincreasing along every tape. -/
theorem pushdownMass_tape_mono (G : PushdownGambler)
    (x : Tape) (a n : ℕ) (han : a ≤ n) :
    G.wordMass (prefixList x n) ≤ G.wordMass (prefixList x a) :=
  storageMass_tape_mono G.toPushdown.control G.timing
    (fun c => G.bet c.state c.top) x a n han

/-- Every finite prefix of a successful tape has strictly positive mass. -/
theorem pushdownSuccess_mass_pos (G : PushdownGambler)
    (x : Tape) (s : ℝ) (strong : Bool)
    (h : succeeds strong G.wordMass s x) (n : ℕ) :
    0 < G.wordMass (prefixList x n) := by
  obtain ⟨m, hm, hp⟩ := pushdown_success_positive_windows G x s strong h n
  exact hp.trans_le (pushdownMass_tape_mono G x n m hm)

end
end Agafonov.Algthermo.Storage

#print axioms Agafonov.Algthermo.Storage.storageMass_eq_causal_of_defined
#print axioms Agafonov.Algthermo.Storage.storageMass_le_causal
#print axioms Agafonov.Algthermo.Storage.storageMass_level_le_one
#print axioms Agafonov.Algthermo.Storage.storageMass_tape_mono
#print axioms Agafonov.Algthermo.Storage.pushdownMass_tape_mono
#print axioms Agafonov.Algthermo.Storage.pushdownSuccess_mass_pos
