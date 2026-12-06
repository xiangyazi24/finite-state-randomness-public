module
public import Agafonov.Algthermo.MirrorSelectionMachine
public import Agafonov.Algthermo.StorageMassBounds
@[expose] public section

/-!
# Read scores for real-time storage machines

A finite run whose fair reads cost one bit and whose correct predictions
cost zero bits has the product score used in Theorem 7.6 of the
half-barrier paper.
-/

namespace Agafonov.Algthermo.StorageGibbs

open Algthermo.Storage
open Algthermo.Storage.ContextFreeSelection (readWord readWord_append realtime_snapshot_eq_readWord)

noncomputable section

/-- The wager that assigns its entire probability to the indicated bit. -/
def certainWager (a : Bit) : Wager where
  weight := fun b => if b = a then 1 else 0
  nonneg := by intro b; split_ifs <;> norm_num
  total := by classical simp

/-- A path of read moves and its cumulative integer bit cost. -/
inductive ReadScore {C : Type} (M : Control C) (bet : C → Wager) :
    C → Word → C → ℕ → Prop
  | nil (c : C) : ReadScore M bet c [] c 0
  | cons {c d e : C} {a : Bit} {v : Word} {k l : ℕ} :
      M.advance c (some a) = some d →
      ((bet c).weight a : ℝ) = (1/2 : ℝ)^k →
      ReadScore M bet d v e l → ReadScore M bet c (a :: v) e (k+l)

/-- The scores of adjacent finite paths add. -/
theorem ReadScore.append {C : Type} {M : Control C} {bet : C → Wager}
    {c d e : C} {u v : Word} {k l : ℕ}
    (hu : ReadScore M bet c u d k) (hv : ReadScore M bet d v e l) :
    ReadScore M bet c (u ++ v) e (k+l) := by
  induction hu with
  | nil => simpa using hv
  | cons hstep hw _ ih =>
      rw [List.cons_append, add_assoc]
      exact .cons hstep hw (ih hv)

private theorem readWord_some_of_take_score {C : Type} {M : Control C} {bet : C → Wager}
    {c d : C} {w : Word} {k : ℕ} (h : ReadScore M bet c w d k) :
    ∀ r : ℕ, ∃ d', readWord M c (w.take r) = some d' := by
  induction h with
  | nil c => exact fun r => ⟨c, by simp [readWord]⟩
  | cons hstep _ _ ih =>
      intro r
      cases r with
      | zero => exact ⟨_, rfl⟩
      | succ r =>
          obtain ⟨d', hd'⟩ := ih r
          exact ⟨d', by simpa only [List.take_succ_cons, readWord, hstep, Option.bind_some] using hd'⟩

private theorem score_causalMass {C : Type} {M : Control C} {bet : C → Wager}
    (hs : ∀ c, M.silent c = false) {c d : C} {w : Word} {k : ℕ}
    (h : ReadScore M bet c w d k) (head : Word)
    (hhead : readWord M M.initial head = some c) :
    causalWagerMass (storageHistoryWager M .early bet) head w = (1/2 : ℝ)^k := by
  induction h generalizing head with
  | nil => simp [causalWagerMass]
  | @cons c d e a v j k hstep hw hrest ih =>
      have hhead' : readWord M M.initial (head ++ [a]) = some d := by
        rw [readWord_append, hhead]
        simp [readWord, hstep]
      rw [causalWagerMass, storageHistoryWager, realtime_snapshot_eq_readWord M hs, hhead]
      simp only [Option.getD_some, hw, ih _ hhead', pow_add]

private theorem take_prefix_eq {x : Tape} {n r : ℕ} (hr : r ≤ n) :
    (prefixList x n).take r = prefixList x r := by
  apply List.ext_getElem
  · simp [prefixList, min_eq_left hr]
  · intro i hi hi'
    simp [prefixList]

/-- A complete scored path gives the corresponding prefix mass. -/
theorem mass_of_readScore {C : Type} {M : Control C} {bet : C → Wager}
    (hs : ∀ c, M.silent c = false) (x : Tape) (n : ℕ) {d : C} {k : ℕ}
    (h : ReadScore M bet M.initial (prefixList x n) d k) :
    mass M .early bet (prefixList x n) = (1/2 : ℝ)^k := by
  have hd : M.Defined .early (prefixList x n) := by
    intro r hr
    rw [prefix_length] at hr
    obtain ⟨d', hd'⟩ := readWord_some_of_take_score h r
    rw [take_prefix_eq hr] at hd'
    have hsnap := M.snapshot_window_eq .early x r n r le_rfl hr
    have he := realtime_snapshot_eq_readWord M hs (prefixList x r)
    rw [prefix_length] at he
    rw [← hsnap, he, hd']
    rfl
  rw [storageMass_eq_causal_of_defined M .early bet x n hd]
  exact score_causalMass hs h [] rfl

end

end Agafonov.Algthermo.StorageGibbs
