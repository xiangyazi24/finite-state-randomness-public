module
public import Agafonov.Algthermo.Heads.RootReplayCapital
@[expose] public section
/-!
# Charging repeated data roots to the block capital

The adaptive three-head separation (§7) separates the two flag
columns from the data columns. Each data root skipped in the
fair replay can restore a factor of at most two in the original
data capital. Both products follow the same controller.
-/

namespace Agafonov.Algthermo.Heads

open Algthermo
open scoped Classical

noncomputable section

/-- A data wager is charged if the cell's root occurs in the old view
or at an earlier leader position of the same block. -/
def repeatedReplayCell {I : Type*} (address : ℕ → Option I) (old : Finset ℕ) (N n : ℕ) : Prop :=
  (address (N+n)).isSome ∧ ¬ freshReplayCell address old N n

/-- The data factor keeps every data wager and omits every flag wager. -/
def rootReplayDataFactor {I : Type*} {q k : ℕ} (G : AdaptiveMultiheadGambler (Fin 2) (Fin q) k)
    (address : ℕ → Option I) (v : List (Fin 2)) (s : Fin q) (p : Fin k → ℕ)
    (w : List (Fin 2)) (b : Fin 2) : ℝ :=
  if (address (v.length+w.length)).isSome then G.factor (blockTrace G v s p w).state b else 1

/-- The unmasked data capital is bounded by the fresh-root product
times two to the number of repeated data positions. -/
theorem rootReplayDataCapital_le {I : Type*} {q k : ℕ} (G : AdaptiveMultiheadGambler (Fin 2) (Fin q) k)
    (address : ℕ → Option I) (old : Finset ℕ) (v : List (Fin 2)) (s : Fin q) (p : Fin k → ℕ)
    (u w : List (Fin 2)) :
    causalWordMultiplier (rootReplayDataFactor G address v s p) u w ≤
      causalWordMultiplier (rootReplayFactor G address old v s p) u w *
        (2 : ℝ)^((Finset.range w.length).filter (fun i => repeatedReplayCell address old v.length (u.length+i))).card := by
  let f := rootReplayDataFactor G address v s p
  let g := rootReplayFactor G address old v s p
  let χ (n : ℕ) : ℕ := if repeatedReplayCell address old v.length n then 1 else 0
  have hg (z : List (Fin 2)) (b : Fin 2) : 0 ≤ g z b := by
    unfold g rootReplayFactor
    split
    · exact G.factor_nonneg _ _
    · norm_num
  have hstep (z : List (Fin 2)) (b : Fin 2) : f z b ≤ g z b * (2 : ℝ)^χ z.length := by
    by_cases h : freshReplayCell address old v.length z.length
    · have ha : (address (v.length+z.length)).isSome := by
        obtain ⟨a,ha,_⟩ := h
        simp [ha]
      simp [f,g,χ,rootReplayDataFactor,rootReplayFactor,repeatedReplayCell,h,ha]
    · by_cases ha : (address (v.length+z.length)).isSome
      · let a := (blockTrace G v s p z).state
        have H : G.factor a b ≤ 2 := by
          calc
            _ ≤ ∑ c : Fin 2, G.factor a c :=
              Finset.single_le_sum (fun c _ => G.factor_nonneg a c) (Finset.mem_univ b)
            _ = _ := by simpa only [Fintype.card_fin,Nat.cast_ofNat] using G.sum_factor a
        simpa only [f,g,χ,rootReplayDataFactor,rootReplayFactor,repeatedReplayCell,h,ha,a,
          not_false_eq_true,and_self,ite_true,ite_false,pow_one,one_mul] using H
      · simp [f,g,χ,rootReplayDataFactor,rootReplayFactor,repeatedReplayCell,h,ha]
  change causalWordMultiplier f u w ≤ causalWordMultiplier g u w * _
  induction w generalizing u with
  | nil => simp [causalWordMultiplier]
  | cons b w ih =>
    let R (z : List (Fin 2)) := ((Finset.range w.length).filter
      (fun i => repeatedReplayCell address old v.length (z.length+i))).card
    have hR : ((Finset.range (b::w).length).filter
        (fun i => repeatedReplayCell address old v.length (u.length+i))).card = χ u.length+R (u++[b]) := by
      simp only [List.length_cons,Finset.card_filter,Finset.sum_range_succ',List.length_append,
        Nat.add_zero,R,χ,Nat.add_assoc,Nat.add_comm 1]
      ac_rfl
    rw [hR,causalWordMultiplier,causalWordMultiplier,pow_add]
    calc
      _ ≤ f u b*(causalWordMultiplier g (u++[b]) w*(2 : ℝ)^R (u++[b])) := by
        apply mul_le_mul_of_nonneg_left (ih (u++[b]))
        unfold f rootReplayDataFactor
        split
        · exact G.factor_nonneg _ _
        · norm_num
      _ ≤ (g u b*(2 : ℝ)^χ u.length)*
          (causalWordMultiplier g (u++[b]) w*(2 : ℝ)^R (u++[b])) := by
        exact mul_le_mul_of_nonneg_right (hstep u b)
          (mul_nonneg (causalWordMultiplier_nonneg g hg _ _) (by positivity))
      _ = _ := by ring

end
end Agafonov.Algthermo.Heads
