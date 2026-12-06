module
public import Agafonov.AdaptiveMultihead
public import Agafonov.Algthermo.Heads.RejoiningWordWeights
public import Agafonov.Algthermo.Heads.CausalHitMoments
public import Mathlib.Analysis.SpecialFunctions.Exp
@[expose] public section

/-!
# A positive supply of rejoining branch choices

For the erased chain of the restricted blind separator (§2.3),
each finite word block is active at exactly two input words in its
starting state. A finite causal count therefore has an exponentially
small lower tail at a linear cutoff.
-/

namespace Agafonov.Algthermo.Heads

open Multihead
open scoped BigOperators Classical

/-- A row tests the two marker words at the state reached after the
previous word blocks. -/
def rejoiningHit {W Q : Type*} [DecidableEq W] (step : Q → W → Q) (u v : Q → W)
    (s : Q) (past : List W) (w : W) : Bool :=
  let q := past.foldl step s
  decide (w = u q ∨ w = v q)

private theorem causalHitCount_snoc {W : Type*} (hit : List W → W → Bool) (u w : List W) (a : W) :
    causalHitCount hit u (w++[a]) = causalHitCount hit u w + (hit (u++w) a).toNat := by
  induction w generalizing u with
  | nil => simp [causalHitCount]
  | cons b w ih => simp only [List.cons_append,causalHitCount,ih,List.append_assoc,List.nil_append,Nat.add_assoc]

/-- The finite causal hit count is exactly the number of active
coordinates in the original block vector. -/
theorem rejoiningHit_card {W Q : Type*} [DecidableEq W]
    (step : Q → W → Q) (u v : Q → W) (s : Q) (w : ℕ → W) (n : ℕ) :
    causalHitCount (rejoiningHit step u v s) [] (prefixList w n) =
      ((Finset.range n).filter (fun i =>
        w i = u (rejoiningBaseState step s w i) ∨ w i = v (rejoiningBaseState step s w i))).card := by
  have hstate (i : ℕ) : (prefixList w i).foldl step s = rejoiningBaseState step s w i := by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [AdaptiveMultiheadGambler.prefixList_snoc',List.foldl_append,ih]
      rfl
  induction n with
  | zero => simp [causalHitCount]
  | succ n ih =>
    rw [AdaptiveMultiheadGambler.prefixList_snoc',causalHitCount_snoc,List.nil_append,ih]
    simp only [Finset.card_filter,Finset.sum_range_succ,rejoiningHit,hstate]
    split <;> simp_all

private theorem rejoiningHit_rowCard {W Q : Type*} [Fintype W] [DecidableEq W]
    (step : Q → W → Q) (u v : Q → W) (hne : ∀ q, u q ≠ v q) (s : Q) (past : List W) :
    ((Finset.univ : Finset W).filter (fun a => rejoiningHit step u v s past a = true)).card = 2 := by
  let q := past.foldl step s
  have he : (Finset.univ.filter (fun a => rejoiningHit step u v s past a = true)) =
      ({u q,v q} : Finset W) := by
    ext a
    simp [rejoiningHit,q]
  simp [he,hne q]

/-- The probability of fewer than the cutoff number of active words
is exponentially small for cutoffs below half the inverse-cardinality
rate. The estimate remains valid at the empty horizon. -/
theorem rejoiningHit_lower_tail {W Q : Type*} [Fintype W] [DecidableEq W]
    (step : Q → W → Q) (u v : Q → W) (hne : ∀ q, u q ≠ v q) (s : Q) (n : ℕ) :
    let c := Fintype.card W
    let K := n/(2*c)
    (((Finset.univ : Finset (Fin n → W)).filter (fun w =>
      causalHitCount (rejoiningHit step u v s) [] (List.ofFn w) < K)).card : ℝ)/(c : ℝ)^n ≤
      Real.exp (-(n : ℝ)/(2*(c : ℝ))) := by
  intro c K
  let : Nonempty W := ⟨u s⟩
  have hc : 0 < (c : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hc₁ : 1 ≤ (c : ℝ) := by exact_mod_cast (show 1 ≤ c from Fintype.card_pos)
  have hrow (past : List W) : (2/(c : ℝ))*c ≤
      (((Finset.univ : Finset W).filter (fun a => rejoiningHit step u v s past a = true)).card : ℝ) := by
    rw [rejoiningHit_rowCard step u v hne s past,Nat.cast_two,div_mul_cancel₀ _ hc.ne']
  have H := causalHitCount_lower_tail (rejoiningHit step u v s) (2/(c : ℝ)) hrow n K []
  have hle : (K : ℝ) ≤ (n : ℝ)/(2*(c : ℝ)) := by
    apply (le_div_iff₀ (by positivity)).2
    have h := Nat.div_mul_le_self n (2*c)
    exact_mod_cast h
  refine (div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card ?_)) (by positivity)).trans
    (H.trans ?_)
  · intro w hw
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hw).2.le⟩
  · rw [show (2/(c : ℝ))/2 = 1/(c : ℝ) by ring,div_eq_mul_inv,← inv_pow,
      show ((1/2 : ℝ)⁻¹) = 2 by norm_num]
    have hpow : (1-1/(c : ℝ))^n ≤ Real.exp (-(n : ℝ)/(c : ℝ)) := by
      have hbase : 0 ≤ 1-1/(c : ℝ) := by
        apply sub_nonneg.mpr
        exact (div_le_one hc).2 hc₁
      have hex := Real.add_one_le_exp (-1/(c : ℝ))
      have H := pow_le_pow_left₀ hbase (show 1-1/(c : ℝ) ≤ Real.exp (-1/(c : ℝ)) by
        rw [show 1-1/(c : ℝ) = -1/(c : ℝ)+1 by ring]
        exact hex) n
      calc
        _ ≤ _ := H
        _ = _ := by rw [← Real.exp_nat_mul]; congr 1; ring
    have haux : (2 : ℝ)^K ≤ Real.exp (K : ℝ) := by
      have hex := Real.add_one_le_exp (1 : ℝ)
      calc
        _ ≤ (Real.exp 1)^K := pow_le_pow_left₀ (by norm_num) (by linarith) K
        _ = _ := by rw [← Real.exp_nat_mul,mul_one]
    calc
      _ ≤ Real.exp (-(n : ℝ)/(c : ℝ)) * Real.exp (K : ℝ) := by gcongr
      _ = Real.exp (-(n : ℝ)/(c : ℝ)+K) := (Real.exp_add _ _).symm
      _ ≤ _ := by
        apply Real.exp_le_exp.mpr
        calc
          _ ≤ -(n : ℝ)/(c : ℝ)+(n : ℝ)/(2*(c : ℝ)) := add_le_add_right hle _
          _ = _ := by ring

end Agafonov.Algthermo.Heads
