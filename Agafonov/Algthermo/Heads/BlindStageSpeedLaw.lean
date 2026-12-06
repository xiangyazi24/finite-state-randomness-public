module
public import Agafonov.Algthermo.Heads.ToggleFairSpeed
public import Agafonov.Algthermo.Heads.StoppedReplayMass
@[expose] public section

/-!
# Fair speed bounds for the physical blind stage

The source and virtual target in the restricted separator
(§2.2) need an upper speed of two fifths. The capped transport
of length four times the prepared length needs a lower speed
bound. The fair-word estimates are uniform in the entering state.
-/

namespace Agafonov.Algthermo.Heads

open Algthermo MeasureTheory Multihead
open scoped ENNReal Classical

noncomputable section

/-- A finite fair-root test agrees with uniform finite-word probability. -/
theorem fairRoot_test_eq_wordProb (n : ℕ) (P : (Fin n → Fin 2) → Prop) :
    fairRootLaw ℕ {x | P (fun i => x i.val)} = ENNReal.ofReal (Agafonov.wordProb n P) := by
  have H := fairRoot_finiteEvent_test (∅ : Finset ℕ) Set.univ
    (fun _ _ _ => Iff.rfl) (fun i : Fin n => i.val) (fun _ _ h => Fin.ext h)
    (fun i => Finset.notMem_empty i.val) P
  simp only [Set.univ_inter,measure_univ,one_mul] at H
  rw [H]
  unfold Agafonov.wordProb
  rw [div_eq_mul_inv,ENNReal.ofReal_mul (Nat.cast_nonneg _),ENNReal.ofReal_natCast,
    ENNReal.ofReal_inv_of_pos (by positivity),ENNReal.ofReal_pow (by norm_num),
    ENNReal.ofReal_natCast,ENNReal.inv_pow]
  norm_num

/-- The failure of the source or target upper speed bound has
an exponentially small probability under fair letters. -/
theorem blindFairStage_upper_tail (start : Bool × ℕ) (n : ℕ) (hn : 11 ≤ n) :
    fairRootLaw ℕ {x | 5*start.2+2*n < 5*((prefixList x n).foldl finiteToggleStep start).2} ≤
      ENNReal.ofReal (Real.exp (-(n : ℝ)/1800)) := by
  let d := (n : ℝ)/30
  have hnR : (11 : ℝ) ≤ n := by exact_mod_cast hn
  let P (w : Fin n → Fin 2) :=
    d+1/3 < (((List.ofFn w).foldl finiteToggleStep start).2 : ℝ)-start.2-(n : ℝ)/3
  have hsub : {x | 5*start.2+2*n < 5*((prefixList x n).foldl finiteToggleStep start).2} ⊆
      {x | P (fun i => x i.val)} := by
    intro x hx
    change 5*start.2+2*n < 5*((prefixList x n).foldl finiteToggleStep start).2 at hx
    have H : 5*(start.2 : ℝ)+2*(n : ℝ) < 5*(((prefixList x n).foldl finiteToggleStep start).2 : ℝ) := by
      exact_mod_cast hx
    change d+1/3 < (((prefixList x n).foldl finiteToggleStep start).2 : ℝ)-start.2-(n : ℝ)/3
    dsimp only [d]
    linarith
  apply (measure_mono hsub).trans
  rw [fairRoot_test_eq_wordProb]
  apply ENNReal.ofReal_le_ofReal
  have hd : 0 < d := by dsimp [d]; linarith
  apply (toggleFair_displacement_upper start n (by omega) d hd).trans_eq
  congr 1
  dsimp only [d]
  field_simp (disch := linarith)
  ring

/-- A transport run of length four times the prepared length
reaches the offset level except on an exponentially small event,
uniformly over the entering idle or active phase and position. -/
theorem blindFairStage_transport_tail (start : Bool × ℕ) (N : ℕ) (hN : 100 ≤ N) :
    fairRootLaw ℕ {x | ((prefixList x (4*N)).foldl finiteToggleStep start).2 < N+2} ≤
      ENNReal.ofReal (Real.exp (-(N : ℝ)/128)) := by
  let n := 4*N
  let d := (N : ℝ)/4
  have hNR : (100 : ℝ) ≤ N := by exact_mod_cast hN
  let P (w : Fin n → Fin 2) :=
    (((List.ofFn w).foldl finiteToggleStep start).2 : ℝ)-start.2-(n : ℝ)/3 < -(d+1/3)
  have hsub : {x | ((prefixList x n).foldl finiteToggleStep start).2 < N+2} ⊆
      {x | P (fun i => x i.val)} := by
    intro x hx
    change ((prefixList x n).foldl finiteToggleStep start).2 < N+2 at hx
    have H : (((prefixList x n).foldl finiteToggleStep start).2 : ℝ) < (N : ℝ)+2 := by
      exact_mod_cast hx
    change (((prefixList x n).foldl finiteToggleStep start).2 : ℝ)-start.2-(n : ℝ)/3 < -(d+1/3)
    dsimp only [d,n]
    push_cast
    linarith only [H,hNR,Nat.cast_nonneg (α := ℝ) start.2]
  apply (measure_mono hsub).trans
  rw [fairRoot_test_eq_wordProb]
  apply ENNReal.ofReal_le_ofReal
  have hd : 0 < d := by dsimp [d]; linarith
  apply (toggleFair_displacement_lower start n (by dsimp [n]; omega) d hd).trans_eq
  congr 1
  dsimp only [d,n]
  push_cast
  field_simp (disch := linarith)
  ring

end
end Agafonov.Algthermo.Heads
