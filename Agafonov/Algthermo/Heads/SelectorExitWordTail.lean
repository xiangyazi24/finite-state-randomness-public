module
public import Agafonov.Algthermo.Heads.SelectorCopiedWindow
public import Agafonov.Algthermo.Heads.WindowCapitalLaw
@[expose] public section

/-!
# Fair target capital at a guessed selector exit

In the noncontact estimate for *Selection-based multi-head
Kamae–Weiss* (§3.9.2), a guessed exit determines the independent
coordinates for a middle replay and a newer target. For every
middle vector, the observed source roots and fresh target roots
give the fair target-word bound after averaging.
-/

namespace Agafonov.Algthermo.Heads

open Algthermo Multihead
open scoped BigOperators ENNReal Classical

noncomputable section

/-- The threshold test for the target uses an old view computed
only from the middle vector and a specified entrance state. -/
def selectorExitCapitalTest {q r k : ℕ}
    (S : Selector (Fin 2) (Fin q)) (entry : Fin q) (G : AdaptiveMultiheadGambler (Fin 2) (Fin r) k)
    (s : Fin r) (pos : Fin k → ℕ) {p h m : ℕ} (past : (Fin h → Fin 2) → List (Fin 2))
    (T : ℝ) (u : Fin p → Fin 2) (v : Fin (h+(p+m)) → Fin 2) : Prop :=
  T ≤ (blockTrace G (past (fun i => v (i.castAdd (p+m)))) s pos
    (selectorCopiedWord S entry u (fun j => v (j.natAdd h)))).factors.prod

/-- The finite capital test for one guessed exit has fair fraction
at most the Markov bound, regardless of its deterministic old-view
function. -/
theorem selectorExitCapitalTest_fraction {q r k : ℕ}
    (S : Selector (Fin 2) (Fin q)) (entry : Fin q) (G : AdaptiveMultiheadGambler (Fin 2) (Fin r) k)
    (s : Fin r) (pos : Fin k → ℕ) {p h m : ℕ} (past : (Fin h → Fin 2) → List (Fin 2))
    (hm : m ≤ 2*p) (T : ℝ) (hT : 0 < T) :
    ((2 : ℝ≥0∞)⁻¹)^p*(∑ u : Fin p → Fin 2,
      rootTestFraction (selectorExitCapitalTest S entry G s pos (m := m) past T u)) ≤
        ENNReal.ofReal (1/T) := by
  let test (v : Fin h → Fin 2) (w : List (Fin 2)) : Prop :=
    T ≤ (blockTrace G (past v) s pos w).factors.prod
  let H (u : Fin p → Fin 2) (v : Fin h → Fin 2) :=
    rootTestFraction (fun w : Fin (p+m) → Fin 2 => test v (selectorCopiedWord S entry u w))
  let su : ℝ≥0∞ := ((2 : ℝ≥0∞)⁻¹)^p
  let sv : ℝ≥0∞ := ((2 : ℝ≥0∞)⁻¹)^h
  have hsplit (u : Fin p → Fin 2) :
      rootTestFraction (selectorExitCapitalTest S entry G s pos (m := m) past T u) =
        sv*(∑ v, H u v) := rootTestFraction_split (fun v w => test v (selectorCopiedWord S entry u w))
  have hrow (v : Fin h → Fin 2) : su*(∑ u, H u v) ≤ ENNReal.ofReal (1/T) := by
    unfold su H
    rw [selectorCopiedWord_uniform_average S entry p m hm (test v)]
    exact blockTrace_bad_fraction G (past v) s pos m T hT
  simp only [hsplit]
  change su*(∑ u, sv*(∑ v, H u v)) ≤ _
  calc
    _ = ∑ u, ∑ v, su*(sv*H u v) := by simp only [Finset.mul_sum]
    _ = ∑ v, ∑ u, su*(sv*H u v) := Finset.sum_comm
    _ = sv*(∑ v, su*(∑ u, H u v)) := by
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro v _
      apply Finset.sum_congr rfl
      intro u _
      ac_rfl
    _ ≤ sv*(∑ _v : Fin h → Fin 2, ENNReal.ofReal (1/T)) :=
      mul_le_mul_right (Finset.sum_le_sum (fun v _ => hrow v)) sv
    _ = _ := by
      unfold sv
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fun,Fintype.card_fin,
        nsmul_eq_mul,Nat.cast_pow,Nat.cast_two]
      rw [← mul_assoc,← mul_pow,ENNReal.inv_mul_cancel (by norm_num) (by norm_num),one_pow,one_mul]

end
end Agafonov.Algthermo.Heads
