module
public import Agafonov.Algthermo.Heads.FlagGridOccupancy
public import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
@[expose] public section

/-!
# Simultaneous lag bounds for deterministic intervals

The lag-band argument in *Selection-based multi-head Kamae–Weiss*
(§3.7.2) takes a finite union over intervals and bands before any
random phase endpoints are chosen. A summable tail then gives
simultaneous bounds at almost every sufficiently late scale.
-/

namespace Agafonov.Algthermo.Heads

open Filter MeasureTheory
open scoped BigOperators ENNReal Classical

noncomputable section

/-- The probability of any excessive lag-band count at a fixed scale
is at most the product of the interval, band and residue bounds. -/
theorem flagGrid_uniform_tail {I : Type*} [DecidableEq I]
    (addr : ℕ → I) (ha : Function.Injective addr) (M : ℕ → ℕ) (hM : StrictMono M)
    (B Z H κ w : ℕ) (hH : 0 < H) (hκ : 0 < κ) (t : ℝ) :
    let q := (w : ℝ)/Real.sqrt (κ : ℝ)
    let hit (x : I → Fin 2) (z j : ℕ) := backwardFlagBand (fun i => x (addr i)) (M j) κ H z w
    fairRootLaw I {x | ∃ a L z, a+L ≤ B ∧ z ≤ Z ∧ H ≤ M a ∧
      2*q*(L : ℝ)+(H : ℝ)*t < (((Finset.Ico a (a+L)).filter (hit x z)).card : ℝ)} ≤
        ((B+1 : ℕ) : ℝ≥0∞)^2 * ((Z+1 : ℕ) : ℝ≥0∞) * (H : ℝ≥0∞) *
          ENNReal.ofReal ((2 : ℝ)^(-t)) := by
  intro q hit
  let D := Fin (B+1) × Fin (B+1) × Fin (Z+1)
  let E (d : D) : Set (I → Fin 2) := {x |
    d.1.val+d.2.1.val ≤ B ∧ H ≤ M d.1.val ∧
      2*q*(d.2.1.val : ℝ)+(H : ℝ)*t <
        (((Finset.Ico d.1.val (d.1.val+d.2.1.val)).filter (hit x d.2.2.val)).card : ℝ)}
  have he (d : D) :
      fairRootLaw I (E d) ≤ (H : ℝ≥0∞)*ENNReal.ofReal ((2 : ℝ)^(-t)) := by
    by_cases hd : H ≤ M d.1.val
    · have hsub : E d ⊆ {x : I → Fin 2 |
          2*q*(d.2.1.val : ℝ)+(H : ℝ)*t <
            (((Finset.Ico d.1.val (d.1.val+d.2.1.val)).filter (hit x d.2.2.val)).card : ℝ)} :=
        fun _ hx => hx.2.2
      exact (measure_mono hsub).trans
        (flagGrid_lag_tail addr ha M hM d.1.val d.2.1.val H κ d.2.2.val w hH hd hκ t)
    · have he : E d = ∅ := Set.eq_empty_iff_forall_notMem.mpr (fun _ h => hd h.2.1)
      rw [he, measure_empty]
      positivity
  have hsub : {x | ∃ a L z, a+L ≤ B ∧ z ≤ Z ∧ H ≤ M a ∧
      2*q*(L : ℝ)+(H : ℝ)*t < (((Finset.Ico a (a+L)).filter (hit x z)).card : ℝ)} ⊆
      ⋃ d, E d := by
    rintro x ⟨a,L,z,hB,hZ,hmin,hx⟩
    exact Set.mem_iUnion.mpr ⟨(⟨a,by omega⟩,⟨L,by omega⟩,⟨z,by omega⟩),hB,hmin,hx⟩
  have hcard : Fintype.card D = (B+1)^2*(Z+1) := by simp [D,pow_two,Nat.mul_assoc]
  calc
    _ ≤ fairRootLaw I (⋃ d, E d) := measure_mono hsub
    _ ≤ ∑ d, fairRootLaw I (E d) := measure_iUnion_fintype_le _ _
    _ ≤ ∑ _d : D, (H : ℝ≥0∞)*ENNReal.ofReal ((2 : ℝ)^(-t)) :=
      Finset.sum_le_sum (fun d _ => he d)
    _ = _ := by
      simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,hcard,Nat.cast_mul,Nat.cast_pow]
      ac_rfl

/-- A summable uniform tail supplies simultaneous interval and band
bounds along the scales, including intervals chosen from the flag tape. -/
theorem flagGrid_ae_uniform {I : Type*} [DecidableEq I]
    (addr : ℕ → I) (ha : Function.Injective addr) (M : ℕ → ℕ) (hM : StrictMono M)
    (B Z H κ w : ℕ → ℕ) (hH : ∀ j, 0 < H j) (hκ : ∀ j, 0 < κ j) (t : ℕ → ℝ)
    (hs : (∑' j, ((B j+1 : ℕ) : ℝ≥0∞)^2 * ((Z j+1 : ℕ) : ℝ≥0∞) * (H j : ℝ≥0∞) *
          ENNReal.ofReal ((2 : ℝ)^(-t j))) ≠ ∞) :
    ∀ᵐ x ∂(fairRootLaw I), ∀ᶠ j : ℕ in atTop, ∀ a L z, a+L ≤ B j → z ≤ Z j → H j ≤ M a →
      (((Finset.Ico a (a+L)).filter
        (fun i => backwardFlagBand (fun v => x (addr v)) (M i) (κ j) (H j) z (w j))).card : ℝ) ≤
          2*((w j : ℝ)/Real.sqrt (κ j : ℝ))*(L : ℝ)+(H j : ℝ)*t j := by
  let E (j : ℕ) : Set (I → Fin 2) := {x | ∃ a L z, a+L ≤ B j ∧ z ≤ Z j ∧ H j ≤ M a ∧
    2*((w j : ℝ)/Real.sqrt (κ j : ℝ))*(L : ℝ)+(H j : ℝ)*t j <
      (((Finset.Ico a (a+L)).filter
        (fun i => backwardFlagBand (fun v => x (addr v)) (M i) (κ j) (H j) z (w j))).card : ℝ)}
  have hsum : (∑' j, fairRootLaw I (E j)) ≠ ∞ :=
    ne_top_of_le_ne_top hs (tsum_le_tsum (fun j =>
      flagGrid_uniform_tail addr ha M hM (B j) (Z j) (H j) (κ j) (w j) (hH j) (hκ j) (t j)))
  filter_upwards [ae_eventually_notMem (μ := fairRootLaw I) hsum] with x hx
  filter_upwards [hx] with j hj
  exact fun a L z hB hZ hmin => le_of_not_gt (fun h => hj ⟨a,L,z,hB,hZ,hmin,h⟩)

end
end Agafonov.Algthermo.Heads
