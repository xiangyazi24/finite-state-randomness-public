module
public import Agafonov.Algthermo.Order.StretchPhaseInformation
public import Agafonov.Algthermo.Order.StretchCorrelationThreshold
@[expose] public section

/-!
# The weighted information bound for active stretches

Item 7, Theorem 4 bounds the total correlation across active windows
by their total weight and the phase-averaged root entropy.
-/

namespace Agafonov.Algthermo.Order

open Agafonov.Algthermo
open scoped BigOperators Classical

noncomputable section

/-- A phase-averaged bound for bounded centered-window correlations. -/
theorem stretch_weighted_information_bound
    {P A Y W : Type*} [Fintype P] [Fintype A] [Nonempty A] [Fintype Y] [Fintype W] {m r : ℕ}
    (p : P → (Fin m → A) × Y → ℝ) (hp : ∀ a z, 0 ≤ p a z)
    (w : P → ℝ) (hw : ∀ a, 0 ≤ w a)
    (hn : ∀ a, (∑ z, p a z) ≤ 1) (hN : ∀ a, 0 < w a → (∑ z, p a z) = 1)
    (hus : ∀ a, 0 < w a → ∀ x, projected_law (p a) Prod.fst x = 1/(Fintype.card A : ℝ)^m)
    (embed : W → Fin r → Fin m) (hinj : ∀ j, Function.Injective (embed j))
    (overlap : ∀ a, (Finset.univ.filter fun j => a ∈ Finset.univ.image (embed j)).card ≤ r)
    (F : (Fin r → A) → ℝ) (hF : ∀ x, |F x| ≤ 1) (hcenter : ∑ x, F x = 0)
    (G : P → W → Y → ℝ) (hG : ∀ a j y, |G a j y| ≤ 1)
    (active : P → Finset (W)) (hactive : ∀ a j y, j ∉ active a → G a j y = 0)
    (H : P → ℝ) (hH : ∀ a, 0 < w a → logarithmic_entropy (projected_law (p a) Prod.snd) ≤ H a)
    {ε : ℝ} (hε : 0 < ε) :
    let Q (a : P) (j : W) := stretchWindowCorrelation (p a) (embed j) F (G a j)
    |∑ a, w a * ∑ j, Q a j| ≤ ε * (∑ a, w a * ((active a).card : ℝ)) +
      (2 * (r : ℝ) / ε^2) * ∑ a, w a * H a := by
  dsimp only
  let Q (a : P) (j : W) := stretchWindowCorrelation (p a) (embed j) F (G a j)
  have hQ (a : P) (j : W) : |Q a j| ≤ 1 := by
    unfold Q stretchWindowCorrelation
    calc
      _ ≤ ∑ z, |p a z * (F (z.1 ∘ embed j) * G a j z.2)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ z, p a z := by
        apply Finset.sum_le_sum
        intro z _
        rw [abs_mul, abs_of_nonneg (hp _ _), abs_mul]
        exact (mul_le_mul_of_nonneg_left (mul_le_mul (hF _) (hG _ _ _) (abs_nonneg _) zero_le_one)
          (hp _ _)).trans_eq (by ring)
      _ ≤ 1 := hn _
  have hs (a : P) : (∑ j, Q a j) = ∑ j ∈ active a, Q a j := by
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro j _ hj
    have hz (y : Y) : G a j y = 0 := hactive a j y hj
    unfold Q stretchWindowCorrelation
    simp only [hz, mul_zero, Finset.sum_const_zero]
  have hsplit : (∑ a, w a * ∑ j, stretchWindowCorrelation (p a) (embed j) F (G a j)) =
      ∑ a, w a * ∑ j ∈ active a, Q a j := by
    apply Finset.sum_congr rfl
    intro a _
    exact congrArg (w a * ·) (hs a)
  rw [hsplit]
  apply (stretch_correlation_threshold Finset.univ active w Q hε.le (fun a _ => hw a)
    (fun a _ j _ => hQ a j)).trans
  let Hcard (a : P) := ((active a).filter (fun j => ε < |Q a j|)).card
  have Hbound (a : P) : w a * (Hcard a : ℝ) ≤ (2 * (r : ℝ)/ε^2) * (w a * H a) := by
    by_cases ha : 0 < w a
    · have hpp := stretchPhase_correlated_windows_card_le (p a) (hp a) (hN a ha) (hus a ha)
        embed hinj overlap (fun _ => F) (G a) (fun _ => hF) (hG a) (fun _ => hcenter) hε
      have hle : (Hcard a : ℝ) ≤ ((Finset.univ.filter (fun j => ε < |Q a j|)).card : ℝ) := by
        exact_mod_cast Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _))
      calc
        _ ≤ w a * ((2 * (r : ℝ) * logarithmic_entropy (projected_law (p a) Prod.snd))/ε^2) :=
          mul_le_mul_of_nonneg_left (hle.trans hpp) (hw a)
        _ ≤ w a * ((2 * (r : ℝ) * H a)/ε^2) := by
          gcongr
          exact hH a ha
        _ = _ := by ring
    · have H' := le_antisymm (le_of_not_gt ha) (hw a)
      simp [H']
  calc
    _ ≤ ε * (∑ a, w a * ((active a).card : ℝ)) +
          ∑ a, (2 * (r : ℝ)/ε^2) * (w a * H a) :=
      add_le_add_right (Finset.sum_le_sum (fun a _ => Hbound a)) _
    _ = _ := by
      congr 1
      exact (Finset.mul_sum _ _ _).symm

end

end Agafonov.Algthermo.Order
