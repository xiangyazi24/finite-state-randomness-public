module
public import Agafonov.Algthermo.Heads.SelectorGridLagGeometry
public import Agafonov.Algthermo.Heads.SelectorPhaseGrid
@[expose] public section

/-!
# Dyadic horizon bounds for the selector clock

For the unbalanced selector source (§3.9.3), the random linear
constant of the retained clock can be covered by one deterministic
dyadic multiplier from a countable family. On that scale the
logarithmic gap bound applies to every relevant rank interval.
-/

namespace Agafonov.Algthermo.Heads

open Algthermo Filter MeasureTheory Topology
open scoped Classical

noncomputable section

/-- Polynomial powers of the phase index are negligible compared
with the dyadic phase length. -/
theorem selectorPhase_poly_ratio_zero (p : ℕ) :
    Tendsto (fun j : ℕ => ((j : ℝ)+1)^p/(2 : ℝ)^j) atTop (𝓝 0) := by
  have H := (summable_pow_mul_geometric_of_norm_lt_one p
    (by norm_num : ‖(1/2 : ℝ)‖ < 1)).mul_left 2
  have H' := (summable_nat_add_iff (f := fun n : ℕ => 2*((n : ℝ)^p*(1/2 : ℝ)^n)) 1).2 H
  refine H'.tendsto_atTop_zero.congr fun j => ?_
  simp only [Nat.cast_add,Nat.cast_one,pow_succ,div_eq_mul_inv,one_mul,inv_pow]
  ring

/-- Every required retained-clock cutoff on a phase has a common
dyadic envelope, and all adjacent physical gaps under that
envelope are at most a fixed multiple of the phase index. -/
theorem selectorPosition_ae_scales {q : ℕ} (S : Selector (Fin 2) (Fin q))
    (s : Fin q) (C : Finset (Fin q)) (hC : ClosedLetterClass S.step C) (hs : s ∈ C)
    (z : Fin q) (hz : z ∈ C) (hk : S.keep z = true) (g : ℕ → ℕ) :
    ∀ᵐ x ∂fairRootLaw SelectorCopyRoots, ∃ c D : ℕ, 0 < D ∧
      (∀ r, ∃ n, selectorCopyAtRank S s g x r n) ∧
      ∀ᶠ j : ℕ in atTop, ∀ r ≤ 2^(j+4),
        selectorPosition S s g x r+1 ≤ 2^(j+c) ∧
        selectorPosition S s g x (r+1) ≤ selectorPosition S s g x r+D*(j+1) := by
  have hex (c : ℕ) := selectorPosition_ae_gap S s C hC hs z hz hk g c
  choose D hD hgap using hex
  filter_upwards [selectorPosition_ae_linear S s C hC hs z hz hk g,ae_all_iff.mpr hgap] with x hx hg
  obtain ⟨B,hB⟩ := hx
  let c := 32*(B+1)
  have hc : 32*(B+1) ≤ 2^c := (Nat.lt_two_pow_self : c < (2 : ℕ)^c).le
  refine ⟨c,D c,hD c,fun r => (hB r).1,?_⟩
  filter_upwards [hg c] with j hj
  intro r hr
  have hm : selectorPosition S s g x r+1 ≤ 2^(j+c) := by
    have h₀ := Nat.add_le_add_right (hB r).2 1
    have h₁ : B*(r+1)+1 ≤ 32*(B+1)*2^j := by
      rw [pow_add] at hr
      norm_num at hr
      have H := Nat.mul_le_mul_left B (Nat.add_le_add_right hr 1)
      have H' := Nat.two_pow_pos j
      have HB : B ≤ B*2^j := by simpa only [Nat.mul_one] using Nat.mul_le_mul_left B H'
      nlinarith only [H,H',HB]
    have h₂ : 32*(B+1)*2^j ≤ (2 : ℕ)^(j+c) := by
      rw [pow_add,Nat.mul_comm ((2 : ℕ)^j)]
      exact Nat.mul_le_mul_right _ hc
    exact h₀.trans (h₁.trans h₂)
  exact ⟨hm,hj r hm⟩

end
end Agafonov.Algthermo.Heads
