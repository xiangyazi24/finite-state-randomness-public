module
public import Agafonov.Algthermo.Order.RecurrentPhaseCover
public import Agafonov.Algthermo.Order.NonDeterministicPatch
public import Agafonov.Algthermo.Order.AffineGroupObstruction
public import Agafonov.Algthermo.Order.FinitePatchPreservation
public import Agafonov.Algthermo.Order.RankObstruction
public import Mathlib.NumberTheory.PrimeCounting
@[expose] public section

/-!
# Selection between positive finite affine orders

Item 7, Theorems 1 and 5 combine the deterministic patch averages
with two obstructions. A matching detects noncomparable ranks.
A non-CD phase chart supplies the finite-order kernel construction.
-/

namespace Agafonov.Algthermo.Order

open Agafonov.Algthermo Agafonov.Kamae1973 Filter Topology
open scoped BigOperators Classical

noncomputable section

private theorem eventually_ordered_chart_cells {r : ℕ} (g : Fin r → AffineForm)
    (hg : StrictMono (fun i => (g i).slope)) :
    ∀ᶠ n : ℕ in atTop, StrictMono (fun i => (g i).cell n) := by
  have hnon := eventually_nonnegative_slope_bases (fun i => (g i).slope)
    (fun i => (g i).offset) (fun i => (g i).positive)
  have hb : ∀ᶠ n : ℕ in atTop, ∀ i j : Fin r, (g i).offset.natAbs + (g j).offset.natAbs + 1 ≤ n :=
    eventually_all.mpr (fun i => eventually_all.mpr (fun j => eventually_ge_atTop _))
  filter_upwards [hnon, hb] with n hnonₙ hn i j hij
  have hsi : ((g i).cell n : ℤ) = ((g i).slope : ℤ)*n + (g i).offset :=
    Int.toNat_of_nonneg (hnonₙ i)
  have hsj : ((g j).cell n : ℤ) = ((g j).slope : ℤ)*n + (g j).offset :=
    Int.toNat_of_nonneg (hnonₙ j)
  have hsl : ((g i).slope : ℤ) + 1 ≤ (g j).slope := by
    exact_mod_cast (show (g i).slope + 1 ≤ (g j).slope from hg hij)
  have hle := mul_le_mul_of_nonneg_right hsl (Int.natCast_nonneg n)
  rw [add_mul, one_mul] at hle
  have H : ((g i).offset.natAbs : ℤ) + (g j).offset.natAbs + 1 ≤ n := by exact_mod_cast hn i j
  have h₁ : (g i).offset ≤ ((g i).offset.natAbs : ℤ) := by
    rw [← Int.abs_eq_natAbs]; exact le_abs_self _
  have h₂ : -((g j).offset.natAbs : ℤ) ≤ (g j).offset := by
    rw [← Int.abs_eq_natAbs]; exact neg_abs_le _
  change (g i).cell n < (g j).cell n
  have hlt : ((g i).cell n : ℤ) < ((g j).cell n : ℤ) := by
    rw [hsi, hsj]
    omega
  exact_mod_cast hlt

private theorem nonCD_effective_shift {e : ℕ → ℕ} {r D T : ℕ}
    (p : RankPatch r) (f : Fin r → AffineForm)
    (hCD : ¬ IsCompletelyDeterministic (fun n => decide (p.effective D e f n))) :
    ¬ IsCompletelyDeterministic (fun n => decide ((p.shift D T).effective D e f n)) := by
  let y (n : ℕ) : Bool := decide (p.effective D e f n)
  let z (n : ℕ) : Bool := decide ((p.shift D T).effective D e f n)
  have hz : z = shiftSequence y T := by
    funext n
    apply Bool.eq_iff_iff.mpr
    change decide ((p.shift D T).effective D e f n) = true ↔
      decide (p.effective D e f (T+n)) = true
    simp only [decide_eq_true_eq, RankPatch.effective_shift, Nat.add_comm n T]
  intro hCD'
  have hzero : VanishingBlockEntropy z := (binary_vanishingBlockEntropy_iff z).mpr hCD'
  rw [hz] at hzero
  exact hCD ((binary_vanishingBlockEntropy_iff y).mp
    ((vanishingBlockEntropy_shift_iff y T).mp hzero))

private theorem shifted_chart_obstruction {e : ℕ → ℕ} (he : StrictMono e)
    {r D h : ℕ} (hr : 0 < r) (hD : 0 < D) (p : RankPatch r)
    (q : Fin r → ℕ) (hq : ∀ i, 0 < q i) (hmon : StrictMono q) (h₀ : q ⟨0, hr⟩ = 1)
    (hp : GoodDilationPatch hr h D p)
    (hCD : ¬ IsCompletelyDeterministic (fun n => decide (p.effective D e (dilationForms q hq) n))) :
    ∃ x : ℕ → Fin 2, JointNormal h x ∧ ¬ JointNormal r (x ∘ e) := by
  obtain ⟨hsl, hanc, ⟨A, hA⟩, hbud⟩ := hp
  obtain ⟨B, hB⟩ := eventually_atTop.mp (eventually_ordered_chart_cells p.queries hsl)
  let T := max A B
  let p' := p.shift D T
  have hInj : Function.Injective (fun a : ℕ × Fin r => (p'.queries a.2).cell a.1) := by
    intro a b hh
    simp only [p', RankPatch.shift_cell] at hh
    let a' : ℕ × Fin r := (a.1+(T-A), a.2)
    let b' : ℕ × Fin r := (b.1+(T-A), b.2)
    have hEq : (p.queries a'.2).cell (a'.1+A) = (p.queries b'.2).cell (b'.1+A) := by
      have ha : a.1+(T-A)+A = a.1+T := by dsimp [T]; omega
      have hb : b.1+(T-A)+A = b.1+T := by dsimp [T]; omega
      simpa [a', b', ha, hb] using hh
    have H : a' = b' := hA hEq
    apply Prod.ext
    · have HH := congrArg Prod.fst H
      change a.1+(T-A) = b.1+(T-A) at HH
      omega
    · have hs : a'.2 = b'.2 := congrArg Prod.snd H
      exact hs
  have hOrder (n : ℕ) : StrictMono (fun i => (p'.queries i).cell n) := by
    simpa only [p', RankPatch.shift_cell] using hB (n+T) (by dsimp [T]; omega)
  have hAnchor (n : ℕ) : (p'.queries ⟨0, hr⟩).cell n = D*n+p'.residue := by
    change ((p.shift D T).queries ⟨0, hr⟩).cell n = D*n+(p.shift D T).residue
    rw [RankPatch.shift_cell, hanc]
    change D*(n+T)+p.residue = D*n+(D*T+p.residue)
    rw [Nat.mul_add, Nat.add_assoc]
  have hBud : AffineGroupSlopeBudget p'.queries h := hbud
  have hCD' : ¬ IsCompletelyDeterministic (fun n => decide (p'.effective D e (dilationForms q hq) n)) :=
    nonCD_effective_shift (T := T) p (dilationForms q hq) hCD
  exact exists_affineGroup_obstruction he hr hD p' hInj hOrder q hq hmon h₀ hAnchor hBud hCD'

private theorem exists_prime_test (r : ℕ) (hr : 0 < r) :
    ∃ q : Fin r → ℕ, (∀ i, 0 < q i) ∧ StrictMono q ∧ q ⟨0, hr⟩ = 1 ∧
      ∀ i, q i = 1 ∨ (q i).Prime := by
  let q (i : Fin r) := if i.val = 0 then 1 else Nat.nth Nat.Prime (i.val-1)
  have hq (i : Fin r) : q i = 1 ∨ (q i).Prime := by
    unfold q
    split_ifs
    · exact Or.inl rfl
    · exact Or.inr (Nat.prime_nth_prime _)
  refine ⟨q, fun i => (hq i).elim (fun h => h.symm ▸ Nat.zero_lt_one) Nat.Prime.pos,
    ?_, by simp [q], hq⟩
  intro i j hij
  have hij' : i.val < j.val := hij
  have hj : j.val ≠ 0 := by omega
  unfold q
  rw [ite_eq_right hj]
  by_cases hi : i.val = 0
  · rw [ite_eq_left hi]
    exact (Nat.prime_nth_prime _).one_lt
  · rw [ite_eq_right hi]
    exact (Nat.nth_strictMono Nat.infinite_setOfPred_prime) (by omega)

/-- A preserving selector at a positive finite source order and an
output order at least two must have comparable ranks. -/
theorem comparable_of_finite_preservation {e : ℕ → ℕ} (he : StrictMono e)
    {h j : ℕ} (hj : 0 < j) (hh : 2 ≤ h) (H : PreservesOrder e (some j) (some h)) :
    ComparableRanks e := by
  by_contra hcomp
  obtain ⟨x, hx, hbad⟩ := exists_jointAll_not_jointTwo_of_not_comparable he hcomp
  exact hbad (affineOrder hh (H 2 (by decide) x (hx j hj)))

private theorem cd_of_finite_preservation {e : ℕ → ℕ} (he : StrictMono e) (hg : HasLinearGrowth e)
    (hcomp : ComparableRanks e) {r h : ℕ} (hr : 2 ≤ r)
    (H : PreservesOrder e (some h) (some r))
    (hb : ∀ D (_hD : 0 < D) (p : RankPatch r) (q : Fin r → ℕ) (hq : ∀ i, 0 < q i),
      StrictMono q → (∀ i, q i = 1 ∨ (q i).Prime) →
      (∃ᶠ t : ℕ in atTop, p.describes D e (dilationForms q hq) t) →
      ∀ P (hP : 0 < P) (a : Fin P), AffineGroupSlopeBudget (p.onPhase D P hP a).queries h) :
    ConditionFour e := by
  by_contra hcd
  have hr' : 0 < r := by omega
  obtain ⟨q, hq, hmon, h₀, hprime⟩ := exists_prime_test r hr'
  obtain ⟨D, p, hD, _, hp, hbad⟩ := exists_nonCD_effective_patch he hcd (dilationForms q hq)
    (GoodDilationPatch hr' h) (recurrent_phase_cover he hg hcomp hr' q hq hmon h₀
      (fun D hD p hrec => hb D hD p q hq hmon hprime hrec))
  obtain ⟨x, hx, hfail⟩ := shifted_chart_obstruction he hr' hD p q hq hmon h₀ hp hbad
  exact hfail (H 2 (by decide) x hx)

end

end Agafonov.Algthermo.Order

namespace Agafonov.Algthermo

open Agafonov.Algthermo.Order Agafonov.Kamae1973

/-- Item 7, Theorem 1, characterizes fixed finite-order preserving selectors. -/
theorem FiniteOrderSelection_holds : FiniteOrderSelectionStatement := by
  intro e he hg r hr
  constructor
  · intro H
    have hc := comparable_of_finite_preservation he (show 0 < r by omega) hr H
    refine ⟨cd_of_finite_preservation he hg hc hr H ?_, hc⟩
    intro D hD p q hq hm _ hrp P hP a
    have hS := recurrent_dilationChart_slopes he hD p q hq hm hrp
    apply affineGroupSlopeBudget_same (by omega)
    exact fun i j h => hS.injective (Nat.eq_of_mul_eq_mul_left hP h)
  · rintro ⟨hcd, hc⟩ b hb x hx
    exact preserves_finite_of_cd_and_comparable he hg hc hcd (by omega) hb hx

/-- Item 7, Theorem 5, gives the same criterion for its mixed-order range. -/
theorem MixedSelection_holds : MixedSelectionStatement := by
  intro e he hden r h hr hrh hh
  obtain ⟨δ, hδ, hd⟩ := hden
  have hg := linearGrowth_of_naturalDensity he hδ hd
  constructor
  · intro H
    have hc := comparable_of_finite_preservation he (show 0 < h by omega) (show 2 ≤ r by omega) H
    refine ⟨cd_of_finite_preservation he hg hc (by omega) H ?_, hc⟩
    intro D hD p q hq hm hprime hrp P hP a
    have hsl (i : Fin r) : ((p.onPhase D P hP a).queries i).slope = (D*P)*q i := by
      change P * (p.queries i).slope = _
      rw [recurrent_dilationChart_naturalDensity he hδ hd hD p q hq hrp i]
      ac_rfl
    exact affineGroupSlopeBudget_primes (Nat.mul_pos hD hP) (by omega) hh _ q hm.injective hprime hsl
  · rintro ⟨hcd, hc⟩ b hb x hx
    exact preserves_finite_of_cd_and_comparable he hg hc hcd (by omega) hb (affineOrder hrh hx)

end Agafonov.Algthermo
