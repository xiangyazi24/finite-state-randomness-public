module
public import Agafonov.Algthermo.Order.StretchMasterQueries
public import Agafonov.Algthermo.Order.StretchPhaseLimits
public import Agafonov.Algthermo.Order.StretchCorrelationBlocks
@[expose] public section

/-!
# Finite sums over active stretch windows

Item 7, Theorem 4 replicates each original average on each dilation.
The summation over all residue windows can be grouped by dilation.
-/

namespace Agafonov.Algthermo.Order

open Agafonov.Algthermo Filter Topology
open scoped BigOperators Classical

noncomputable section

/-- Recover the stretch and its residue from a member of the window set. -/
def stretchWindowsEquiv (D : Finset ℕ) (hD : ∀ a ∈ D, 0 < a) :
    (Σ a : D, Fin a.val) ≃ (stretchWindows D hD : Type) where
  toFun
    | ⟨a,c⟩ => ⟨(⟨a.val,hD _ a.property⟩,c.val), mem_stretchWindows.mpr ⟨a.property,c.isLt⟩⟩
  invFun w :=
    ⟨⟨w.val.1.val,(mem_stretchWindows.mp w.property).1⟩,⟨w.val.2,(mem_stretchWindows.mp w.property).2⟩⟩
  left_inv := by rintro ⟨⟨a,ha⟩,⟨c,hc⟩⟩; rfl
  right_inv := by rintro ⟨⟨⟨a,ha⟩,c⟩,hw⟩; rfl

/-- A sum of residue scores can be grouped by stretch. -/
theorem sum_stretchWindows {D : Finset ℕ} {hD : ∀ a ∈ D, 0 < a}
    {A : Type*} [AddCommMonoid A]
    (k : ↥(stretchWindows D hD) → A) :
    (∑ w : ↥(stretchWindows D hD), k w) =
      ∑ a : D, ∑ c : Fin a.val, k (stretchWindowsEquiv D hD ⟨a, c⟩) := by
  let e := stretchWindowsEquiv D hD
  calc
    _ = ∑ w : Σ a : D, Fin a.val, k (e w) :=
      (Fintype.sum_equiv e (fun w => k (e w)) k (fun _ => rfl)).symm
    _ = _ := Fintype.sum_sigma (fun w => k (e w))

/-- The windows active in a phase have their dilation in the phase. -/
def activeStretchWindows {D : Finset ℕ} {hD : ∀ a ∈ D, 0 < a} (a : StretchPhase D) :
    Finset (stretchWindows D hD : Type) := Finset.univ.filter (fun w => w.val.1.val ∈ a.val)

/-- Replicating the active windows of every dilation keeps the total
weighted number of active windows equal to the number of dilations. -/
theorem weighted_activeStretchWindows_card {D : Finset ℕ} {hD : ∀ a ∈ D, 0 < a}
    (w : StretchPhase D → ℝ) (hw : ∀ a ∈ D, (∑ j, if a ∈ j.val then w j else 0) = 1/(a : ℝ)) :
    ∑ j, w j * ((activeStretchWindows (hD := hD) j).card : ℝ) = (D.card : ℝ) := by
  have H (j : StretchPhase D) : ((activeStretchWindows (hD := hD) j).card : ℝ) =
      ∑ a : D, if a.val ∈ j.val then (a.val : ℝ) else 0 := by
    calc
      _ = ∑ _ ∈ activeStretchWindows (hD := hD) j, (1 : ℝ) := by simp
      _ = ∑ w : (stretchWindows D hD : Type), if w.val.1.val ∈ j.val then (1 : ℝ) else 0 := by
        exact Finset.sum_filter _ _
      _ = _ := by
        rw [sum_stretchWindows]
        apply Finset.sum_congr rfl
        intro a _
        by_cases ha : a.val ∈ j.val <;> simp [stretchWindowsEquiv, ha]
  simp_rw [H, Finset.mul_sum]
  rw [Finset.sum_comm]
  have Ha (a : D) : (∑ j, w j * (if a.val ∈ j.val then (a.val : ℝ) else 0)) = 1 := by
    have h (j : StretchPhase D) : w j * (if a.val ∈ j.val then (a.val : ℝ) else 0) =
        (if a.val ∈ j.val then w j else 0) * (a.val : ℝ) := by
      by_cases ha : a.val ∈ j.val <;> simp [ha]
    simp_rw [h, ← Finset.sum_mul, hw a.val a.property]
    exact div_mul_cancel₀ 1 (Nat.cast_ne_zero.mpr (hD a.val a.property).ne')
  simp only [Ha, Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul, mul_one]

/-- The weighted phase average of active totients is the total of
the ratios φ(d)/d over the original dilation family. -/
theorem weighted_phase_totient_sum {D : Finset ℕ} (w : StretchPhase D → ℝ)
    (hw : ∀ a ∈ D, (∑ j, if a ∈ j.val then w j else 0) = 1/(a : ℝ)) :
    (∑ j, w j * ∑ d ∈ j.val, (d.totient : ℝ)) = ∑ d ∈ D, (d.totient : ℝ)/d := by
  have H (j : StretchPhase D) : j.val = D.filter (fun d => d ∈ j.val) := by
    ext d
    exact ⟨fun h => Finset.mem_filter.mpr ⟨Finset.mem_powerset.mp j.property h,h⟩,
      fun h => (Finset.mem_filter.mp h).2⟩
  have hj (j : StretchPhase D) : (∑ d ∈ j.val, (d.totient : ℝ)) =
      ∑ d ∈ D, if d ∈ j.val then (d.totient : ℝ) else 0 := by
    nth_rw 1 [H j]
    exact Finset.sum_filter _ _
  simp_rw [hj, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro d hd
  have Hd (j : StretchPhase D) : w j * (if d ∈ j.val then (d.totient : ℝ) else 0) =
      (if d ∈ j.val then w j else 0) * (d.totient : ℝ) := by
    by_cases h : d ∈ j.val <;> simp [h]
  simp_rw [Hd]
  rw [← Finset.sum_mul, hw d hd]
  ring

/-- The score over all active windows gives one full-block copy of
the original score for each dilation. -/
theorem stretch_window_score_eq {D : Finset ℕ} {hD : ∀ a ∈ D, 0 < a} (u : ℕ → ℝ) (N : ℕ) :
    (∑ t ∈ Finset.range N, ∑ w : (stretchWindows D hD : Type),
      if w.val.1.val ∈ (stretchPhaseAt D N t).val then u (w.val.1.val*t+w.val.2) else 0) / (N : ℝ) =
      ∑ a ∈ D, fullStretchAverage u a N := by
  change (∑ t ∈ Finset.range N, ∑ w : ↥(stretchWindows D hD),
    if w.val.1.val ∈ fullActiveStretches D N t then u (w.val.1.val * t + w.val.2) else 0) /
      (N : ℝ) = _
  simp_rw [sum_stretchWindows]
  rw [Finset.sum_comm, Finset.sum_div, ← Finset.sum_attach D]
  apply Finset.sum_congr rfl
  intro a _
  rw [fullStretchAverage_active u (hD a.val a.property), Finset.sum_filter]
  apply congrArg (fun x : ℝ => x / (N : ℝ))
  apply Finset.sum_congr rfl
  intro t _
  have H : a.val ∈ fullActiveStretches D N t ↔ a.val * (t + 1) ≤ N := by
    simp [fullActiveStretches, a.property]
  change (∑ c : Fin a.val, if a.val ∈ fullActiveStretches D N t then
    u (a.val * t + c.val) else 0) =
    if a.val * (t + 1) ≤ N then (∑ c ∈ Finset.range a.val, u (a.val * t + c)) else 0
  by_cases h : a.val * (t + 1) ≤ N
  · simp only [ite_eq_left (H.mpr h), ite_eq_left h]
    exact Fin.sum_univ_eq_sum_range (fun c => u (a.val*t+c)) a.val
  · simp only [ite_eq_right (mt H.mp h), ite_eq_right h, Finset.sum_const_zero]

end

end Agafonov.Algthermo.Order
