module
public import Agafonov.Algthermo.Order.AffineGroupTape
@[expose] public section

/-!
# Group addresses in a fixed query phase

The affine group sampler of item 7, Theorem P uses a parameter
period divisible by every chart slope. On each phase the slot
of a source query is fixed and its group index is an affine form.
-/

namespace Agafonov.Algthermo.Order

open Agafonov.Algthermo Filter Topology
open scoped BigOperators Classical

noncomputable section

private theorem phase_parameter_tendsto {P : ℕ} (hP : 0 < P) (θ : ℕ) :
    Tendsto (fun t : ℕ => t*P+θ) atTop atTop := by
  apply tendsto_atTop.mpr
  intro a
  filter_upwards [eventually_ge_atTop a] with t ht
  exact ht.trans ((Nat.le_mul_of_pos_right _ hP).trans (Nat.le_add_right _ _))

private theorem eventually_positive_form (f : AffineForm) :
    ∀ᶠ t : ℕ in atTop, 0 < (f.slope : ℤ) * t + f.offset := by
  filter_upwards [eventually_nonnegative_slope_bases (fun _ : Unit => f.slope)
    (fun _ => f.offset-1) (fun _ => f.positive)] with t ht
  have := ht ()
  omega

/-- On a fixed parameter phase, an affine query is either outside a
particular group coordinate's range or reads it at an affine group index. -/
theorem affineGroup_phase_coordinate (g f : AffineForm) {P : ℕ} (hP : 0 < P)
    (hdiv : g.slope ∣ P) (θ : ℕ) :
    ∃ (v : AffineForm) (active : Prop), g.slope * v.slope = P * f.slope ∧
      ∀ᶠ t : ℕ in atTop, ∀ n : ℕ,
        g.cell n = f.cell (t*P+θ) ↔ active ∧ n = v.cell t := by
  let A := g.slope
  let Q := P / A
  have hQA : Q*A = P := Nat.div_mul_cancel hdiv
  have hQ : 0 < Q := Nat.div_pos (Nat.le_of_dvd hP hdiv) g.positive
  let b : ℤ := (f.slope : ℤ) * θ + f.offset - g.offset
  let v : AffineForm := ⟨Q*f.slope, Nat.mul_pos hQ f.positive, b / A⟩
  have hsl : A * v.slope = P * f.slope := by
    change A * (Q*f.slope) = _
    rw [← Nat.mul_assoc, Nat.mul_comm A Q, hQA]
  have hAz : (0 : ℤ) < A := by exact_mod_cast g.positive
  let R : ℤ := b % A
  have hR0 : 0 ≤ R := Int.emod_nonneg b hAz.ne'
  have hR1 : R < A := Int.emod_lt_of_pos b hAz
  refine ⟨v, R = 0, hsl, ?_⟩
  have hsource := (phase_parameter_tendsto hP θ).eventually (eventually_positive_form f)
  have hgroup := eventually_positive_form v
  filter_upwards [hsource, hgroup] with t hf hv
  have hvc : (v.cell t : ℤ) = (v.slope : ℤ) * t + v.offset := Int.toNat_of_nonneg hv.le
  have E : (f.slope : ℤ) * ((t*P+θ : ℕ) : ℤ) + f.offset =
      (A : ℤ) * v.cell t + g.offset + R := by
    have HS : (A : ℤ) * v.slope = (P : ℤ) * f.slope := by exact_mod_cast hsl
    have HL : b / (A : ℤ) * (A : ℤ) + R = b := Int.ediv_mul_add_emod b A
    rw [hvc]
    push_cast
    have HH : (A : ℤ) * ((v.slope : ℤ) * t + v.offset) = (P : ℤ) * f.slope * t + A * v.offset := by
      rw [mul_add, ← mul_assoc, HS]
    rw [HH]
    dsimp only [v] at ⊢
    dsimp [b] at HL
    linear_combination -HL
  have hc : (f.cell (t*P+θ) : ℤ) = (f.slope : ℤ) * ((t*P+θ : ℕ) : ℤ) + f.offset :=
    Int.toNat_of_nonneg hf.le
  have hcpos : 0 < f.cell (t*P+θ) := by omega
  intro n
  constructor
  · intro H
    have hgn : 0 ≤ (g.slope : ℤ) * n + g.offset := by
      have hp : 0 < g.cell n := H.symm ▸ hcpos
      unfold AffineForm.cell at hp
      omega
    have hg : (g.cell n : ℤ) = (g.slope : ℤ) * n + g.offset := Int.toNat_of_nonneg hgn
    have HH := congrArg (fun x : ℕ => (x : ℤ)) H
    rw [hg, hc, E] at HH
    change (A : ℤ) * n + g.offset = _ at HH
    have HD : (A : ℤ) ∣ R := ⟨(n : ℤ) - v.cell t, by linear_combination -HH⟩
    have hR : R = 0 := by
      rw [← Int.emod_eq_zero_of_dvd HD, Int.emod_eq_of_lt hR0 hR1]
    rw [hR, add_zero] at HH
    exact ⟨hR, by
      exact_mod_cast (mul_left_cancel₀ hAz.ne' (add_right_cancel HH) : (n : ℤ) = v.cell t)⟩
  · rintro ⟨hR, rfl⟩
    unfold AffineForm.cell at ⊢
    change ((A : ℤ) * v.cell t + g.offset).toNat =
      ((f.slope : ℤ) * ((t*P+θ : ℕ) : ℤ) + f.offset).toNat
    rw [E, hR, add_zero]

end

end Agafonov.Algthermo.Order
