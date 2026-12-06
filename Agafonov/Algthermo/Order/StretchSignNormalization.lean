module
public import Agafonov.Algthermo.Order.MultiplicativeMoments
public import Agafonov.Algthermo.Order.StretchRootCounts
@[expose] public section

/-!
# Common-slope sign reads in a multiplicative stretch

In item 7, Theorem 4, normalizing the argument of a multiplicative
sign by L/a gives one integer slope and the counted integer offset.
-/

namespace Agafonov.Algthermo.Order

open Agafonov.Algthermo Filter Topology

/-- The normalized common-slope form for one affine observation. -/
def stretchNormalizedForm (L : ℕ) (hL : 0 < L) (f : AffineForm) (a c : ℕ) : AffineForm :=
  ⟨L*f.slope, Nat.mul_pos hL f.positive, ((L/a : ℕ) : ℤ)*((f.slope : ℤ)*c+f.offset)⟩

private theorem stretchNormalizedForm_cell (L : ℕ) (hL : 0 < L) (f : AffineForm)
    {a : ℕ} (ha : a ∣ L) (c n : ℕ)
    (h : 0 ≤ (f.slope : ℤ) * ((a*n+c : ℕ) : ℤ) + f.offset) :
    (stretchNormalizedForm L hL f a c).cell n = (L/a)*f.cell (a*n+c) := by
  have H : (L/a)*a = L := Nat.div_mul_cancel ha
  have H' : (((L/a : ℕ) : ℤ) * (a : ℤ)) = L := by exact_mod_cast H
  have hf : (f.cell (a*n+c) : ℤ) = _ := Int.toNat_of_nonneg h
  have E : ((L*f.slope : ℕ) : ℤ)*n+((L/a : ℕ) : ℤ)*((f.slope : ℤ)*c+f.offset) =
      (((L/a)*f.cell (a*n+c) : ℕ) : ℤ) := by
    simp only [Nat.cast_mul]
    rw [hf]
    simp only [Nat.cast_add, Nat.cast_mul]
    rw [← H']
    ring
  unfold stretchNormalizedForm AffineForm.cell at ⊢
  exact (congrArg Int.toNat E).trans (Int.toNat_natCast _)

/-- Normalization changes a completely multiplicative sign read by
one constant multiplier and preserves the effective root offset. -/
theorem multiplicative_sign_stretch_normalization (x : ℕ → Fin 2)
    (hx : ∀ m n : ℕ, 0 < m → 0 < n → x (m*n) = x m + x n)
    (L : ℕ) (hL : 0 < L) (f : AffineForm) {a : ℕ} (ha : a ∣ L) (c : ℕ) :
    ∀ᶠ n : ℕ in atTop,
      kernelLetterSign (x (f.cell (a*n+c))) = kernelLetterSign (x (L/a)) *
        kernelLetterSign (x ((stretchNormalizedForm L hL f a c).cell n)) := by
  have hap : 0 < a := Nat.pos_of_dvd_of_pos ha hL
  have hLa : 0 < L/a := Nat.div_pos (Nat.le_of_dvd hL ha) hap
  have ht : Tendsto (fun n : ℕ => a*n+c) atTop atTop :=
    (show StrictMono (fun n : ℕ => a*n+c) from fun _ _ h =>
      Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_left h hap) _).tendsto_atTop
  have H := ht.eventually (eventually_nonnegative_slope_bases (fun _ : Unit => f.slope)
    (fun _ => f.offset-1) (fun _ => f.positive))
  filter_upwards [H] with n hn
  have hpos : 0 < (f.slope : ℤ) * ((a*n+c : ℕ) : ℤ) + f.offset := by
    have := hn ()
    omega
  have hf : 0 < f.cell (a*n+c) := by unfold AffineForm.cell; omega
  rw [stretchNormalizedForm_cell L hL f ha c n hpos.le, hx _ _ hLa hf, letterSign_add,
    ← mul_assoc]
  have H' : kernelLetterSign (x (L/a)) * kernelLetterSign (x (L/a)) = 1 := by
    unfold kernelLetterSign
    split_ifs <;> norm_num
  rw [H', one_mul]

end Agafonov.Algthermo.Order
