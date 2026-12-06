module
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
@[expose] public section

/-!
# Integer scales for the blind stage estimates

In the restricted separator (§§2.3–2.5), the occupation
stride is larger than the squared radius and all visibility
and centered-score budgets are small relative to the stage.
-/

namespace Agafonov.Algthermo.Heads

noncomputable section

/-- Every sufficiently long stage has a scale between successive
sixteenth powers, with an arbitrarily large requested minimum. -/
theorem blindStage_has_scale (L j : ℕ) (hj : j^16 ≤ L) :
    ∃ k ≥ j, k^16 ≤ L ∧ L < (k+1)^16 := by
  let P (k : ℕ) := L < (k+1)^16
  have hex : ∃ k, P k := by
    refine ⟨L,lt_of_lt_of_le (Nat.lt_succ_self L) ?_⟩
    simpa only [pow_one] using
      (Nat.pow_le_pow_right (Nat.succ_pos L) (show 1 ≤ 16 by decide))
  let k := Nat.find hex
  refine ⟨k,?_,?_,Nat.find_spec hex⟩
  · by_contra! h
    have hpow := Nat.pow_le_pow_left (show k+1 ≤ j by omega) 16
    exact (lt_irrefl L) ((Nat.find_spec hex).trans_le (hpow.trans hj))
  · cases hk : k with
    | zero => simp
    | succ m =>
      have H : m < Nat.find hex := by change m < k; omega
      have h := Nat.find_min hex H
      exact le_of_not_gt (show ¬ L < (m+1)^16 from h)

/-- The radius occupation budget per watch is at most a fixed
multiple of the stage length divided by the square of the scale. -/
theorem blindStage_occupation_scale (k L M : ℕ) (hk : 0 < k) (hL : k^16 ≤ L)
    (B : ℝ) (hB : 0 ≤ B) :
    let R := k^4
    let d := k^12
    let p := ((4*R-1 : ℕ) : ℝ)*B/Real.sqrt ((d : ℝ)+1)
    (k : ℝ)*M+2*p*L+(d : ℝ)*(k+1) ≤ ((M : ℝ)+8*B+2)*(L : ℝ)/(k : ℝ)^2 := by
  intro R d p
  let z := (k : ℝ)
  have hz : 0 < z := Nat.cast_pos.mpr hk
  have hz₁ : 1 ≤ z := by
    dsimp [z]
    exact_mod_cast hk
  have hL₀ : z^16 ≤ (L : ℝ) := by
    dsimp [z]
    exact_mod_cast hL
  have hz2 : 0 < z^2 := by positivity
  have hp : p ≤ 4*B/z^2 := by
    have hnum : ((4*R-1 : ℕ) : ℝ) ≤ 4*z^4 := by
      dsimp [R,z]
      exact_mod_cast (Nat.sub_le (4*k^4) 1)
    have hden : z^6 ≤ Real.sqrt ((d : ℝ)+1) := by
      apply Real.le_sqrt_of_sq_le
      have he : (z^6)^2 = (d : ℝ) := by dsimp [d,z]; push_cast; ring
      rw [he]
      linarith
    have hdenpos : 0 < z^6 := by positivity
    calc
      _ ≤ (4*z^4)*B/Real.sqrt ((d : ℝ)+1) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hnum hB) (by positivity)
      _ ≤ (4*z^4)*B/z^6 := div_le_div_of_nonneg_left (by positivity) hdenpos hden
      _ = _ := by field_simp [hz.ne']
  have hlow₀ : z^3 ≤ (L : ℝ) := (pow_le_pow_right₀ hz₁ (by decide : 3 ≤ 16)).trans hL₀
  have hlow₁ : z^15 ≤ (L : ℝ) := (pow_le_pow_right₀ hz₁ (by decide : 15 ≤ 16)).trans hL₀
  have h₀ : z*(M : ℝ) ≤ (M : ℝ)*(L : ℝ)/z^2 := by
    apply (le_div_iff₀ hz2).2
    calc
      _ = (M : ℝ)*z^3 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hlow₀ (Nat.cast_nonneg _)
  have h₁ : (d : ℝ)*(z+1) ≤ 2*(L : ℝ)/z^2 := by
    apply (le_div_iff₀ hz2).2
    have hd : (d : ℝ) = z^12 := by
      dsimp [d,z]
      push_cast
      rfl
    rw [hd]
    calc
      _ ≤ z^12*(2*z)*z^2 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) (by positivity)
      _ = 2*z^15 := by ring
      _ ≤ _ := by linarith
  calc
    _ ≤ (M : ℝ)*(L : ℝ)/z^2+2*(4*B/z^2)*L+2*(L : ℝ)/z^2 := by gcongr
    _ = _ := by dsimp only [z]; ring

/-- The complete collection of physical visibility intervals
has a total budget at most six times the length over the scale. -/
theorem blindStage_visibility_scale (k L : ℕ) (hk : 0 < k) (hL : k^16 ≤ L) :
    3*((L/k^4+1 : ℕ) : ℝ)*(k : ℝ)^3 ≤ 6*(L : ℝ)/(k : ℝ) := by
  have hk₀ : 0 < (k : ℝ) := Nat.cast_pos.mpr hk
  have h₁ : ((L/k^4 : ℕ) : ℝ)*(k : ℝ)^4 ≤ L := by exact_mod_cast Nat.div_mul_le_self L (k^4)
  have h₂ : (k : ℝ)^4 ≤ L := by exact_mod_cast
    (Nat.pow_le_pow_right hk (by decide : 4 ≤ 16)).trans hL
  apply (le_div_iff₀ hk₀).2
  push_cast
  nlinarith only [h₁,h₂]

end
end Agafonov.Algthermo.Heads
