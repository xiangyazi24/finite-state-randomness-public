module
public import Agafonov.Algthermo.Energy.PlantingRates
@[expose] public section

/-!
# Finite deficit families from a negative return rate

The large-probability families in §4 of *Partition functions of
finite-state energies and loss of normality* have bounded lengths and
a linear energy deficit.
-/

namespace Agafonov.Algthermo.Energy

open Algthermo Filter Topology
open scoped BigOperators Classical

/-- Uniformly large energy deficits from the tilted law force a
finite-support forcing law to be incompatible with the word bound. -/
theorem exists_planting_deficit {b p : ℕ} {v : List (Fin b)}
    (A : List (Fin b) → ℝ) (μ : PlantingLaw (Fin p → ReturnLetter v) returnMacroLength)
    (θ γ : ℝ) (hγ : 0 < γ) (hθ : θ - uniformMeanEnergy A * μ.meanLength ≤ -γ)
    (htyp : ∀ ε > (0 : ℝ), ∃ L k : ℕ, 0 < L ∧ 0 < k ∧ ∀ᶠ n : ℕ in atTop,
      ∃ T : Finset (Fin (L*(n*k+1)) → Fin p → ReturnLetter v),
        (1/2 : ℝ) < ∑ X ∈ T, plantingTupleWeight μ X ∧
        ∀ X ∈ T, let w := ((List.ofFn X).map returnMacroLetterWord).flatten
          |(w.length : ℝ) - (L*(n*k+1) : ℕ) * μ.meanLength| ≤ ε * (L*(n*k+1) : ℕ) ∧
          |A w - (L*(n*k+1) : ℕ) * θ| ≤ ε * (L*(n*k+1) : ℕ)) :
    ∃ B : ℕ, ∀ N : ℕ, ∃ n ≥ N, 0 < n ∧
      ∃ T : Finset (Fin n → Fin p → ReturnLetter v),
        (1/2 : ℝ) < ∑ X ∈ T, plantingTupleWeight μ X ∧
        ∀ X ∈ T, let w := ((List.ofFn X).map returnMacroLetterWord).flatten
          w.length ≤ B*n ∧
          A w ≤ uniformMeanEnergy A * w.length - (γ/2)*n := by
  let m := uniformMeanEnergy A
  let ε := γ/(2*(1+|m|))
  have hε : 0 < ε := div_pos hγ (by positivity)
  have hεγ : ε*(1+|m|) = γ/2 := by
    dsimp only [ε]
    field_simp
  obtain ⟨B,hB⟩ := exists_nat_gt (μ.meanLength+ε)
  refine ⟨B,fun N => ?_⟩
  obtain ⟨L,k,hL,hk,h⟩ := htyp ε hε
  obtain ⟨n,hn,hN⟩ := (h.and (eventually_ge_atTop N)).exists
  let q := L*(n*k+1)
  have hq : n ≤ q := by
    have hk₁ : (1 : ℕ) ≤ k := Nat.succ_le_iff.mpr hk
    have hL₁ : (1 : ℕ) ≤ L := Nat.succ_le_iff.mpr hL
    calc
      n = n * 1 := (Nat.mul_one n).symm
      _ ≤ n * k := Nat.mul_le_mul_left n hk₁
      _ ≤ n * k + 1 := Nat.le_add_right _ _
      _ = 1 * (n * k + 1) := (Nat.one_mul _).symm
      _ ≤ q := Nat.mul_le_mul_right _ hL₁
  obtain ⟨T,hT,hgood⟩ := hn
  refine ⟨q,hN.trans hq,Nat.mul_pos hL (Nat.succ_pos _),T,hT,fun X hX => ?_⟩
  let w := ((List.ofFn X).map returnMacroLetterWord).flatten
  obtain ⟨hl,he⟩ := hgood X hX
  change |(w.length : ℝ) - (q : ℝ)*μ.meanLength| ≤ ε*q at hl
  change |A w - (q : ℝ)*θ| ≤ ε*q at he
  change w.length ≤ B*q ∧ A w ≤ m*w.length-(γ/2)*q
  have hℓ : (w.length : ℝ) ≤ (q : ℝ)*(μ.meanLength+ε) := by
    have h := (abs_le.mp hl).2
    linarith only [h]
  have hmul : (-(m * ((w.length : ℝ)-(q : ℝ)*μ.meanLength))) ≤ |m| * (ε*q) := by
    calc
      _ ≤ |m * ((w.length : ℝ)-(q : ℝ)*μ.meanLength)| := neg_le_abs _
      _ = |m| * |(w.length : ℝ)-(q : ℝ)*μ.meanLength| := abs_mul _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left hl (abs_nonneg _)
  have hθq := mul_le_mul_of_nonneg_right hθ (Nat.cast_nonneg q)
  have hεq := congrArg (fun x : ℝ => x * (q : ℝ)) hεγ
  refine ⟨?_,?_⟩
  · have hh : (w.length : ℝ) ≤ ((B*q : ℕ) : ℝ) := by
      rw [Nat.cast_mul, mul_comm (B : ℝ)]
      exact hℓ.trans (mul_le_mul_of_nonneg_left hB.le (Nat.cast_nonneg q))
    exact_mod_cast hh
  · have h := (abs_le.mp he).2
    nlinarith only [h,hmul,hθq,hεq]


end Agafonov.Algthermo.Energy
