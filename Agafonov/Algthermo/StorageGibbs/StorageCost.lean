module
public import Agafonov.Algthermo.CutMirrorSuccess
public import Agafonov.Algthermo.MirrorStageGeometry
@[expose] public section

/-!
# Dimension bounds from storage predictions

The cost and dimension implications in Proposition 7.4 and Theorem 7.6
of the half-barrier paper.
-/

namespace Agafonov.Algthermo.StorageGibbs

open Algthermo.Storage Filter
open scoped ENNReal

noncomputable section

private theorem dimension_le_of_success {A : Set Mass} {μ : Mass} (hmem : μ ∈ A)
    {s : ℝ} (hs : 0 ≤ s) {strong : Bool} {x : Tape} (hw : succeeds strong μ s x) :
    dimension strong A x ≤ s := by
  have h : extendedDim strong A x ≤ ENNReal.ofReal s :=
    sInf_le ⟨s, μ, hmem, hs, hw, rfl⟩
  simpa only [dimension, ENNReal.toReal_ofReal hs] using
    ENNReal.toReal_mono ENNReal.ofReal_ne_top h

/-- Strong success at every positive exponent forces both dimensions to vanish. -/
theorem dimension_zero_of_all_strongSuccess {A : Set Mass} {μ : Mass} (hmem : μ ∈ A)
    {x : Tape} (hw : ∀ s > 0, succeeds true μ s x) (strong : Bool) :
    dimension strong A x = 0 := by
  have hupper (s : ℝ) (hs : 0 < s) : dimension strong A x ≤ s := by
    refine dimension_le_of_success hmem hs.le ?_
    cases strong with
    | true => exact hw s hs
    | false => exact Multihead.strongSuccess_implies_success _ _ (hw s hs)
  have hnonneg : 0 ≤ dimension strong A x := ENNReal.toReal_nonneg
  by_contra h
  have hpos : 0 < dimension strong A x := lt_of_le_of_ne hnonneg (Ne.symm h)
  have ht := hupper (dimension strong A x / 2) (by positivity)
  linarith

/-- An everywhere perfect prediction has zero dimension in its storage class. -/
theorem dimension_zero_of_perfectPrediction {A : Set Mass} {μ : Mass} (hmem : μ ∈ A)
    {x : Tape} (h : ∀ n, μ (prefixList x n) = 1) (strong : Bool) :
    dimension strong A x = 0 := by
  apply dimension_zero_of_all_strongSuccess hmem _ strong
  intro s hs
  apply storageStrongSuccess_of_cost μ x (fun n => (h n).symm ▸ zero_lt_one) 0 s hs
  exact Eventually.of_forall fun n => by simp [h n, logBits]

/-- The stated square-root cost gives strong success at every positive exponent. -/
theorem dimension_zero_of_sublinearCost {A : Set Mass} {μ : Mass} (hmem : μ ∈ A)
    {x : Tape} (h₀ : 0 < μ []) (h : sublinearCost μ x) (strong : Bool) :
    dimension strong A x = 0 := by
  apply dimension_zero_of_all_strongSuccess hmem _ strong
  intro s hs
  let u := s / 2
  have hu : 0 < u := by dsimp [u]; linarith
  have hus : u < s := by dsimp [u]; linarith
  have hp (n : ℕ) : 0 < μ (prefixList x n) := by
    cases n with
    | zero => simpa only [prefix_zero] using h₀
    | succ n => exact (h (n+1) (by omega)).1
  refine storageStrongSuccess_of_cost μ x hp u s hus ?_
  obtain ⟨N, hN⟩ := exists_nat_ge (max ((8 / u) ^ 2) (8 / u))
  filter_upwards [eventually_ge_atTop (max N 1)] with n hn
  have hn1 : 1 ≤ n := (le_max_right _ _).trans hn
  have hnN : (N : ℝ) ≤ n := by exact_mod_cast (le_max_left N 1).trans hn
  have hsquare : (8 / u) ^ 2 ≤ (n : ℝ) := (le_max_left _ _).trans (hN.trans hnN)
  have hlinear : 8 / u ≤ (n : ℝ) := (le_max_right _ _).trans (hN.trans hnN)
  have hroot : 8 / u ≤ Real.sqrt (n : ℝ) := by
    rw [← Real.sqrt_sq (show 0 ≤ 8 / u by positivity)]
    exact Real.sqrt_le_sqrt hsquare
  have hb₁ : 8 ≤ Real.sqrt (n : ℝ) * u := (div_le_iff₀ hu).mp hroot
  have hb₂ : 8 ≤ (n : ℝ) * u := (div_le_iff₀ hu).mp hlinear
  have hb₃ : 8 * Real.sqrt (n : ℝ) ≤ (n : ℝ) * u := by
    calc
      _ ≤ (Real.sqrt (n : ℝ) * u) * Real.sqrt (n : ℝ) :=
        mul_le_mul_of_nonneg_right hb₁ (Real.sqrt_nonneg _)
      _ = (Real.sqrt (n : ℝ)) ^ 2 * u := by ring
      _ = _ := by rw [Real.sq_sqrt (Nat.cast_nonneg n)]
  calc
    logBits (1 / μ (prefixList x n)) ≤ 4 * Real.sqrt (n : ℝ) + 4 := (h n hn1).2
    _ ≤ u * n := by linarith only [hb₂, hb₃]

/-- A normal tape with zero ordinary dimension makes the best constant zero. -/
theorem bestConstant_zero_of_normal {A : Set Mass} {x : Tape} (hx : IsNormal x)
    (hd : dimension false A x = 0) : bestConstant A = 0 := by
  have hSet : {a : ℝ | 0 ≤ a ∧ ∀ y : Tape, a * fsDim false y ≤ dimension false A y} =
      ({0} : Set ℝ) := by
    ext a
    constructor
    · rintro ⟨h₀, h⟩
      have hb := h x
      rw [normal_fsDim_one _ hx, mul_one, hd] at hb
      exact Set.mem_singleton_iff.mpr (le_antisymm hb h₀)
    · intro h
      have ha := Set.mem_singleton_iff.mp h
      subst a
      exact ⟨le_rfl, fun _ => by simp only [zero_mul]; exact ENNReal.toReal_nonneg⟩
  change sSup {a : ℝ | 0 ≤ a ∧ ∀ y : Tape, a * fsDim false y ≤ dimension false A y} = 0
  rw [hSet, csSup_singleton]

end

end Agafonov.Algthermo.StorageGibbs
