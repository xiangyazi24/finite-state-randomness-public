module
public import Agafonov.Kamae1973.LetterMeasureFacts
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.MeasureTheory.Integral.Bochner.Set
@[expose] public section

/-!
# Biased independent letter laws

For the affine entropy bias argument (note 35, Theorem II), the distinguished letter has mass
`(1 + w) / b` and the other letters split the compensating change uniformly.
A finite pattern on distinct coordinates has expectation equal to the product
of its coordinate masses, as in the cylinder calculation in Kamae (1973),
statement (4.9).
-/

namespace Agafonov.Algthermo.Affine

open MeasureTheory
open scoped BigOperators

noncomputable section

/-- The coefficient of the bias is one on the distinguished letter and
`-1 / (b - 1)` on all other letters. -/
def letterContrast {b : ℕ} (d a : Fin b) : ℝ :=
  if a = d then 1 else -(1 / ((b : ℝ) - 1))

/-- The distinguished letter receives the entire positive perturbation. -/
@[simp] theorem letterContrast_self {b : ℕ} (d : Fin b) :
    letterContrast d d = 1 := by
  simp [letterContrast]

/-- The letter contrast lies in the unit interval in absolute value. -/
theorem abs_letterContrast_le_one {b : ℕ} (hb : 2 ≤ b) (d a : Fin b) :
    |letterContrast d a| ≤ 1 := by
  have hb' : (2 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
  have hs : (1 : ℝ) ≤ (b : ℝ) - 1 :=
    (le_sub_iff_add_le).mpr (by simpa only [one_add_one_eq_two] using hb')
  have hp : 0 < (b : ℝ) - 1 := zero_lt_one.trans_le hs
  by_cases h : a = d
  · simp [letterContrast, h]
  · rw [letterContrast, ite_eq_right h, abs_neg, abs_of_nonneg (div_nonneg zero_le_one hp.le)]
    exact (div_le_iff₀ hp).2 (by simpa only [one_mul] using hs)

/-- The compensating changes on the other letters sum to minus the change
on the distinguished letter. -/
theorem sum_letterContrast {b : ℕ} (hb : 2 ≤ b) (d : Fin b) :
    (∑ a : Fin b, letterContrast d a) = 0 := by
  classical
  have hpos : 0 < (b : ℝ) - 1 := by
    apply sub_pos.mpr
    exact_mod_cast (show 1 < b by omega)
  have hcard : (Finset.univ.erase d).card = b - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ d), Finset.card_univ, Fintype.card_fin]
  have hcast : ((b - 1 : ℕ) : ℝ) = (b : ℝ) - 1 := by
    rw [Nat.cast_sub (show 1 ≤ b by omega), Nat.cast_one]
  have hother :
      (∑ a ∈ Finset.univ.erase d, letterContrast d a) = -1 := by
    calc
      (∑ a ∈ Finset.univ.erase d, letterContrast d a) =
          ∑ _a ∈ Finset.univ.erase d, -(1 / ((b : ℝ) - 1)) := by
        apply Finset.sum_congr rfl
        intro a ha
        exact ite_eq_right (Finset.mem_erase.mp ha).1
      _ = -1 := by
        rw [Finset.sum_const, nsmul_eq_mul, hcard, hcast, mul_neg, div_eq_mul_inv, one_mul,
          mul_inv_cancel₀ hpos.ne']
  rw [← Finset.sum_erase_add _ (letterContrast d) (Finset.mem_univ d), hother,
    letterContrast_self, neg_add_cancel]

/-- A bias of magnitude at most one produces a probability law by perturbing
the uniform distribution in the direction of the letter contrast. -/
def biasedLetterDistribution {b : ℕ} (hb : 2 ≤ b) (d : Fin b)
    (w : ℝ) (hw : |w| ≤ 1) : LetterDistribution b where
  prob a := (1 + w * letterContrast d a) / (b : ℝ)
  nonneg a := by
    refine div_nonneg ?_ (Nat.cast_nonneg b)
    have hprod : |w * letterContrast d a| ≤ 1 := by
      rw [abs_mul]
      simpa only [one_mul] using
        (mul_le_mul hw (abs_letterContrast_le_one hb d a) (abs_nonneg _) zero_le_one)
    have h := add_le_add_right (abs_le.mp hprod).1 1
    simpa only [add_neg_cancel] using h
  sum_eq_one := by
    have hb' : (b : ℝ) ≠ 0 := by exact_mod_cast (show b ≠ 0 by omega)
    rw [← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum, sum_letterContrast hb d,
      mul_zero, add_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one, div_self hb']

/-- The biased law has the prescribed mass formula at each letter. -/
@[simp] theorem biasedLetterDistribution_prob {b : ℕ} (hb : 2 ≤ b) (d : Fin b)
    (w : ℝ) (hw : |w| ≤ 1) (a : Fin b) :
    (biasedLetterDistribution hb d w hw).prob a =
      (1 + w * letterContrast d a) / (b : ℝ) :=
  rfl

/-- The joint indicator on distinct coordinate labels has expectation equal
to the product of the prescribed masses, including the empty pattern. -/
theorem integral_letterPattern {b : ℕ} {I : Type*} [Fintype I]
    (P : ℕ → LetterDistribution b) (e : I ↪ ℕ) (v : I → Fin b) :
    (∫ ω : ℕ → Fin b, (if ∀ i, ω (e i) = v i then (1 : ℝ) else 0)
      ∂(Measure.infinitePi fun n => Kamae1973.letterMeasure (P n))) =
      ∏ i, (P (e i)).prob (v i) := by
  classical
  let s := (Finset.univ : Finset I).map e
  let E : Set (ℕ → Fin b) := {ω | ∀ i, ω (e i) = v i}
  let U (k : ℕ) : Set (Fin b) :=
    if h : ∃ i, e i = k then {v (Classical.choose h)} else Set.univ
  have hU (i : I) : U (e i) = {v i} := by
    have he : ∃ j, e j = e i := ⟨i, rfl⟩
    have hi := e.injective (Classical.choose_spec he)
    unfold U
    rw [dite_eq_left he, hi]
  have hE : E = Set.pi (s : Set ℕ) U := by
    ext ω
    change (∀ i, ω (e i) = v i) ↔ ∀ k ∈ (s : Set ℕ), ω k ∈ U k
    constructor
    · intro h k hk
      obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp (show k ∈ s from hk)
      rw [hU, Set.mem_singleton_iff]
      exact h i
    · intro h i
      have hi : e i ∈ s := Finset.mem_map.mpr ⟨i, Finset.mem_univ _, rfl⟩
      have hmem := h (e i) hi
      rwa [hU, Set.mem_singleton_iff] at hmem
  have hmeas : MeasurableSet E := by
    rw [hE]
    exact MeasurableSet.pi s.countable_toSet (fun k _ => (U k).to_countable.measurableSet)
  let μ := Measure.infinitePi (fun n => Kamae1973.letterMeasure (P n))
  have hind :
      (fun ω : ℕ → Fin b => if ∀ i, ω (e i) = v i then (1 : ℝ) else 0) =
        E.indicator (1 : (ℕ → Fin b) → ℝ) := by
    funext ω
    simp only [Set.indicator_apply, E, Set.mem_ofPred_eq, Pi.one_apply]
  change (∫ ω : ℕ → Fin b, (if ∀ i, ω (e i) = v i then (1 : ℝ) else 0) ∂μ) = _
  rw [hind, integral_indicator_one hmeas, measureReal_def, hE]
  unfold μ
  rw [Measure.infinitePi_pi _ (fun k _ => (U k).to_countable.measurableSet)]
  unfold s
  rw [Finset.prod_map, ENNReal.toReal_prod]
  simp only [hU, Kamae1973.letterMeasure_singleton, ENNReal.toReal_ofReal
    ((P _).nonneg _)]

end

end Agafonov.Algthermo.Affine
