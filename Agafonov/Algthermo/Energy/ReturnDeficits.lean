module
public import Agafonov.Algthermo.Energy.ReturnCode
public import Agafonov.Algthermo.NegativePressureTests
@[expose] public section

/-!
# Energy deficits on return concatenations

The deficit argument in §4 of *Partition functions of finite-state energies
and loss of normality*. Repetition amplifies a deficit even when appending
a marker prefix is required.
-/

namespace Agafonov.Algthermo.Energy

open Algthermo
open scoped BigOperators

/-- A single violation of the intrinsic word bound gives arbitrarily
large deficits on words that are concatenations of returns. -/
theorem exists_returnConcatenation_deficit {b : ℕ}
    (A : List (Fin b) → ℝ) (hA : IsWordEnergy A)
    {v : List (Fin b)} (hv : v ≠ []) (u : List (Fin b))
    (hu : A u < uniformMeanEnergy A * u.length) (R : ℝ) :
    ∃ Y : List (List (Fin b)), Y ≠ [] ∧ (∀ y ∈ Y, FirstReturnWord v y) ∧
      A Y.flatten < uniformMeanEnergy A * Y.flatten.length - R := by
  let m := uniformMeanEnergy A
  let D := m * (u.length : ℝ) - A u
  obtain ⟨C, hC⟩ := hA.2.2
  let B := max C 0 + |m|
  have hB : 0 ≤ B := add_nonneg (le_max_right _ _) (abs_nonneg _)
  have hD : 0 < D := sub_pos.mpr hu
  obtain ⟨n, hn⟩ := exists_nat_gt ((R + B * v.length) / D)
  have hstrong : R + B * v.length < (n : ℝ) * D := (div_lt_iff₀ hD).mp hn
  let w := repeatedEnergyWord u n
  obtain ⟨e, Y, _, hev, hYn, hY, hwe⟩ := firstReturn_bounded_extension hv w
  refine ⟨Y, hYn, hY, ?_⟩
  have he_len : (e.length : ℝ) ≤ v.length := by
    exact_mod_cast hev.length_le
  have he : A e - m * e.length ≤ B * v.length := by
    calc
      _ ≤ max C 0 * e.length + |m| * e.length := by
        have ha : A e ≤ max C 0 * e.length :=
          (le_abs_self _).trans ((hC e).trans (mul_le_mul_of_nonneg_right
            (le_max_left _ _) (by positivity)))
        have hm : -m * e.length ≤ |m| * e.length :=
          mul_le_mul_of_nonneg_right (neg_le_abs _) (by positivity)
        rw [sub_eq_add_neg, ← neg_mul]
        exact add_le_add ha hm
      _ = B * e.length := (add_mul _ _ _).symm
      _ ≤ B * v.length := mul_le_mul_of_nonneg_left he_len hB
  have hw : A w - m * w.length ≤ -(n : ℝ) * D := by
    have hlen : (w.length : ℝ) = (n : ℝ) * u.length := by
      exact_mod_cast repeatedEnergyWord_length u n
    have hpow : A w ≤ (n : ℝ) * A u := repeatedEnergyWord_energy_le A hA u n
    rw [hlen]
    calc
      _ ≤ (n : ℝ) * A u - m * ((n : ℝ) * u.length) := sub_le_sub_right hpow _
      _ = -(n : ℝ) * D := by dsimp only [D]; ring
  rw [hwe, List.length_append, Nat.cast_add]
  change A (w ++ e) < m * ((w.length : ℝ) + e.length) - R
  have htotal := sub_lt_sub_left hstrong (B * v.length)
  have hupper := add_le_add hw he
  have happ := hA.2.1 w e
  linarith

/-- A fixed-letter-length family of deficit return tuples inherits the
exponential mass bound from negative normality by unique decoding. -/
theorem negativeNormal_returnTuples {b : ℕ} (hb : 2 ≤ b)
    (A : List (Fin b) → ℝ) (hA : IsWordEnergy A)
    (β : ℝ) (hβ : β < 0) (hN : β ∈ normalTemperatures A)
    {v : List (Fin b)} (hv : v ≠ []) (k n : ℕ)
    (T : Finset (Fin k → {y : List (Fin b) // FirstReturnWord v y})) (D : ℝ)
    (hlen : ∀ Y ∈ T, ((List.ofFn fun i => (Y i).val).flatten).length = n)
    (hdef : ∀ Y ∈ T, A ((List.ofFn fun i => (Y i).val).flatten) ≤
      uniformMeanEnergy A * n - D) :
    (∑ Y ∈ T, ((b : ℝ) ^ ((List.ofFn fun i => (Y i).val).flatten).length)⁻¹) ≤
      (2 : ℝ) ^ (β * D) := by
  classical
  let L (Y : Fin k → {y : List (Fin b) // FirstReturnWord v y}) :=
    List.ofFn fun i => (Y i).val
  let f (Y : ↥T) : Fin n → Fin b :=
    fun j => (L Y.val).flatten.get (Fin.cast (hlen Y.val Y.property).symm j)
  have hf (Y : ↥T) : List.ofFn (f Y) = (L Y.val).flatten := by
    apply List.ext_get
    · simpa only [List.length_ofFn] using (hlen Y.val Y.property).symm
    · intro j hj hj'
      simp only [f, List.get_ofFn]
      congr
  have hinj : Function.Injective f := by
    intro Y Z h
    apply Subtype.ext
    have hl : L Y.val = L Z.val := by
      apply firstReturn_flatten_injective hv
      · intro y hy
        obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hy
        exact (Y.val i).property
      · intro y hy
        obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hy
        exact (Z.val i).property
      · rw [← hf Y, ← hf Z, h]
    funext i
    exact Subtype.ext (congrFun (List.ofFn_injective hl) i)
  let F := T.attach.map ⟨f, hinj⟩
  have hF : ∀ w ∈ F, A (List.ofFn w) ≤ uniformMeanEnergy A * n - D := by
    intro w hw
    obtain ⟨Y, _, rfl⟩ := Finset.mem_map.mp hw
    change A (List.ofFn (f Y)) ≤ _
    rw [hf]
    exact hdef Y.val Y.property
  have hcard : F.card = T.card := by simp [F]
  calc
    _ = ∑ _Y ∈ T, ((b : ℝ) ^ n)⁻¹ :=
      Finset.sum_congr rfl (fun Y hY => by rw [hlen Y hY])
    _ = (F.card : ℝ) / (b : ℝ) ^ n := by
      rw [Finset.sum_const, nsmul_eq_mul, hcard, div_eq_mul_inv]
    _ ≤ _ := negativeNormal_deficitFamily hb A hA β hβ hN n F D hF

/-- Summing over a finite range of letter lengths costs at most the
number of lengths in the range. -/
theorem negativeNormal_returnTuples_lengthRange {b : ℕ} (hb : 2 ≤ b)
    (A : List (Fin b) → ℝ) (hA : IsWordEnergy A)
    (β : ℝ) (hβ : β < 0) (hN : β ∈ normalTemperatures A)
    {v : List (Fin b)} (hv : v ≠ []) (k B : ℕ)
    (T : Finset (Fin k → {y : List (Fin b) // FirstReturnWord v y})) (D : ℝ)
    (hlen : ∀ Y ∈ T, ((List.ofFn fun i => (Y i).val).flatten).length ≤ B)
    (hdef : ∀ Y ∈ T, let w := (List.ofFn fun i => (Y i).val).flatten
      A w ≤ uniformMeanEnergy A * w.length - D) :
    (∑ Y ∈ T, ((b : ℝ) ^ ((List.ofFn fun i => (Y i).val).flatten).length)⁻¹) ≤
      ((B + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (β * D) := by
  classical
  let L (Y : Fin k → {y : List (Fin b) // FirstReturnWord v y}) :=
    ((List.ofFn fun i => (Y i).val).flatten).length
  let q (Y : Fin k → {y : List (Fin b) // FirstReturnWord v y}) := ((b : ℝ) ^ L Y)⁻¹
  have hsum : (∑ Y ∈ T, q Y) =
      ∑ n ∈ Finset.range (B + 1), ∑ Y ∈ T.filter (fun Y => L Y = n), q Y := by
    simp only [Finset.sum_filter]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro Y hY
    rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_range.mpr (Nat.lt_succ_of_le (hlen Y hY)))]
  calc
    _ = ∑ n ∈ Finset.range (B + 1), ∑ Y ∈ T.filter (fun Y => L Y = n), q Y := hsum
    _ ≤ ∑ _n ∈ Finset.range (B + 1), (2 : ℝ)^(β * D) := by
      apply Finset.sum_le_sum
      intro n _
      apply negativeNormal_returnTuples hb A hA β hβ hN hv k n _ D
      · intro Y hY
        exact (Finset.mem_filter.mp hY).2
      · intro Y hY
        obtain ⟨hYT, hYL⟩ := Finset.mem_filter.mp hY
        have hh := hdef Y hYT
        change A (List.ofFn fun i => (Y i).val).flatten ≤ uniformMeanEnergy A * L Y - D at hh
        rwa [hYL] at hh
    _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

end Agafonov.Algthermo.Energy
