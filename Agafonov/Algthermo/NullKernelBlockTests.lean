import Agafonov.Algthermo.NullKernelProgressions
import Agafonov.Algthermo.AffineTupleUniform
import Agafonov.Algthermo.SelectedWindowNormality
import Mathlib.Logic.Equiv.Prod

/-!
# Centered blocks on disjoint progressions

Sampling a centered block at starts spaced at least as far apart as
the offset window produces a scalar null kernel. In an affine product
test the distinct group addresses and within-group offsets give an
injective family of affine cells with the original slope budget.
-/

namespace Agafonov.Algthermo

open Filter Topology
open scoped BigOperators Classical

noncomputable section

/-- A centered finite statistic has zero limiting mean whenever
every assignment has the same limiting frequency. -/
theorem scalarCesaro_uniform_centered {C : Type*} [Fintype C]
    (y : ℕ → C) (F : C → ℝ) (p : ℝ)
    (hlaw : ∀ a : C, Tendsto (frequency (fun t => y t = a)) atTop (𝓝 p))
    (hcenter : (∑ a : C, F a) = 0) :
    Tendsto (scalarCesaro (fun t => F (y t))) atTop (𝓝 0) := by
  classical
  have hsum (N : ℕ) : (∑ t ∈ Finset.range N, F (y t)) =
      ∑ a : C, F a * (((Finset.range N).filter (fun t => y t = a)).card : ℝ) := by
    calc
      _ = ∑ a : C, ∑ t ∈ (Finset.range N).filter (fun t => y t = a), F a :=
        (Finset.sum_fiberwise_of_maps_to' (s := Finset.range N)
          (t := Finset.univ) (g := y) (fun _ _ => Finset.mem_univ _) F).symm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro a _
        simp only [Finset.sum_const, nsmul_eq_mul]
        exact mul_comm _ _
  have hmean (N : ℕ) :
      scalarCesaro (fun t => F (y t)) N =
        ∑ a : C, F a * frequency (fun t => y t = a) N := by
    unfold scalarCesaro
    rw [hsum, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro a _
    unfold frequency
    ring
  have H := tendsto_finsetSum (Finset.univ : Finset C)
    (fun a _ => (hlaw a).const_mul (F a))
  have hzero : (∑ a : C, F a * p) = 0 := by
    rw [← Finset.sum_mul, hcenter, zero_mul]
  rw [hzero] at H
  exact H.congr (fun N => (hmean N).symm)

/-- Sample a centered word test on disjoint translated offset groups. -/
def spacedBlockStatistic {b k L : ℕ} (P s : ℕ)
    (x : ℕ → Fin b) (w : Fin (k+1) → Fin b)
    (d : Fin (k+1) → Fin L) (m : ℕ) : ℝ :=
  centeredSourceWord w (fun j => x (m * P + s + (d j).val))

private theorem centeredWord_bound {b k : ℕ} (w a : Fin (k+1) → Fin b) :
    |centeredSourceWord w a| ≤ (b : ℝ)^(k+1)+1 := by
  let z : ℝ := if a = w then (b : ℝ)^(k+1) else 0
  have hz : 0 ≤ z ∧ z ≤ (b : ℝ)^(k+1) := by
    dsimp only [z]
    split_ifs
    · exact ⟨pow_nonneg (Nat.cast_nonneg _) _, le_rfl⟩
    · exact ⟨le_rfl, pow_nonneg (Nat.cast_nonneg _) _⟩
  change |z-1| ≤ _
  calc
    _ ≤ |z-0|+|(0 : ℝ)-1| := abs_sub_le z 0 1
    _ = z+1 := by rw [sub_zero, abs_of_nonneg hz.1]; norm_num
    _ ≤ _ := add_le_add hz.2 (le_refl (1 : ℝ))

/-- The product of the centered word tests on distinct groups
has zero mean under the uniform assignment law. -/
private theorem centeredGroupProduct_sum {b k r : ℕ}
    (hr : 0 < r) (w : Fin (k+1) → Fin b) :
    (∑ a : (Fin r × Fin (k+1)) → Fin b,
      ∏ i : Fin r, centeredSourceWord w (fun j => a (i,j))) = 0 := by
  let e := Equiv.curry (Fin r) (Fin (k+1)) (Fin b)
  calc
    _ = ∑ a : Fin r → (Fin (k+1) → Fin b),
        ∏ i : Fin r, centeredSourceWord w (a i) :=
      e.sum_comp (fun a : Fin r → (Fin (k+1) → Fin b) =>
        ∏ i : Fin r, centeredSourceWord w (a i))
    _ = ∏ _i : Fin r, ∑ a : Fin (k+1) → Fin b, centeredSourceWord w a :=
      (Fintype.prod_sum
        (fun (_i : Fin r) (a : Fin (k+1) → Fin b) =>
          centeredSourceWord w a)).symm
    _ = 0 := by
      apply Finset.prod_eq_zero (Finset.mem_univ (⟨0, hr⟩ : Fin r))
      exact centeredSourceWord_sum w

/-- Disjoint offset groups in a source of the specified affine
order give a scalar null kernel of that same order. -/
theorem nullKernel_spacedBlock {h : Option ℕ} {b k L : ℕ}
    (hb : 2 ≤ b) (x : ℕ → Fin b) (hx : AtOrder h x)
    (w : Fin (k+1) → Fin b) (d : Fin (k+1) → Fin L)
    (hd : Function.Injective d) (P s : ℕ) (hP : 0 < P) (hLP : L ≤ P) :
    NullKernel h (spacedBlockStatistic P s x w d) := by
  classical
  refine ⟨⟨(b : ℝ)^(k+1)+1,
    fun m => centeredWord_bound w (fun j => x (m * P + s + (d j).val))⟩, ?_⟩
  intro r hr f hf hs
  let A := Fin r × Fin (k+1)
  let slope (a : A) : ℕ := (f a.1).slope * P
  let offset (a : A) : ℤ :=
    (f a.1).offset * (P : ℤ) + (s : ℤ) + ((d a.2).val : ℤ)
  have hpositive (a : A) : 0 < slope a := Nat.mul_pos (f a.1).positive hP
  have hPI : (0 : ℤ) < P := by exact_mod_cast hP
  have hrem (a : A) : (offset a - (s : ℤ)) % (P : ℤ) = ((d a.2).val : ℤ) := by
    have he : offset a - (s : ℤ) =
        ((d a.2).val : ℤ) + (f a.1).offset * (P : ℤ) := by
      dsimp only [offset]
      ring
    have hdlt : ((d a.2).val : ℤ) < (P : ℤ) := by
      exact_mod_cast (d a.2).isLt.trans_le hLP
    rw [he, Int.add_mul_emod_self_right,
      Int.emod_eq_of_lt (Int.natCast_nonneg _) hdlt]
  have hinj : Function.Injective (fun a : A => (slope a, offset a)) := by
    intro a c hac
    have hsa : (f a.1).slope * P = (f c.1).slope * P := congrArg Prod.fst hac
    have hsl := Nat.mul_right_cancel hP hsa
    have hoc : offset a = offset c := congrArg Prod.snd hac
    have hdi : ((d a.2).val : ℤ) = ((d c.2).val : ℤ) := by
      calc
        _ = (offset a - (s : ℤ)) % (P : ℤ) := (hrem a).symm
        _ = (offset c - (s : ℤ)) % (P : ℤ) := by rw [hoc]
        _ = _ := hrem c
    have hidx : a.2 = c.2 := by
      apply hd
      apply Fin.ext
      exact_mod_cast hdi
    have hmul : (f a.1).offset * (P : ℤ) = (f c.1).offset * (P : ℤ) := by
      change (f a.1).offset * (P : ℤ) + (s : ℤ) + ((d a.2).val : ℤ) =
        (f c.1).offset * (P : ℤ) + (s : ℤ) + ((d c.2).val : ℤ) at hoc
      rw [hidx] at hoc
      exact add_right_cancel (add_right_cancel hoc)
    have hof : (f a.1).offset = (f c.1).offset := by
      apply (Int.mul_eq_mul_left_iff hPI.ne').mp
      simpa only [mul_comm (P : ℤ)] using hmul
    exact Prod.ext (hf (forms_eq_of_coordinates _ _ hsl hof)) hidx
  let S := (Finset.univ : Finset (Fin r)).image (fun i => (f i).slope)
  have hcard : ((Finset.univ : Finset A).image slope).card ≤ S.card := by
    calc
      _ ≤ (S.image (fun n : ℕ => n * P)).card := by
        apply Finset.card_le_card
        intro n hn
        obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hn
        exact Finset.mem_image.mpr ⟨(f a.1).slope,
          Finset.mem_image.mpr ⟨a.1, Finset.mem_univ _, rfl⟩, rfl⟩
      _ ≤ _ := Finset.card_image_le
  obtain ⟨H, hJ, hH⟩ : ∃ H : ℕ, JointNormal H x ∧ S.card ≤ H := by
    cases h with
    | none =>
        exact ⟨S.card+1, hx (S.card+1) (Nat.succ_pos _), Nat.le_succ _⟩
    | some H =>
        exact ⟨H, hx, hs H (by simp)⟩
  letI : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
  let y (t : ℕ) (a : A) : Fin b :=
    x (((slope a : ℤ) * (t : ℤ) + offset a).toNat)
  let F (a : A → Fin b) : ℝ :=
    ∏ i : Fin r, centeredSourceWord w (fun j => a (i,j))
  have hlaw (a : A → Fin b) :
      Tendsto (frequency (fun t => y t = a)) atTop
        (𝓝 (((b : ℝ)^Fintype.card A)⁻¹)) :=
    affine_tuple_uniform_of_grouped_words
      (zero_lt_one.trans_le (show 1 ≤ b by omega)) x hJ slope offset
      hpositive hinj (hcard.trans hH) a
  have hz : Tendsto (scalarCesaro (fun t => F (y t))) atTop (𝓝 0) :=
    scalarCesaro_uniform_centered y F _ hlaw (centeredGroupProduct_sum hr w)
  have hbase := eventually_nonnegative_slope_bases
    (fun i => (f i).slope) (fun i => (f i).offset) (fun i => (f i).positive)
  change Tendsto (scalarCesaro (fun t : ℕ =>
    ∏ i : Fin r, spacedBlockStatistic P s x w d ((f i).cell t))) atTop (𝓝 0)
  apply scalarCesaro_eventually_congr hz
  filter_upwards [hbase] with t ht
  apply Finset.prod_congr rfl
  intro i _
  unfold spacedBlockStatistic
  apply congrArg (centeredSourceWord w)
  funext j
  apply congrArg x
  have hc : ((f i).cell t : ℤ) = ((f i).slope : ℤ) * (t : ℤ) + (f i).offset :=
    Int.toNat_of_nonneg (ht i)
  have he : (slope (i,j) : ℤ) * (t : ℤ) + offset (i,j) =
      ((f i).cell t : ℤ) * (P : ℤ) + (s : ℤ) + ((d j).val : ℤ) := by
    rw [hc]
    dsimp only [slope, offset]
    push_cast
    ring
  have hn : 0 ≤ (slope (i,j) : ℤ) * (t : ℤ) + offset (i,j) := by
    rw [he]
    positivity
  have hcast : (((f i).cell t * P + s + (d j).val : ℕ) : ℤ) =
      ((f i).cell t : ℤ) * (P : ℤ) + (s : ℤ) + ((d j).val : ℤ) := by
    simp only [Nat.cast_add, Nat.cast_mul]
  exact Int.ofNat_inj.mp ((Int.toNat_of_nonneg hn).trans (he.trans hcast.symm))

end
end Agafonov.Algthermo

#print axioms Agafonov.Algthermo.scalarCesaro_uniform_centered
#print axioms Agafonov.Algthermo.nullKernel_spacedBlock
