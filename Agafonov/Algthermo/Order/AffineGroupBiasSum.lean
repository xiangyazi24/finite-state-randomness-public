module
public import Agafonov.Algthermo.Order.RankPatchClock
public import Agafonov.Algthermo.NullKernelProgressions
@[expose] public section

/-!
# Reindexing the affine group bias by selected ranks

Item 7, Theorem P compares the kernel correlation at the chart
parameter cutoff to the output average at the corresponding physical
anchor cutoff.
-/

namespace Agafonov.Algthermo.Order

open Agafonov.Algthermo Agafonov.Kamae1973 Filter Topology
open scoped BigOperators Classical

noncomputable section

/-- The sum of the effective-anchor kernel over selected ranks is its
sum over the chart parameter at the corresponding cutoff. -/
theorem affineGroup_bias_sum {e : ℕ → ℕ} (he : StrictMono e)
    {r D : ℕ} (hD : 0 < D) (p : RankPatch r) (f : Fin r → AffineForm)
    (v : ℕ → ℝ) (N : ℕ) :
    let T := rangeOneCount e (D*N+p.residue)
    (∑ t ∈ Finset.range T, let n := (e t - p.residue) / D
      if e t = D*n+p.residue ∧ p.effective D e f n then v n else 0) =
      ∑ n ∈ Finset.range N, if p.effective D e f n then v n else 0 := by
  dsimp only
  let A (n : ℕ) := D*n+p.residue
  let nAt (t : ℕ) := (e t - p.residue) / D
  let T := rangeOneCount e (A N)
  let V := (Finset.range N).filter (p.effective D e f)
  let U := (Finset.range T).filter (fun t => e t = A (nAt t) ∧ p.effective D e f (nAt t))
  have hA : StrictMono A := fun _ _ h => Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_left h hD) _
  have Hinv {t n : ℕ} (h : e t = A n) : nAt t = n := by
    dsimp only [nAt, A] at *
    rw [h, Nat.add_sub_cancel, Nat.mul_div_cancel_left _ hD]
  have Hrank {t n : ℕ} (h : e t = A n) : rangeOneCount e (A n) = t :=
    (congrArg (rangeOneCount e) h.symm).trans (rangeIndicator_count_below he t)
  change (∑ t ∈ Finset.range T, if e t = A (nAt t) ∧ p.effective D e f (nAt t) then v (nAt t) else 0) = _
  rw [← Finset.sum_filter, ← Finset.sum_filter]
  symm
  change (∑ n ∈ V, v n) = ∑ t ∈ U, v (nAt t)
  apply Finset.sum_bij (fun n _ => rangeOneCount e (A n))
  · intro n hn
    obtain ⟨hn, H⟩ := Finset.mem_filter.mp hn
    obtain ⟨t, ht⟩ := (rangeIndicator_eq_true_iff _ _).mp H.1
    change e t = A n at ht
    have hlt : t < T := ((selectedRange_arbitrary_cutoff he (A N)).2.1 t).mp
      (ht.symm ▸ hA (Finset.mem_range.mp hn))
    have hs := Hinv ht
    rw [Hrank ht]
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, by simpa only [hs] using And.intro ht H⟩
  · intro n hn m hm h
    obtain ⟨t, ht⟩ := (rangeIndicator_eq_true_iff _ _).mp (Finset.mem_filter.mp hn).2.1
    obtain ⟨u, hu⟩ := (rangeIndicator_eq_true_iff _ _).mp (Finset.mem_filter.mp hm).2.1
    change e t = A n at ht
    change e u = A m at hu
    change rangeOneCount e (A n) = rangeOneCount e (A m) at h
    have htu := (Hrank ht).symm.trans (h.trans (Hrank hu))
    exact hA.injective (ht.symm.trans ((congrArg e htu).trans hu))
  · intro t ht
    obtain ⟨ht, ha, heff⟩ := Finset.mem_filter.mp ht
    have hh : A (nAt t) < A N := ha ▸ (((selectedRange_arbitrary_cutoff he (A N)).2.1 t).mpr
      (Finset.mem_range.mp ht))
    refine ⟨nAt t, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hA.lt_iff_lt.mp hh), heff⟩, ?_⟩
    exact Hrank ha
  · intro n hn
    obtain ⟨t, ht⟩ := (rangeIndicator_eq_true_iff _ _).mp (Finset.mem_filter.mp hn).2.1
    change e t = A n at ht
    rw [Hrank ht, Hinv ht]

/-- A cofinal cutoff with bounded ratio to its parameter preserves
vanishing means after changing the denominator to the parameter. -/
theorem vanishing_average_at_bounded_cutoff {M : ℕ → ℕ} {E : ℕ → ℝ}
    (hM : Tendsto M atTop atTop) (C : ℝ)
    (hC : ∀ᶠ N : ℕ in atTop, (M N : ℝ) / N ≤ C)
    (hE : Tendsto (scalarCesaro E) atTop (𝓝 0)) :
    Tendsto (fun N => (∑ t ∈ Finset.range (M N), E t) / (N : ℝ)) atTop (𝓝 0) := by
  let U (N : ℕ) := |scalarCesaro E (M N)| * C
  have hU : Tendsto U atTop (𝓝 0) := by
    simpa only [U, Function.comp_apply, abs_zero, zero_mul] using (hE.comp hM).abs.mul_const C
  have habs : ∀ᶠ N : ℕ in atTop,
      |scalarCesaro E (M N) * ((M N : ℝ) / (N : ℝ))| ≤ U N := by
    filter_upwards [hC] with N hN
    have hratio : 0 ≤ (M N : ℝ) / (N : ℝ) :=
      div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    rw [abs_mul, abs_of_nonneg hratio]
    exact mul_le_mul_of_nonneg_left hN (abs_nonneg _)
  have H : Tendsto (fun N => scalarCesaro E (M N) * ((M N : ℝ) / (N : ℝ))) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa only [neg_zero] using hU.neg) hU
    · exact habs.mono fun _ h => (abs_le.mp h).1
    · exact habs.mono fun _ h => (abs_le.mp h).2
  apply H.congr'
  filter_upwards [hM.eventually (eventually_ge_atTop 1), eventually_ge_atTop 1] with N hm hn
  have hM' : (M N : ℝ) ≠ 0 := by exact_mod_cast (show M N ≠ 0 by omega)
  simp only [scalarCesaro]
  field_simp

end

end Agafonov.Algthermo.Order
