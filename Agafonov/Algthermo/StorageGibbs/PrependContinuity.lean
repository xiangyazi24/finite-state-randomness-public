module
public import Agafonov.Algthermo.StorageGibbs.CylinderEvents
public import Agafonov.Algthermo.StorageGibbs.GibbsTransfer
@[expose] public section

/-!
# Continuity of Gibbs prepend weights and the eigenfunction

The bounds in *Gibbs-generic likelihood ratios*, §2, express
continuity as vanishing oscillation on cylinders of increasing length.
-/

namespace Agafonov.Algthermo.StorageGibbs

open Algthermo Filter Topology
open scoped BigOperators

/-- Finite tuples have the discrete topology and depend continuously on a tape. -/
theorem continuous_prefixTuple {b : ℕ} (n : ℕ) : Continuous (prefixTuple (b := b) n) :=
  continuous_pi fun _ => continuous_apply _

/-- Every word cylinder is open and closed in the product topology. -/
theorem isClopen_wordCylinder {b : ℕ} (w : List (Fin b)) : IsClopen (wordCylinder w) := by
  rw [← List.ofFn_get w, wordCylinder_ofFn]
  have he : tupleEvent {w.get} = prefixTuple w.length ⁻¹' {w.get} := by
    ext x
    simp [tupleEvent]
  rw [he]
  exact ⟨isClosed_singleton.preimage (continuous_prefixTuple _),
    (isOpen_discrete _).preimage (continuous_prefixTuple _)⟩

/-- A bound on oscillation that vanishes on long cylinders suffices
for continuity of a function on the tape space. -/
theorem continuous_of_prefixOscillation {b : ℕ} (f : (ℕ → Fin b) → ℝ) (δ : ℕ → ℝ)
    (hδ : Tendsto δ atTop (𝓝 0))
    (h : ∀ n ≥ 1, ∀ x y, prefixList x n = prefixList y n → |f x-f y| ≤ δ n) :
    Continuous f := by
  apply continuous_iff_continuousAt.mpr
  intro x
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨n, hn, hsmall⟩ := ((eventually_ge_atTop (1 : ℕ)).and
    (hδ.eventually (gt_mem_nhds hε))).exists
  have hm : wordCylinder (prefixList x n) ∈ 𝓝 x :=
    (isClopen_wordCylinder _).2.mem_nhds (by simp [wordCylinder, prefix_length])
  filter_upwards [hm] with y hy
  have hy' : prefixList y n = prefixList x n := by
    simpa only [wordCylinder, Set.mem_ofPred_eq, prefix_length] using hy
  rw [Real.dist_eq]
  exact (h n hn y x hy').trans_lt hsmall

/-- Hölder variation on common finite prefixes implies continuity. -/
theorem continuous_of_holderVariation {b : ℕ} (φ : (ℕ → Fin b) → ℝ) (C θ : ℝ)
    (hθ : 0 < θ) (hθ₁ : θ < 1)
    (hvar : ∀ n : ℕ, 0 < n → ∀ x y, prefixList x n = prefixList y n →
      |φ x - φ y| ≤ C * θ^n) : Continuous φ := by
  apply continuous_of_prefixOscillation φ (fun n => C * θ^n)
  · simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one hθ.le hθ₁).const_mul C
  · exact fun n hn => hvar n (Nat.succ_le_iff.mp hn)

/-- The bounded positive eigenfunction with the multiplicative variation
bound is continuous on the full shift. -/
theorem continuous_of_prependDistortion {b : ℕ} (h : (ℕ → Fin b) → ℝ) (C θ K : ℝ)
    (hC : 0 ≤ C) (hθ : 0 < θ) (hθ₁ : θ < 1)
    (hupper : ∀ x, h x ≤ K)
    (hvar : ∀ n x y, prefixList x n = prefixList y n →
      h x ≤ Real.exp (C*(θ^n/(1-θ))) * h y) : Continuous h := by
  let D (n : ℕ) := Real.exp (C*(θ^n/(1-θ))) - 1
  have hpow : Tendsto (fun n : ℕ => θ^n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hθ.le hθ₁
  have harg : Tendsto (fun n : ℕ => C*(θ^n/(1-θ))) atTop (𝓝 0) := by
    simpa only [zero_div, mul_zero] using (hpow.div_const (1-θ)).const_mul C
  have hD₀ : Tendsto D atTop (𝓝 0) := by
    simpa only [D, Function.comp_apply, Real.exp_zero, sub_self] using
      ((Real.continuous_exp.tendsto (0 : ℝ)).comp harg).sub_const 1
  apply continuous_of_prefixOscillation h (fun n => K * D n)
  · simpa only [mul_zero] using hD₀.const_mul K
  · intro n _ x y hxy
    have hDn : 0 ≤ D n := by
      apply sub_nonneg.mpr
      calc
        1 = Real.exp 0 := Real.exp_zero.symm
        _ ≤ Real.exp (C*(θ^n/(1-θ))) :=
          Real.exp_le_exp.mpr (mul_nonneg hC (div_nonneg (pow_nonneg hθ.le _) (by linarith)))
    have hb (u v : ℕ → Fin b) (huv : prefixList u n = prefixList v n) :
        h u - h v ≤ K * D n := by
      have hu := hvar n u v huv
      have hv := mul_le_mul_of_nonneg_right (hupper v) hDn
      dsimp [D] at hv ⊢
      linarith only [hu,hv]
    exact abs_le.mpr ⟨by linarith only [hb y x hxy.symm], hb x y hxy⟩

/-- Prepending any fixed word is a continuous map of tapes. -/
theorem continuous_prependTape {b : ℕ} (u : List (Fin b)) :
    Continuous (prependTape u) := by
  apply continuous_pi
  intro i
  unfold prependTape
  split
  · exact continuous_const
  · exact continuous_apply _

/-- The shift is continuous in the product topology. -/
theorem continuous_tapeShift {b : ℕ} (n : ℕ) : Continuous (tapeShift (b := b) n) :=
  continuous_pi fun _ => continuous_apply _

/-- The normalized weight is continuous whenever the potential is continuous. -/
theorem continuous_prependWeight {b : ℕ} (φ : (ℕ → Fin b) → ℝ)
    (hφ : Continuous φ) (p : ℝ) (u : List (Fin b)) :
    Continuous (prependWeight φ p u) := by
  unfold prependWeight
  apply Real.continuous_exp.comp
  apply Continuous.sub _ continuous_const
  exact continuous_finsetSum _ (fun i _ =>
    hφ.comp ((continuous_tapeShift i).comp (continuous_prependTape u)))

end Agafonov.Algthermo.StorageGibbs
