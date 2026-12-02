import Agafonov.Algthermo.SelectionOrder
import Agafonov.Kamae1973.SelectorCounting
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring

/-!
# Elementary consequences of affine null-kernel tests

A null kernel has vanishing one-coordinate averages. Constant rescaling
preserves every finite affine-product test. These are elementary consequences
of the kernel definition in the Kamae–Weiss null-kernel characterization,
Lemma N.
-/

namespace Agafonov.Algthermo

open Filter Topology
open scoped BigOperators

noncomputable section

/-- The zero function satisfies every finite affine-product test. -/
theorem nullKernelZero (h : Option ℕ) :
    NullKernel h (fun _ => (0 : ℝ)) := by
  constructor
  · refine ⟨0, ?_⟩
    intro t
    simp
  · intro r hr f _hf _hslopes
    have hprod (t : ℕ) :
        (∏ i : Fin r, (fun _ : ℕ => (0 : ℝ)) ((f i).cell t)) = 0 := by
      apply Finset.prod_eq_zero (Finset.mem_univ (⟨0, hr⟩ : Fin r))
      rfl
    have hfun :
        (fun N : ℕ =>
          (∑ t ∈ Finset.range N,
            ∏ i : Fin r, (fun _ : ℕ => (0 : ℝ)) ((f i).cell t)) /
              (N : ℝ)) = fun _ => (0 : ℝ) := by
      funext N
      have hsum :
          (∑ t ∈ Finset.range N,
            ∏ i : Fin r, (fun _ : ℕ => (0 : ℝ)) ((f i).cell t)) = 0 := by
        apply Finset.sum_eq_zero
        intro t _ht
        exact hprod t
      simp only [hsum, zero_div]
    rw [hfun]
    exact tendsto_const_nhds

/-- The affine single-cell test forces zero Cesàro mean. -/
theorem nullKernelMean {h : Option ℕ} {v : ℕ → ℝ}
    (hv : NullKernel h v) (hh : ∀ j ∈ h, 0 < j) :
    Tendsto (fun N : ℕ => (∑ t ∈ Finset.range N, v t) / (N : ℝ))
      atTop (𝓝 0) := by
  let f : Fin 1 → AffineForm := fun _ => ⟨1, by decide, 0⟩
  have hf : Function.Injective f := by
    intro i j _
    exact Subsingleton.elim i j
  have hs : ∀ j ∈ h,
      (Finset.univ.image (fun i : Fin 1 => (f i).slope)).card ≤ j := by
    intro j hj
    have hcard :
        (Finset.univ.image (fun i : Fin 1 => (f i).slope)).card = 1 := by
      simp [f]
    rw [hcard]
    have hjpos := hh j hj
    omega
  have hprod (t : ℕ) :
      (∏ i : Fin 1, v ((f i).cell t)) = v t := by
    simp [f, AffineForm.cell]
  simpa only [hprod] using hv.2 1 (by decide) f hf hs

/-- A fixed scalar does not change the vanishing of affine-product means. -/
theorem nullKernelScale {h : Option ℕ} {v : ℕ → ℝ}
    (hv : NullKernel h v) (a : ℝ) :
    NullKernel h (fun t => a * v t) := by
  obtain ⟨⟨C, hC⟩, htests⟩ := hv
  constructor
  · refine ⟨|a| * C, ?_⟩
    intro t
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hC t) (abs_nonneg a)
  · intro r hr f hf hs
    have hprod (t : ℕ) :
        (∏ i : Fin r, a * v ((f i).cell t)) =
          a ^ r * (∏ i : Fin r, v ((f i).cell t)) := by
      rw [Finset.prod_mul_distrib]
      simp
    have heq (N : ℕ) :
        (∑ t ∈ Finset.range N,
          ∏ i : Fin r, a * v ((f i).cell t)) / (N : ℝ) =
        a ^ r * ((∑ t ∈ Finset.range N,
          ∏ i : Fin r, v ((f i).cell t)) / (N : ℝ)) := by
      simp_rw [hprod]
      rw [← Finset.mul_sum]
      ring
    have hfun :
        (fun N : ℕ => (∑ t ∈ Finset.range N,
          ∏ i : Fin r, a * v ((f i).cell t)) / (N : ℝ)) =
        (fun N : ℕ => a ^ r * ((∑ t ∈ Finset.range N,
          ∏ i : Fin r, v ((f i).cell t)) / (N : ℝ))) := by
      funext N
      exact heq N
    rw [hfun]
    simpa using (htests r hr f hf hs).const_mul (a ^ r)

/-- Positive rescaling makes any bounded null kernel bounded by one. -/
theorem nullKernelNormalization {h : Option ℕ} {v : ℕ → ℝ}
    (hv : NullKernel h v) :
    ∃ a : ℝ, 0 < a ∧ NullKernel h (fun t => a * v t) ∧
      ∀ t, |a * v t| ≤ 1 := by
  obtain ⟨C, hC⟩ := hv.1
  have hcpos : 0 < max (1 : ℝ) C :=
    lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let a : ℝ := (max (1 : ℝ) C)⁻¹
  have ha : 0 < a := inv_pos.mpr hcpos
  refine ⟨a, ha, nullKernelScale hv a, ?_⟩
  intro t
  rw [abs_mul, abs_of_pos ha]
  calc
    a * |v t| ≤ a * max (1 : ℝ) C :=
      mul_le_mul_of_nonneg_left ((hC t).trans (le_max_right _ _)) ha.le
    _ = 1 := by
      dsimp [a]
      exact inv_mul_cancel₀ hcpos.ne'

/-- Unrestricted finite-family tests imply every fixed finite-order test. -/
theorem nullKernelFiniteOfAll {v : ℕ → ℝ}
    (hv : NullKernel none v) (j : ℕ) :
    NullKernel (some j) v := by
  refine ⟨hv.1, ?_⟩
  intro r hr f hf _hs
  apply hv.2 r hr f hf
  intro k hk
  simp at hk

/-- Any positive order includes the one-slope tests. -/
private theorem oneOrderOfValid (h : Option ℕ) (hh : ∀ j ∈ h, 0 < j)
    {b : ℕ} {x : ℕ → Fin b} (hx : AtOrder h x) :
    JointNormal 1 x := by
  cases h with
  | none =>
      exact hx 1 (by decide)
  | some k =>
      have hk : 0 < k := hh k (by simp)
      intro r hr hrone slopes hpositive hmono offsets words hwords
      exact hx r hr (by omega) slopes hpositive hmono offsets words hwords

/-- The identity enumerator preserves ordinary output normality. -/
theorem preservesOrderIdentity (h : Option ℕ)
    (hh : ∀ j ∈ h, 0 < j) :
    PreservesOrder (fun n : ℕ => n) h (some 1) := by
  intro b _hb x hx
  change JointNormal 1 x
  exact oneOrderOfValid h hh hx

/-- A constant range mask has no correlation with a null kernel. -/
theorem notBiasedKernelIdentity (h : Option ℕ)
    (hh : ∀ j ∈ h, 0 < j) :
    ¬ BiasedKernel (fun n : ℕ => n) h := by
  rintro ⟨v, hv, D, _hD, G, hpos⟩
  let a : ℝ := G (fun _ : Fin D => true)
  have hvalue (t : ℕ) :
      G (fun i : Fin D =>
        Kamae1973.rangeIndicator (fun n : ℕ => n) (t + i)) = a := by
    change G (fun i : Fin D =>
      Kamae1973.rangeIndicator (fun n : ℕ => n) (t + i)) =
      G (fun _ : Fin D => true)
    congr 1
    funext i
    exact (Kamae1973.rangeIndicator_eq_true_iff _ _).2 ⟨t + i, rfl⟩
  have havg (N : ℕ) :
      (∑ t ∈ Finset.range N,
        v t * G (fun i : Fin D =>
          Kamae1973.rangeIndicator (fun n : ℕ => n) (t + i))) /
          (N : ℝ) =
      a * ((∑ t ∈ Finset.range N, v t) / (N : ℝ)) := by
    simp_rw [hvalue]
    rw [← Finset.sum_mul]
    ring
  have hfun :
      (fun N : ℕ => (∑ t ∈ Finset.range N,
        v t * G (fun i : Fin D =>
          Kamae1973.rangeIndicator (fun n : ℕ => n) (t + i))) /
          (N : ℝ)) =
      (fun N : ℕ => a * ((∑ t ∈ Finset.range N, v t) / (N : ℝ))) := by
    funext N
    exact havg N
  have hcor :
      Tendsto (fun N : ℕ => (∑ t ∈ Finset.range N,
        v t * G (fun i : Fin D =>
          Kamae1973.rangeIndicator (fun n : ℕ => n) (t + i))) /
          (N : ℝ)) atTop (𝓝 0) := by
    rw [hfun]
    simpa using (nullKernelMean hv hh).const_mul a
  have habs :
      Tendsto (fun N : ℕ => |(∑ t ∈ Finset.range N,
        v t * G (fun i : Fin D =>
          Kamae1973.rangeIndicator (fun n : ℕ => n) (t + i))) /
          (N : ℝ)|) atTop (𝓝 0) := by
    simpa using hcor.abs
  have hzero := habs.limsup_eq
  rw [hzero] at hpos
  exact (lt_irrefl (0 : ℝ)) hpos

end

end Agafonov.Algthermo

#print axioms Agafonov.Algthermo.nullKernelZero
#print axioms Agafonov.Algthermo.nullKernelMean
#print axioms Agafonov.Algthermo.nullKernelScale
#print axioms Agafonov.Algthermo.nullKernelNormalization
#print axioms Agafonov.Algthermo.nullKernelFiniteOfAll
#print axioms Agafonov.Algthermo.preservesOrderIdentity
#print axioms Agafonov.Algthermo.notBiasedKernelIdentity
