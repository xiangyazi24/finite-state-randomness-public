module
public import Agafonov.Algthermo.AffineTestGambling
public import Agafonov.Algthermo.NullKernelBlockTests
public import Agafonov.Algthermo.NullKernelGroupLaw
@[expose] public section

/-!
# Output dimension from affine parity bias

In the head-product sharpness argument (Selection-based multi-head
Kamae–Weiss, §3.10.1), a positive limiting parity on the output's
sampling tracks gives a failed joint affine test and an exponential
gambler at the output head count.
-/

namespace Agafonov.Algthermo.Heads

open Algthermo Filter Multihead Topology
open scoped BigOperators

/-- Under joint normality, a single-letter parity sampled along distinct
positive affine slopes has zero limiting mean. -/
theorem affine_parity_tendsto_zero {r : ℕ} (hr : 0 < r) (y : ℕ → Fin 2)
    (hjoint : JointNormal r y) (a b : Fin r → ℕ) (ha : ∀ i, 0 < a i)
    (has : StrictMono a) :
    Tendsto (scalarCesaro (fun n => kernelGroupParity (fun i => y (a i * n + b i))))
      atTop (𝓝 0) := by
  apply scalarCesaro_uniform_centered _ _ (((2 : ℝ)^r)⁻¹) _ (kernelGroupParity_sum hr)
  intro v
  let w : Fin r → List (Fin 2) := fun i => [v i]
  have hw : ∀ i, w i ≠ [] := fun i => List.cons_ne_nil (v i) []
  have H := hjoint r hr le_rfl a ha has (fun i => (b i : ℤ)) w hw
  have hpred : (fun t : ℕ => ∀ i, ∃ n : ℕ,
      (n : ℤ) = (a i : ℤ) * (t : ℤ) + (b i : ℤ) ∧
        prefixList (fun j => y (n + j)) (w i).length = w i) =
      (fun t => (fun i => y (a i * t + b i)) = v) := by
    funext t
    apply propext
    constructor
    · intro h
      funext i
      obtain ⟨n, hn, hv⟩ := h i
      have hn' : n = a i * t + b i := by exact_mod_cast hn
      simpa [w, prefixList, hn'] using hv
    · intro h i
      refine ⟨a i * t + b i, by push_cast; rfl, ?_⟩
      simpa [w, prefixList] using congrFun h i
  rw [hpred] at H
  simpa [w] using H

/-- A nonzero limiting affine parity creates an adaptive dimension drop at
that head count, by first obtaining an oblivious exponential winner. -/
theorem adim_lt_one_of_affine_parity {r : ℕ} (hr : 0 < r) (y : ℕ → Fin 2)
    (a b : Fin r → ℕ) (ha : ∀ i, 0 < a i) (has : StrictMono a)
    (c : ℝ) (hc : c ≠ 0)
    (hlim : Tendsto (scalarCesaro (fun n => kernelGroupParity (fun i => y (a i * n + b i))))
      atTop (𝓝 c)) : adim r {y} < 1 := by
  have hbad : ¬ JointNormal r y := by
    intro hj
    exact hc (tendsto_nhds_unique hlim (affine_parity_tendsto_zero hr y hj a b ha has))
  obtain ⟨t,q,G,hgain⟩ := affineGain_of_not_jointNormal (by decide) y hbad
  exact (adim_le_dimH (by decide) hr {y}).trans_lt
    (dimH_lt_one_of_exponentialGain (by decide) hr G y hgain)

end Agafonov.Algthermo.Heads
