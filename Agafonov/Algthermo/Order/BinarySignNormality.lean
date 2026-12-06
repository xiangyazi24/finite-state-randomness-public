module
public import Agafonov.Algthermo.NullKernelProgressions
public import Agafonov.Algthermo.NullKernelGroupLaw
public import Agafonov.UniformFrequency
@[expose] public section

/-!
# Binary normality from shifted sign moments

For item 7, Theorem 2, expanding a binary word indicator into products of
signs leaves just its constant term when all nonempty shifted moments vanish.
-/

namespace Agafonov.Algthermo.Order

open Agafonov.Algthermo Filter Topology
open scoped BigOperators

private theorem binary_sign_match (a b : Fin 2) :
    1 + kernelLetterSign b * kernelLetterSign a =
      if a = b then (2 : ℝ) else 0 := by
  have bitCases (i : Fin 2) : i = 0 ∨ i = 1 := by
    have hi := i.isLt
    by_cases h : i.val = 0
    · exact Or.inl (Fin.ext h)
    · exact Or.inr (Fin.ext (show i.val = 1 by omega))
  have h10 : (1 : Fin 2) ≠ 0 := by
    intro h
    have hv : (1 : ℕ) = 0 := congrArg Fin.val h
    omega
  rcases bitCases a with rfl | rfl <;> rcases bitCases b with rfl | rfl <;>
    norm_num [kernelLetterSign, h10, Ne.symm h10]

/-- A binary tape is normal if every nonempty product of distinct shifted
signs has Cesàro mean zero. -/
theorem normal_of_binary_sign_moments (x : ℕ → Fin 2)
    (hm : ∀ S : Finset ℕ, S.Nonempty →
      Tendsto (scalarCesaro (fun n => ∏ s ∈ S, kernelLetterSign (x (n + s))))
        atTop (𝓝 0)) : IsNormal x := by
  classical
  apply (isNormal_iff_all_word_frequencies (by omega : 0 < 2) x).mpr
  intro k w
  let U : Finset (Finset (Fin k)) := Finset.univ.powerset.erase ∅
  let V (S : Finset (Fin k)) (n : ℕ) : ℝ :=
    ∏ i ∈ S, kernelLetterSign (w i) * kernelLetterSign (x (n + i.val))
  have hterms (S : Finset (Fin k)) (hS : S ∈ U) :
      Tendsto (scalarCesaro (V S)) atTop (𝓝 0) := by
    let I := S.image (fun i : Fin k => i.val)
    let c := ∏ i ∈ S, kernelLetterSign (w i)
    have hSn : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr (Finset.mem_erase.mp hS).1
    obtain ⟨i, hi⟩ := hSn
    have hIn : I.Nonempty := ⟨i.val, Finset.mem_image_of_mem _ hi⟩
    have hfactor (n : ℕ) :
        V S n = c * ∏ s ∈ I, kernelLetterSign (x (n + s)) := by
      dsimp only [V, I, c]
      rw [Finset.prod_mul_distrib, Finset.prod_image (fun _ _ _ _ h => Fin.ext h)]
    have H := (hm I hIn).const_mul c
    rw [mul_zero] at H
    apply H.congr
    intro N
    simp only [scalarCesaro, hfactor, ← Finset.mul_sum]
    ring
  have hlim := tendsto_finsetSum U hterms
  simp only [Finset.sum_const_zero] at hlim
  have hlimit := (tendsto_const_nhds (x := (1 : ℝ))).add hlim
  rw [add_zero] at hlimit
  let W (n : ℕ) : ℝ := if (fun i : Fin k => x (n + i.val)) = w then 1 else 0
  have hprod (n : ℕ) :
      (∏ i : Fin k, (1 + kernelLetterSign (w i) * kernelLetterSign (x (n + i.val)))) =
        (2 : ℝ)^k * W n := by
    simp_rw [binary_sign_match]
    by_cases h : (fun i : Fin k => x (n + i.val)) = w
    · have he (i : Fin k) : x (n + i.val) = w i := congrFun h i
      simp [W, he]
    · have H : ∃ i : Fin k, x (n + i.val) ≠ w i := by
        by_contra! h'
        exact h (funext h')
      obtain ⟨i, hi⟩ := H
      dsimp only [W]
      rw [ite_eq_right h, mul_zero]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)
  have hexpand (n : ℕ) : 1 + ∑ S ∈ U, V S n = (2 : ℝ)^k * W n := by
    rw [← hprod, Finset.prod_one_add]
    rw [show (Finset.univ : Finset (Fin k)).powerset = insert ∅ U by
      exact (Finset.insert_erase (Finset.mem_powerset.mpr (Finset.empty_subset _))).symm,
      Finset.sum_insert (by simp [U]), Finset.prod_empty]
  have hcount (N : ℕ) :
      (∑ n ∈ Finset.range N, W n) = (blockCount x (List.ofFn w) N : ℝ) := by
    simpa only [W, prefixList, List.ofFn_inj, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true] using
      windowSum_eq_blockCounts x k N (fun l => if l = List.ofFn w then (1 : ℝ) else 0)
  have hsum (N : ℕ) :
      (∑ n ∈ Finset.range N, (1 + ∑ S ∈ U, V S n)) =
        (2 : ℝ)^k * (blockCount x (List.ofFn w) N : ℝ) := by
    simp_rw [hexpand]
    rw [← Finset.mul_sum, hcount]
  have havg (N : ℕ) :
      (∑ S ∈ U, scalarCesaro (V S) N) =
        (∑ n ∈ Finset.range N, ∑ S ∈ U, V S n) / (N : ℝ) := by
    unfold scalarCesaro
    rw [← Finset.sum_div, Finset.sum_comm]
  have hscaled : Tendsto (fun N : ℕ =>
      (2 : ℝ)^k * ((blockCount x (List.ofFn w) N : ℝ) / N)) atTop (𝓝 1) := by
    apply hlimit.congr'
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN
    have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
    change 1 + (∑ S ∈ U, scalarCesaro (V S) N) =
      (2 : ℝ)^k * ((blockCount x (List.ofFn w) N : ℝ) / N)
    rw [havg, ← mul_div_assoc, ← hsum, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul, mul_one, add_div, div_self hN']
  have H := hscaled.const_mul (((2 : ℝ)^k)⁻¹)
  rw [mul_one] at H
  have H' : Tendsto (fun N : ℕ => (blockCount x (List.ofFn w) N : ℝ) / N)
      atTop (𝓝 (((2 : ℝ)^k)⁻¹)) := by
    apply H.congr
    intro N
    have hk : (2 : ℝ)^k ≠ 0 := by positivity
    change (((2 : ℝ)^k)⁻¹) * ((2 : ℝ)^k * ((blockCount x (List.ofFn w) N : ℝ) / N)) = _
    rw [← mul_assoc, inv_mul_cancel₀ hk, one_mul]
  simpa only [Nat.cast_ofNat] using H'

end Agafonov.Algthermo.Order
