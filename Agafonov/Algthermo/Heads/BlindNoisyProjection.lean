module
public import Agafonov.Algthermo.Heads.BlindNoisyWordLaw
public import Agafonov.Algthermo.Heads.BlindGuardAveraging
@[expose] public section

/-!
# Averaged noisy-copy mass for a prescribed target word

The fixed behavioral replay of the restricted blind separator
(§2.3) writes at specified guarded addresses. For a prescribed
target word, source qualification and any outside-source test
survive the center flips. Averaging its noisy-copy mass gives
the fair target-word mass times the original outside-source mass.
-/

namespace Agafonov.Algthermo.Heads

open Algthermo
open scoped BigOperators Classical

noncomputable section

private theorem blindSign_product_eq (a b : Fin 2) :
    bitSign a*bitSign b = kernelLetterSign a*kernelLetterSign b := by
  fin_cases a <;> fin_cases b <;> norm_num [bitSign,kernelLetterSign]

/-- The averaged noisy target likelihood preserves a joint
outside-source test at each prescribed target word. The
behavioral test and source centers may be chosen from that word. -/
theorem blindNoisyWord_average_guarded {L : ℕ} (η : ℝ) (w : List (Fin 2))
    (choice : (Fin L → Fin 2) → List (Fin 2) → Option (Fin 2))
    (T : Finset (Fin w.length)) (c : Fin w.length → Fin L) (gate : Fin w.length → Prop)
    (hmin : ∀ i ∈ T, 2 ≤ (c i).val) (hmax : ∀ i ∈ T, (c i).val+2 < L)
    (hspace : ∀ i ∈ T, ∀ j ∈ T, i ≠ j → (c i).val+5 ≤ (c j).val ∨ (c j).val+5 ≤ (c i).val)
    (hon : ∀ i ∈ T, ∀ x, choice x (w.take i.val) =
      if gate i ∧ blindFiniteQualified x (c i) then some (x (c i)) else none)
    (hoff : ∀ i ∉ T, ∀ x, choice x (w.take i.val) = none)
    (base : (Fin L → Fin 2) → ℝ)
    (hb : ∀ i ∈ T, ∀ x, base (blindSourceFlip (c i) x) = base x) :
    (∑ x : Fin L → Fin 2, base x * ∑ v : Fin w.length → Bool × Fin 2,
      (∏ i, blindNoiseWeight η (v i))*
      (if causalEmitWord (blindNoisyStep (choice x)) (finiteEmissionDraws v) w.length = w then 1 else 0)) =
      ((1/2 : ℝ)^w.length)*∑ x : Fin L → Fin 2, base x := by
  let p (x : Fin L → Fin 2) (i : Fin w.length) :=
    blindLikelihoodFactor η (choice x (w.take i.val)) w[i.val]
  let f (x : Fin L → Fin 2) (i : Fin w.length) :=
    1+(if gate i ∧ blindFiniteQualified x (c i) then η*kernelLetterSign (w[i.val]) else 0)*
      kernelLetterSign (x (c i))
  have he (x : Fin L → Fin 2) : (∏ i, p x i) = ∏ i ∈ T, f x i := by
    rw [← Finset.prod_subset (Finset.subset_univ T) (fun i _ hi => by simp [p,hoff i hi x,blindLikelihoodFactor])]
    apply Finset.prod_congr rfl
    intro i hi
    unfold p f
    rw [hon i hi]
    split
    · simp only [Option.elim_some,blindLikelihoodFactor, mul_assoc,blindSign_product_eq]
      ring
    · simp only [Option.elim_none,blindLikelihoodFactor,zero_mul,add_zero]
  calc
    _ = ((1/2 : ℝ)^w.length)*(∑ x : Fin L → Fin 2, base x*∏ i ∈ T, f x i) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x _
      rw [blindNoisyWord_mass]
      change base x*(((1/2 : ℝ)^w.length)*∏ i, p x i) = _
      rw [he]
      ac_rfl
    _ = _ := by
      exact congrArg (fun z => ((1/2 : ℝ)^w.length)*z)
        (blindGuard_average_likelihood T c hmin hmax hspace (fun i => w[i.val]) gate η base hb)

/-- Summing the mass of prescribed noisy words transfers any
finite target statistic that has the same pointwise averaged
mass as its fair counterpart. The outside-source statistic can
use a different center-invariant test at each target word. -/
theorem blindNoisyWord_sum_projection {L n : ℕ} (η : ℝ)
    (choice : (Fin L → Fin 2) → List (Fin 2) → Option (Fin 2))
    (stat : (Fin L → Fin 2) → List (Fin 2) → ℝ)
    (h : ∀ w : Fin n → Fin 2,
      (∑ x : Fin L → Fin 2, stat x (List.ofFn w)*∑ v : Fin n → Bool × Fin 2,
        (∏ i, blindNoiseWeight η (v i))*
          (if causalEmitWord (blindNoisyStep (choice x)) (finiteEmissionDraws v) n = List.ofFn w then 1 else 0)) =
        ((1/2 : ℝ)^n)*∑ x : Fin L → Fin 2, stat x (List.ofFn w)) :
    (∑ x : Fin L → Fin 2, ∑ v : Fin n → Bool × Fin 2,
      (∏ i, blindNoiseWeight η (v i))*
        stat x (causalEmitWord (blindNoisyStep (choice x)) (finiteEmissionDraws v) n)) =
      ((1/2 : ℝ)^n)*∑ w : Fin n → Fin 2, ∑ x : Fin L → Fin 2, stat x (List.ofFn w) := by
  let E (x : Fin L → Fin 2) (v : Fin n → Bool × Fin 2) :=
    causalEmitWord (blindNoisyStep (choice x)) (finiteEmissionDraws v) n
  let p (v : Fin n → Bool × Fin 2) := ∏ i, blindNoiseWeight η (v i)
  have he (x : Fin L → Fin 2) (v : Fin n → Bool × Fin 2) :
      stat x (E x v) = ∑ w : Fin n → Fin 2,
        if E x v = List.ofFn w then stat x (List.ofFn w) else 0 := by
    have hl : (E x v).length = n := causalEmitWord_length _ _ _
    let w₀ (i : Fin n) := (E x v)[i.val]'(hl.symm ▸ i.isLt)
    have hw : List.ofFn w₀ = E x v := by
      apply List.ext_getElem (by simpa only [List.length_ofFn] using hl.symm)
      intro i hi hi'
      simp only [List.getElem_ofFn,w₀]
    rw [← hw]
    have hiff (w : Fin n → Fin 2) : List.ofFn w₀ = List.ofFn w ↔ w = w₀ := by
      constructor
      · intro hh
        funext i
        have H := congrArg (fun l : List (Fin 2) => l[i.val]?) hh
        simpa [List.getElem?_ofFn, i.isLt,eq_comm] using H
      · rintro rfl
        rfl
    simp only [hiff,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  calc
    _ = ∑ w : Fin n → Fin 2, ∑ x : Fin L → Fin 2,
        stat x (List.ofFn w)*∑ v : Fin n → Bool × Fin 2, p v*(if E x v = List.ofFn w then 1 else 0) := by
      change (∑ x, ∑ v, p v*stat x (E x v)) = _
      simp_rw [he,Finset.mul_sum]
      let a (x : Fin L → Fin 2) (v : Fin n → Bool × Fin 2) (w : Fin n → Fin 2) :=
        p v*(if E x v = List.ofFn w then stat x (List.ofFn w) else 0)
      have hc (x : Fin L → Fin 2) : (∑ v, ∑ w, a x v w) = ∑ w, ∑ v, a x v w := Finset.sum_comm
      change (∑ x, ∑ v, ∑ w, a x v w) = _
      simp_rw [hc]
      rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin L → Fin 2)))]
      apply Finset.sum_congr rfl
      intro w _
      apply Finset.sum_congr rfl
      intro x _
      apply Finset.sum_congr rfl
      intro v _
      by_cases h : E x v = List.ofFn w <;> simp [a,h,mul_comm]
    _ = _ := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun w _ => h w)

end
end Agafonov.Algthermo.Heads
