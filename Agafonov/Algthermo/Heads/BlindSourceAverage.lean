module
public import Agafonov.Algthermo.NullKernelGroupLaw
@[expose] public section

/-!
# Averaging the copied target likelihood over source centers

For the restricted blind separator (§2.3), prescribe a complete
target word and a behavioral entrance. The radius mask and the
four-flank tests are invariant under the individual source
center flips. Each neutral center removes its own likelihood
factor on averaging, even with an additional outside-source test.
-/

namespace Agafonov.Algthermo.Heads

open Algthermo
open scoped BigOperators

noncomputable section

/-- Flip one designated source-center coordinate of a binary word. -/
def blindSourceFlip {I : Type*} [DecidableEq I] (i : I) (x : I → Fin 2) (j : I) : Fin 2 :=
  if j = i then 1-x j else x j

private theorem blindSourceFlip_involutive {I : Type*} [DecidableEq I] (i : I) :
    Function.Involutive (blindSourceFlip i) := by
  intro x
  funext j
  by_cases h : j = i
  · have H (a : Fin 2) : 1-(1-a) = a := by fin_cases a <;> decide
    simpa only [blindSourceFlip,ite_eq_left h] using H (x j)
  · simp only [blindSourceFlip,ite_eq_right h]

private theorem blindSourceFlip_sign {I : Type*} [DecidableEq I] (i : I) (x : I → Fin 2) :
    kernelLetterSign (blindSourceFlip i x i) = -kernelLetterSign (x i) := by
  have H (a : Fin 2) : kernelLetterSign (1-a) = -kernelLetterSign a := by
    fin_cases a <;> norm_num [kernelLetterSign]
  simpa [blindSourceFlip] using H (x i)

private theorem blindSource_flip_sum_zero {I : Type*} [Fintype I] [DecidableEq I]
    (i : I) (f : (I → Fin 2) → ℝ) (hf : ∀ x, f (blindSourceFlip i x) = f x) :
    (∑ x : I → Fin 2, f x*kernelLetterSign (x i)) = 0 := by
  let e : (I → Fin 2) ≃ (I → Fin 2) := (blindSourceFlip_involutive i).toPerm _
  have he : (∑ x : I → Fin 2, f x*kernelLetterSign (x i)) =
      -(∑ x : I → Fin 2, f x*kernelLetterSign (x i)) := by
    calc
      _ = ∑ x : I → Fin 2, f (e x)*kernelLetterSign (e x i) :=
        (e.sum_comp (fun x => f x*kernelLetterSign (x i))).symm
      _ = _ := by
        rw [← Finset.sum_neg_distrib]
        apply Finset.sum_congr rfl
        intro x _
        change f (blindSourceFlip i x)*kernelLetterSign (blindSourceFlip i x i) = _
        rw [hf,blindSourceFlip_sign,mul_neg]
  linarith only [he]

/-- Product likelihood has unit mean on any source test invariant
under the distinct designated center flips. The coefficients may
depend arbitrarily on all outside source coordinates. -/
theorem blindSource_average_likelihood {I J : Type*} [Fintype I] [DecidableEq I]
    (T : Finset J) (c : J → I) (hc : Set.InjOn c T)
    (base : (I → Fin 2) → ℝ) (coeff : J → (I → Fin 2) → ℝ)
    (hb : ∀ i ∈ T, ∀ x, base (blindSourceFlip (c i) x) = base x)
    (ha : ∀ i ∈ T, ∀ j ∈ T, ∀ x, coeff i (blindSourceFlip (c j) x) = coeff i x) :
    (∑ x : I → Fin 2, base x*∏ i ∈ T, (1+coeff i x*kernelLetterSign (x (c i)))) =
      ∑ x : I → Fin 2, base x := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | @insert i T hi ih =>
      let P (x : I → Fin 2) := ∏ j ∈ T, (1+coeff j x*kernelLetterSign (x (c j)))
      have hsum := ih (fun _ hj _ hk h => hc (Finset.mem_insert_of_mem hj) (Finset.mem_insert_of_mem hk) h)
        (fun j hj => hb j (Finset.mem_insert_of_mem hj))
        (fun j hj l hl => ha j (Finset.mem_insert_of_mem hj) l (Finset.mem_insert_of_mem hl))
      have hP (x : I → Fin 2) : P (blindSourceFlip (c i) x) = P x := by
        apply Finset.prod_congr rfl
        intro j hj
        rw [ha j (Finset.mem_insert_of_mem hj) i (Finset.mem_insert_self _ _)]
        have hne : c j ≠ c i := fun h => hi (hc (Finset.mem_insert_of_mem hj) (Finset.mem_insert_self _ _) h ▸ hj)
        simp only [blindSourceFlip,ite_eq_right hne]
      have hf (x : I → Fin 2) : base (blindSourceFlip (c i) x)*P (blindSourceFlip (c i) x)*
          coeff i (blindSourceFlip (c i) x) = base x*P x*coeff i x := by
        rw [hb i (Finset.mem_insert_self _ _),hP,ha i (Finset.mem_insert_self _ _) i (Finset.mem_insert_self _ _)]
      simp_rw [Finset.prod_insert hi]
      calc
        _ = (∑ x : I → Fin 2, base x*P x)+
            ∑ x : I → Fin 2, (base x*P x*coeff i x)*kernelLetterSign (x (c i)) := by
          rw [← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl
          intro x _
          change base x*((1+coeff i x*kernelLetterSign (x (c i)))*P x) = _
          ring
        _ = _ := by rw [blindSource_flip_sum_zero (c i) (fun x => base x*P x*coeff i x) hf,add_zero,hsum]

end
end Agafonov.Algthermo.Heads
