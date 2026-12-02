import Agafonov.Kamae1973.JoiningMarginals
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Conditional block kernels for joinings

A finite joining can be disintegrated over its second-coordinate block.
When the conditioning block has zero mass, the kernel is defined to be the
first marginal; otherwise it is the normalized joint block mass.  The
normalization and disintegration identities are the finite-block conditional
kernel construction in Kamae (1973), Theorem 2, §4.1, p. 129.
-/

namespace Agafonov.Kamae1973

open scoped BigOperators

/-- A normalized finite-block joining has a nonempty first alphabet
(Kamae 1973, Theorem 2, §4.1, p. 129). -/
theorem nonempty_left_of_joining
    {A C : Type*} [Fintype A] [Fintype C]
    (ν : BlockFamily (A × C)) : Nonempty A := by
  classical
  by_contra hA
  letI : IsEmpty A := ⟨fun a => hA ⟨a⟩⟩
  have hnorm := ν.normalized 1
  have hsum : (∑ w : Fin 1 → A × C, ν.law 1 w) = 0 := by
    simp
  rw [hsum] at hnorm
  exact zero_ne_one hnorm

/-- The conditional distribution of the first-coordinate block given a
second-coordinate block.  At a zero-mass conditioning block, the first
marginal is used as a normalized fallback (Kamae 1973, Theorem 2, §4.1). -/
noncomputable def conditionalBlockKernel
    {A C : Type*} [Fintype A] [Fintype C]
    (ν : BlockFamily (A × C)) (L : ℕ)
    (c : Fin L → C) (b : Fin L → A) : ℝ :=
  if _h : (secondMarginal ν).law L c = 0 then
    (firstMarginal ν).law L b
  else
    ν.law L (fun i => (b i, c i)) /
      (secondMarginal ν).law L c

/-- Every conditional block weight is nonnegative
(Kamae 1973, Theorem 2, §4.1). -/
theorem conditionalBlockKernel_nonneg
    {A C : Type*} [Fintype A] [Fintype C]
    (ν : BlockFamily (A × C)) (L : ℕ)
    (c : Fin L → C) (b : Fin L → A) :
    0 ≤ conditionalBlockKernel ν L c b := by
  classical
  unfold conditionalBlockKernel
  split_ifs with h
  · exact firstMarginal_nonneg ν L b
  · have hdenNonneg : 0 ≤ (secondMarginal ν).law L c :=
      (secondMarginal ν).nonneg L c
    have hdenPos : 0 < (secondMarginal ν).law L c :=
      lt_of_le_of_ne hdenNonneg (Ne.symm h)
    exact div_nonneg (ν.nonneg L (fun i => (b i, c i))) hdenPos.le

/-- For each fixed conditioning block, the conditional kernel sums to one
(Kamae 1973, Theorem 2, §4.1). -/
theorem conditionalBlockKernel_sum
    {A C : Type*} [Fintype A] [Fintype C]
    (ν : BlockFamily (A × C)) (L : ℕ) (c : Fin L → C) :
    (∑ b : Fin L → A, conditionalBlockKernel ν L c b) = 1 := by
  classical
  by_cases h : (secondMarginal ν).law L c = 0
  · simp only [conditionalBlockKernel, dif_pos h]
    exact (firstMarginal ν).normalized L
  · have hsum :
        (∑ b : Fin L → A, ν.law L (fun i => (b i, c i))) =
          (secondMarginal ν).law L c := by
      rfl
    simp only [conditionalBlockKernel, dif_neg h, div_eq_mul_inv]
    rw [← Finset.sum_mul, hsum, mul_inv_cancel₀ h]

/-- Multiplying the conditional kernel by the conditioning marginal
recovers the original joint block mass, including at zero-mass conditioning
blocks (Kamae 1973, Theorem 2, §4.1). -/
theorem conditionalBlockKernel_disintegrates
    {A C : Type*} [Fintype A] [Fintype C]
    (ν : BlockFamily (A × C)) (L : ℕ)
    (c : Fin L → C) (b : Fin L → A) :
    (secondMarginal ν).law L c * conditionalBlockKernel ν L c b =
      ν.law L (fun i => (b i, c i)) := by
  classical
  by_cases h : (secondMarginal ν).law L c = 0
  · have hsum :
        (∑ b : Fin L → A, ν.law L (fun i => (b i, c i))) = 0 := by
      simpa [secondMarginal, BlockFamily.snd] using h
    have hzero :
        ν.law L (fun i => (b i, c i)) = 0 := by
      have hle := Finset.single_le_sum
        (s := (Finset.univ : Finset (Fin L → A)))
        (f := fun b => ν.law L (fun i => (b i, c i)))
        (fun b _ => ν.nonneg L (fun i => (b i, c i)))
        (Finset.mem_univ b)
      have hleZero :
          ν.law L (fun i => (b i, c i)) ≤ 0 := by
        simpa [hsum] using hle
      exact le_antisymm hleZero (ν.nonneg L (fun i => (b i, c i)))
    simp [conditionalBlockKernel, h, hzero]
  · simp only [conditionalBlockKernel, dif_neg h]
    calc
      (secondMarginal ν).law L c *
          (ν.law L (fun i => (b i, c i)) /
            (secondMarginal ν).law L c) =
          ((secondMarginal ν).law L c *
            ((secondMarginal ν).law L c)⁻¹) *
            ν.law L (fun i => (b i, c i)) := by
              rw [div_eq_mul_inv, mul_comm
                (ν.law L (fun i => (b i, c i)))
                ((secondMarginal ν).law L c)⁻¹, ← mul_assoc]
      _ = ν.law L (fun i => (b i, c i)) := by
        rw [mul_inv_cancel₀ h, one_mul]

end Agafonov.Kamae1973

#print axioms Agafonov.Kamae1973.nonempty_left_of_joining
#print axioms Agafonov.Kamae1973.conditionalBlockKernel_nonneg
#print axioms Agafonov.Kamae1973.conditionalBlockKernel_sum
#print axioms Agafonov.Kamae1973.conditionalBlockKernel_disintegrates
