import Agafonov.Algthermo.ConditioningLaw
import Agafonov.Algthermo.PooledEntropy
import Agafonov.Kamae1973.ZeroEntropyDisjoint
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Algebra.Group.Equiv.Basic

/-!
# Stationary laws from cyclic words

A finite law on words of a positive common length induces stationary
cylinder laws by averaging the cyclic starting phase. The entropy of
the law at the original word length is at least the original entropy.
-/

namespace Agafonov.Algthermo

open scoped BigOperators Classical Fin.NatCast

noncomputable section

/-- Reading a finite word periodically, starting at a given phase. -/
def cyclicWordView {C : Type*} {L : ℕ} [NeZero L]
    (w : Fin L → C) (s : Fin L) (n : ℕ) : Fin n → C :=
  fun i => w (s + (i.val : Fin L))

private def phaseTranslation {L : ℕ} [NeZero L] (s : Fin L) : Fin L ≃ Fin L where
  toFun i := i + s
  invFun i := i - s
  left_inv i := add_sub_cancel_right i s
  right_inv i := sub_add_cancel i s

private def wordRotation {C : Type*} {L : ℕ} [NeZero L]
    (s : Fin L) : (Fin L → C) ≃ (Fin L → C) where
  toFun w i := w (s + i)
  invFun w i := w (i - s)
  left_inv w := by
    funext i
    change w (s + (i - s)) = w i
    rw [add_comm s, sub_add_cancel]
  right_inv w := by
    funext i
    change w (s + i - s) = w i
    rw [add_comm s i, add_sub_cancel_right]

private theorem cyclicWordView_full {C : Type*} {L : ℕ} [NeZero L]
    (w : Fin L → C) (s : Fin L) :
    cyclicWordView w s L = wordRotation s w := by
  funext i
  change w (s + (i.val : Fin L)) = w (s + i)
  rw [Fin.cast_val_eq_self]

private theorem cyclicWordView_init {C : Type*} {L : ℕ} [NeZero L]
    (w : Fin L → C) (s : Fin L) (n : ℕ) :
    Fin.init (cyclicWordView w s (n + 1)) = cyclicWordView w s n := rfl

private theorem cyclicWordView_tail {C : Type*} {L : ℕ} [NeZero L]
    (w : Fin L → C) (s : Fin L) (n : ℕ) :
    Fin.tail (cyclicWordView w s (n + 1)) = cyclicWordView w (s + 1) n := by
  funext i
  change w (s + ((i.val + 1 : ℕ) : Fin L)) =
    w (s + 1 + (i.val : Fin L))
  apply congrArg w
  rw [Nat.cast_add, Nat.cast_one]
  ac_rfl

private theorem projectedLaw_snoc_sum {I C : Type*} [Fintype I] [Fintype C]
    {n : ℕ} (p : I → ℝ) (f : I → Fin (n + 1) → C) (v : Fin n → C) :
    (∑ a : C, projected_law p f (Fin.snoc v a)) =
      projected_law p (fun i => Fin.init (f i)) v := by
  classical
  unfold projected_law
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hv : Fin.init (f i) = v
  · have he (a : C) : f i = Fin.snoc v a ↔ f i (Fin.last n) = a := by
      constructor
      · intro h
        rw [h, Fin.snoc_last]
      · intro h
        rw [← hv, ← h, Fin.snoc_init_self]
    simp only [he, if_pos hv]
    calc
      _ = (if f i (Fin.last n) = f i (Fin.last n) then p i else 0) := by
        apply Finset.sum_eq_single (f i (Fin.last n))
        · intro a _ ha
          exact if_neg (Ne.symm ha)
        · intro ha
          exact (ha (Finset.mem_univ _)).elim
      _ = _ := if_pos rfl
  · have he (a : C) : f i ≠ Fin.snoc v a := by
      intro h
      apply hv
      rw [h, Fin.init_snoc]
    simp only [he, hv, if_false, Finset.sum_const_zero]

private theorem projectedLaw_cons_sum {I C : Type*} [Fintype I] [Fintype C]
    {n : ℕ} (p : I → ℝ) (f : I → Fin (n + 1) → C) (v : Fin n → C) :
    (∑ a : C, projected_law p f (Fin.cons a v)) =
      projected_law p (fun i => Fin.tail (f i)) v := by
  classical
  unfold projected_law
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hv : Fin.tail (f i) = v
  · have he (a : C) : f i = Fin.cons a v ↔ f i 0 = a := by
      constructor
      · intro h
        rw [h, Fin.cons_zero]
      · intro h
        rw [← hv, ← h, Fin.cons_self_tail]
    simp only [he, if_pos hv]
    calc
      _ = (if f i 0 = f i 0 then p i else 0) := by
        apply Finset.sum_eq_single (f i 0)
        · intro a _ ha
          exact if_neg (Ne.symm ha)
        · intro ha
          exact (ha (Finset.mem_univ _)).elim
      _ = _ := if_pos rfl
  · have he (a : C) : f i ≠ Fin.cons a v := by
      intro h
      apply hv
      rw [h, Fin.tail_cons]
    simp only [he, hv, if_false, Finset.sum_const_zero]

/-- The expectation of a test under a projected finite law is its
expectation before projection. -/
theorem projectedLaw_expectation {I C : Type*} [Fintype I] [Fintype C]
    (p : I → ℝ) (f : I → C) (g : C → ℝ) :
    (∑ c, projected_law p f c * g c) = ∑ i, p i * g (f i) := by
  classical
  unfold projected_law
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  simp only [ite_mul, zero_mul]
  calc
    _ = (if f i = f i then p i * g (f i) else 0) := by
      apply Finset.sum_eq_single (f i)
      · intro a _ ha
        exact if_neg (Ne.symm ha)
      · intro ha
        exact (ha (Finset.mem_univ _)).elim
    _ = _ := if_pos rfl

/-- The averaged mass of a cylinder, with phase uniform independently
of the choice of the finite word. -/
def cyclicBlockMass {C : Type*} [Fintype C] {L : ℕ} [NeZero L]
    (p : (Fin L → C) → ℝ) (n : ℕ) (v : Fin n → C) : ℝ :=
  ∑ s : Fin L, (L : ℝ)⁻¹ * projected_law p (fun w => cyclicWordView w s n) v

private theorem cyclicPhaseWeight_sum (L : ℕ) [NeZero L] :
    (∑ _s : Fin L, (L : ℝ)⁻¹) = 1 := by
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (NeZero.ne L))

/-- All cylinder consistency identities hold exactly, even for
cylinders longer than the finite word being periodically read. -/
def cyclicBlockFamily {C : Type*} [Fintype C] {L : ℕ} [NeZero L]
    (p : (Fin L → C) → ℝ) (hp : ∀ w, 0 ≤ p w) (hs : ∑ w, p w = 1) :
    BlockFamily C where
  law := cyclicBlockMass p
  nonneg n v := Finset.sum_nonneg (fun s _ => mul_nonneg
    (inv_nonneg.mpr (Nat.cast_nonneg _)) (projected_law_nonneg p _ hp v))
  normalized n := by
    unfold cyclicBlockMass
    rw [Finset.sum_comm]
    calc
      _ = ∑ s : Fin L, (L : ℝ)⁻¹ * ∑ v : Fin n → C,
          projected_law p (fun w => cyclicWordView w s n) v := by
        apply Finset.sum_congr rfl
        intro s _
        rw [Finset.mul_sum]
      _ = ∑ _s : Fin L, (L : ℝ)⁻¹ := by
        apply Finset.sum_congr rfl
        intro s _
        rw [projected_law_sum, hs, mul_one]
      _ = 1 := cyclicPhaseWeight_sum L
  prefix_consistent n v := by
    unfold cyclicBlockMass
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, projectedLaw_snoc_sum, cyclicWordView_init]
  shift_invariant n v := by
    unfold cyclicBlockMass
    rw [Finset.sum_comm]
    calc
      _ = ∑ s : Fin L, (L : ℝ)⁻¹ *
          projected_law p (fun w => cyclicWordView w (s + 1) n) v := by
        apply Finset.sum_congr rfl
        intro s _
        rw [← Finset.mul_sum, projectedLaw_cons_sum]
        simp only [cyclicWordView_tail]
      _ = _ := (phaseTranslation (1 : Fin L)).sum_comp
        (fun s => (L : ℝ)⁻¹ * projected_law p (fun w => cyclicWordView w s n) v)

/-- Cyclic phase averaging is an entropy-nondecreasing operation at
the original word length. Each phase is a bijective recoding. -/
theorem cyclicBlockFamily_entropy_ge {C : Type*} [Fintype C]
    {L : ℕ} [NeZero L] (p : (Fin L → C) → ℝ)
    (hp : ∀ w, 0 ≤ p w) (hs : ∑ w, p w = 1) :
    finiteLawEntropy p ≤ (cyclicBlockFamily p hp hs).blockEntropy L := by
  let q : Fin L → (Fin L → C) → ℝ :=
    fun s => projected_law p (fun w => cyclicWordView w s L)
  have hn (s : Fin L) (w : Fin L → C) : 0 ≤ q s w :=
    projected_law_nonneg p _ hp w
  have hnorm (s : Fin L) : ∑ w, q s w = 1 :=
    (projected_law_sum p _).trans hs
  have h := weighted_log_pool_le (fun _s : Fin L => (L : ℝ)⁻¹) q
    (fun _ => inv_nonneg.mpr (Nat.cast_nonneg _)) hn
    (cyclicPhaseWeight_sum L) (fun s _ => hnorm s)
  have hphase (s : Fin L) :
      (∑ w, q s w * Real.log (q s w)) = ∑ w, p w * Real.log (p w) := by
    have he : q s = projected_law p (wordRotation s) := by
      dsimp only [q]
      congr 1
      funext w
      exact cyclicWordView_full w s
    have hEq := logarithmic_entropy_equiv p (wordRotation (C := C) s)
    rw [← he] at hEq
    exact neg_inj.mp hEq
  change (∑ a, cyclicBlockMass p L a * Real.log (cyclicBlockMass p L a)) ≤
    ∑ s : Fin L, (L : ℝ)⁻¹ * ∑ w, q s w * Real.log (q s w) at h
  simp_rw [hphase] at h
  rw [← Finset.sum_mul, cyclicPhaseWeight_sum, one_mul] at h
  change finiteLawEntropy p ≤ finiteLawEntropy (cyclicBlockMass p L)
  simpa only [finiteLawEntropy, Real.negMulLog, neg_mul, Finset.sum_neg_distrib]
    using neg_le_neg h

/-- Averaged cyclic cylinder expectations are the expectations of the
corresponding uniform-phase averages on finite words. -/
theorem cyclicBlockFamily_expectation {C : Type*} [Fintype C]
    {L : ℕ} [NeZero L] (p : (Fin L → C) → ℝ)
    (hp : ∀ w, 0 ≤ p w) (hs : ∑ w, p w = 1)
    (n : ℕ) (g : (Fin n → C) → ℝ) :
    (∑ v, (cyclicBlockFamily p hp hs).law n v * g v) =
      (∑ w, p w * ∑ s : Fin L, g (cyclicWordView w s n)) / (L : ℝ) := by
  change (∑ v, cyclicBlockMass p n v * g v) = _
  unfold cyclicBlockMass
  simp_rw [Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]
  calc
    _ = ∑ s : Fin L, (L : ℝ)⁻¹ *
        ∑ v, projected_law p (fun w => cyclicWordView w s n) v * g v := by
      apply Finset.sum_congr rfl
      intro s _
      rw [Finset.mul_sum]
    _ = ∑ s : Fin L, (L : ℝ)⁻¹ * ∑ w, p w * g (cyclicWordView w s n) := by
      simp only [projectedLaw_expectation]
    _ = _ := by
      simp_rw [Finset.mul_sum, ← mul_assoc]
      rw [Finset.sum_comm]
      calc
        _ = ∑ w, (L : ℝ)⁻¹ * (p w * ∑ s : Fin L, g (cyclicWordView w s n)) := by
          apply Finset.sum_congr rfl
          intro w _
          rw [Finset.mul_sum, Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro s _
          ring
        _ = _ := by
          rw [← Finset.mul_sum, div_eq_mul_inv, mul_comm]
          apply congrArg (fun z : ℝ => z * (L : ℝ)⁻¹)
          apply Finset.sum_congr rfl
          intro w _
          rw [Finset.mul_sum]

end

end Agafonov.Algthermo

#print axioms Agafonov.Algthermo.projectedLaw_expectation
#print axioms Agafonov.Algthermo.cyclicBlockFamily_entropy_ge
#print axioms Agafonov.Algthermo.cyclicBlockFamily_expectation
