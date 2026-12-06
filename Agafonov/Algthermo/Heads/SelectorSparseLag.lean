module
public import Agafonov.Algthermo.SelectionRanks
@[expose] public section

/-!
# A sparse mismatch clock on the selected stream

The geometric adaptive corridor of *Selection-based multi-head
Kamae–Weiss* (§3.14.11) can use one global predictor. Only
tested mismatches hold its even-source cursor. The sparse test
period gives a deterministic upper bound on its lag in each
new stage and every correctly copied block keeps that lag fixed.
-/

namespace Agafonov.Algthermo.Heads

open Algthermo
open scoped Classical

/-- The number of two-step holds caused by tested odd-rank
mismatches before the specified output pair. -/
def sparseSelectorMisses (P : ℕ) (x : ℕ → Fin 2) : ℕ → ℕ
  | 0 => 0
  | i+1 =>
      let h := sparseSelectorMisses P x i
      h+if i%P = 0 ∧ x (2*i+1) ≠ x (2*(i-h)) then 1 else 0

/-- The even source pair cached for the next odd rank. -/
def sparseSelectorSource (P : ℕ) (x : ℕ → Fin 2) (i : ℕ) : ℕ := i-sparseSelectorMisses P x i

/-- One can hold the source cursor at most once per output pair. -/
theorem sparseSelectorMisses_le_pair (P : ℕ) (x : ℕ → Fin 2) (i : ℕ) :
    sparseSelectorMisses P x i ≤ i := by
  induction i with
  | zero => rfl
  | succ i ih =>
      rw [sparseSelectorMisses]
      split <;> omega

/-- The sparse source advances by at most one pair at each
odd prediction. In particular it never returns to a copied
source interval after reaching its right endpoint. -/
theorem sparseSelectorSource_step (P : ℕ) (x : ℕ → Fin 2) (i : ℕ) :
    sparseSelectorSource P x i ≤ sparseSelectorSource P x (i+1) ∧
      sparseSelectorSource P x (i+1) ≤ sparseSelectorSource P x i+1 := by
  unfold sparseSelectorSource
  have H := sparseSelectorMisses_le_pair P x i
  rw [sparseSelectorMisses]
  split <;> omega

/-- Only tested pairs can cause a hold. The holds accumulated
from all earlier stages are bounded by the total sparse count. -/
theorem sparseSelectorMisses_le_period (P : ℕ) (x : ℕ → Fin 2) (i : ℕ) :
    sparseSelectorMisses P x i ≤ i/P+1 := by
  let tested (j : ℕ) : Prop := j%P = 0
  have hcnt : sparseSelectorMisses P x i ≤ retained tested i := by
    induction i with
    | zero => rfl
    | succ i ih =>
        rw [sparseSelectorMisses,retained_succ]
        by_cases hi : tested i
        · rw [ite_eq_left hi]
          split <;> omega
        · have H : ¬ (i%P = 0 ∧ x (2*i+1) ≠ x (2*(i-sparseSelectorMisses P x i))) :=
            fun h => hi h.1
          rw [ite_eq_right hi,ite_eq_right H]
          exact Nat.add_le_add_right ih _
  let T := (Finset.range i).filter tested
  have hT : retained tested i = T.card := by
    unfold retained T
    congr 1
    ext j
    simp
  apply hcnt.trans
  rw [hT]
  have hinj : Set.InjOn (fun j : ℕ => j/P) T := by
    intro j hj k hk he
    have hj₀ := (Finset.mem_filter.mp hj).2
    have hk₀ := (Finset.mem_filter.mp hk).2
    have h₁ := Nat.mod_add_div j P
    have h₂ := Nat.mod_add_div k P
    change j%P = 0 at hj₀
    change k%P = 0 at hk₀
    change j/P = k/P at he
    rw [hj₀,zero_add,he] at h₁
    rw [hk₀,zero_add] at h₂
    exact h₁.symm.trans h₂
  calc
    _ = (T.image fun j => j/P).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.range (i/P+1)).card := by
      apply Finset.card_le_card
      intro j hj
      obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hj
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right
        (Finset.mem_range.mp (Finset.mem_filter.mp hk).1).le))
    _ = _ := Finset.card_range _

/-- With enough newly selected pairs, the next cached source
comes from the current stage even after all earlier holds. -/
theorem sparseSelectorSource_inside (P : ℕ) (x : ℕ → Fin 2)
    (a i : ℕ) (ha : a+(i/P+1) ≤ i) : a ≤ sparseSelectorSource P x i := by
  have h := sparseSelectorMisses_le_period P x i
  unfold sparseSelectorSource
  omega

/-- Every consecutive interval of output pairs contains its
length divided by the period, up to a single endpoint loss,
many tested indices. -/
theorem sparseSelector_testCount_lower (P : ℕ) (hP : 0 < P) (a d : ℕ) :
    d/P-1 ≤ ((Finset.Ico a (a+d)).filter (fun i => i%P = 0)).card := by
  let m := d/P-1
  let s := P*(a/P+1)
  let f (i : ℕ) := s+P*i
  have hs : a < s ∧ s ≤ a+P := by
    have h := Nat.mod_add_div a P
    have hmod := Nat.mod_lt a hP
    unfold s
    rw [Nat.mul_add,mul_one]
    omega
  have hinj : Function.Injective f := fun i j h => by
    have he : P*i = P*j := Nat.add_left_cancel h
    exact Nat.eq_of_mul_eq_mul_left hP he
  have hsub : (Finset.range m).image f ⊆ (Finset.Ico a (a+d)).filter (fun i => i%P = 0) := by
    intro i hi
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hi
    have hj₀ : j < m := Finset.mem_range.mp hj
    have hstep : j+1 < d/P := by unfold m at hj₀; omega
    have hd : P*(d/P) ≤ d := by simpa only [Nat.mul_comm] using Nat.div_mul_le_self d P
    have hlt : P*(j+1) < d := (Nat.mul_lt_mul_of_pos_left hstep hP).trans_le hd
    refine Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hs.1.le.trans (Nat.le_add_right _ _),?_⟩,?_⟩
    · have H : f j ≤ a+P*(j+1) := by
        unfold f
        rw [Nat.mul_add,mul_one]
        omega
      exact H.trans_lt (Nat.add_lt_add_left hlt _)
    · unfold f s
      rw [← Nat.mul_add]
      rw [Nat.mul_mod_right]
  calc
    _ = ((Finset.range m).image f).card := by rw [Finset.card_image_of_injective _ hinj,Finset.card_range]
    _ ≤ _ := Finset.card_le_card hsub

/-- The sparse clock at pair `i` can be replayed from the first
`2i` selected letters. -/
theorem sparseSelectorMisses_prefix_eq (P : ℕ) (x y : ℕ → Fin 2) (i : ℕ)
    (h : ∀ j < 2*i, x j = y j) : sparseSelectorMisses P x i = sparseSelectorMisses P y i := by
  induction i with
  | zero => rfl
  | succ i ih =>
      have he := ih (fun j hj => h j (by omega))
      have hh : 2*(i-sparseSelectorMisses P y i) < 2*(i+1) := by omega
      rw [sparseSelectorMisses,sparseSelectorMisses,he,h (2*i+1) (by omega),h _ hh]

/-- Correct odd predictions on an interval keep the lag fixed
and visit successive distinct even sources. -/
theorem sparseSelectorSource_on_copy_interval (P : ℕ) (x : ℕ → Fin 2) (a l : ℕ)
    (h : ∀ j < l, x (2*(a+j)+1) = x (2*sparseSelectorSource P x (a+j))) :
    sparseSelectorMisses P x (a+l) = sparseSelectorMisses P x a ∧
      sparseSelectorSource P x (a+l) = sparseSelectorSource P x a+l := by
  have he : sparseSelectorMisses P x (a+l) = sparseSelectorMisses P x a := by
    induction l with
    | zero => rfl
    | succ l ih =>
        rw [Nat.add_succ,sparseSelectorMisses]
        have H := h l (Nat.lt_succ_self l)
        unfold sparseSelectorSource at H
        rw [ite_eq_right (fun hh => hh.2 H),Nat.add_zero]
        exact ih (fun i hi => h i (Nat.lt_succ_of_lt hi))
  refine ⟨he,?_⟩
  unfold sparseSelectorSource
  have hm := sparseSelectorMisses_le_pair P x a
  omega

end Agafonov.Algthermo.Heads
