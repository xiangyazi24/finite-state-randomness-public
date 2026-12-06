module
public import Agafonov.Algthermo.Heads.SharpnessGroups
public import Agafonov.Algthermo.Heads.SharpnessSchedule
@[expose] public section

/-!
# Sampled output of the parity selection source

The head-product theorem of *Selection-based multi-head Kamae–Weiss*
(§3.10.1) reads one output letter on each of `r` affine tracks. Each
letter is a parity-group data bit when its flags are all zero and an
independent filler otherwise.
-/

namespace Agafonov.Algthermo.Heads

open Algthermo
open scoped BigOperators Classical

noncomputable section

/-- Number the flag and data roles for the sampled block of output head `j`. -/
def sharpnessRole {k r : ℕ} (j : Fin r) (a : Fin (k+1)) : Fin (r*(k+1)) :=
  finProdFinEquiv (j,a)

/-- The output rank sampled by role `j` in independent group `m`. -/
def sharpnessRank {k r : ℕ} (j : Fin r) (m : ℕ) : ℕ :=
  2^((k+1)*j.val) * (sharpnessGroupPeriod (r*(k+1)) * m + 2)

private theorem sharpnessRank_pos {k r : ℕ} (j : Fin r) (m : ℕ) :
    0 < sharpnessRank (k := k) j m := by unfold sharpnessRank; positivity

private theorem sharpnessRole_cell {k r : ℕ} (m : ℕ) (j : Fin r) (a : Fin (k+1)) :
    sharpnessGroupCell (r*(k+1)) (m, sharpnessRole j a) = 2^a.val * sharpnessRank (k := k) j m := by
  change 2^(a.val+(k+1)*j.val) * (sharpnessGroupPeriod (r*(k+1))*m+2) = _
  rw [pow_add, sharpnessRank, Nat.mul_assoc]

/-- Read the flags of output role `j` from the parity label for that block. -/
def sharpnessFlagsZero {k r : ℕ} (v : Fin (r*(k+1)) → Fin 2) (j : Fin r) : Prop :=
  ∀ a : Fin k, v (sharpnessRole j a.castSucc) = 0

/-- One sampled letter, evaluated directly from its parity label and the
fair offset-one candidate. -/
def sharpnessSample {k r : ℕ} (v : Fin (r*(k+1)) → Fin 2)
    (f : Fin r → Fin 2) (j : Fin r) : Fin 2 :=
  if sharpnessFlagsZero v j then v (sharpnessRole j (Fin.last k)) else f j

/-- The rank-domain output formula consumes only the common parity label
and the offset-one filler label for this role. -/
theorem sharpnessOutput_sample {k r : ℕ} (hd : 0 < r*(k+1))
    (labels : Sum ℕ ℕ → Fin (r*(k+1)) → Fin 2) (m : ℕ) (j : Fin r) :
    let x := parityGroupTape hd (sharpnessGroupCell (r*(k+1))) labels
    let R := sharpnessSelector k
    let y := output x (fun n => R.accepts (R.run x n).1 = true)
    y (sharpnessRank (k := k) j m) = sharpnessSample (k := k) (labels (Sum.inl m))
      (fun i => labels (Sum.inr
        (sharpnessGroupCell (r*(k+1)) (m,sharpnessRole i (Fin.last k))+1)) ⟨0,hd⟩) j := by
  intro x R y
  let n := sharpnessRank (k := k) j m
  have hn : 0 < n := sharpnessRank_pos j m
  obtain ⟨v, hv⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have hout := sharpnessSelector_output_succ k x v
  dsimp only at hout
  change y n = _
  rw [hv]
  change y (v+1) = _
  rw [show y (v+1) = _ from hout, ← show n = v+1 from hv]
  have hflags : (∀ a : Fin k, x (2^a.val*n) = 0) ↔ sharpnessFlagsZero (labels (Sum.inl m)) j := by
    apply forall_congr'
    intro a
    change x (2^a.val*n) = 0 ↔ labels (Sum.inl m) (sharpnessRole j a.castSucc) = 0
    have hcell : 2 ^ a.val * n =
        sharpnessGroupCell (r*(k+1)) (m,sharpnessRole j a.castSucc) :=
      (sharpnessRole_cell m j a.castSucc).symm
    rw [hcell]
    exact Iff.of_eq (congrArg (· = 0) (parityGroupTape_group_apply hd
      (sharpnessGroupCell_injective _) labels m (sharpnessRole j a.castSucc)))
  have hc : 2^k*n = sharpnessGroupCell (r*(k+1)) (m,sharpnessRole j (Fin.last k)) :=
    (sharpnessRole_cell m j (Fin.last k)).symm
  unfold sharpnessSample
  by_cases h : sharpnessFlagsZero (labels (Sum.inl m)) j
  · simp only [ite_eq_left h, ite_eq_left (hflags.mpr h), Nat.add_zero]
    rw [Nat.mul_comm, hc]
    exact parityGroupTape_group_apply hd (sharpnessGroupCell_injective _) labels m _
  · simp only [ite_eq_right h, ite_eq_right (hflags.not.mpr h)]
    rw [Nat.mul_comm n (2^k), hc]
    exact parityGroupTape_filler_apply hd labels
      (sharpnessGroup_succ_not_mem _ _)

end
end Agafonov.Algthermo.Heads
