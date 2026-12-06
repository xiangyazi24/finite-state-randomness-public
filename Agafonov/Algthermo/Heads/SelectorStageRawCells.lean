module
public import Agafonov.Algthermo.Heads.SelectorActualPairInterface
@[expose] public section

/-!
# Fresh cells outside the eligible copied odd ranks

In the geometric construction of *Selection-based multi-head
Kamae–Weiss* (§3.14.11), every physical cell outside the current
stage's eligible odd ranks is raw. This includes closed gates,
first halves, and the entire quiet gap before the next stage.
-/

namespace Agafonov.Algthermo.Heads

open Algthermo
open scoped Classical

/-- The end of each active geometric stage precedes the next start. -/
theorem selectorStageEnd_le_next (K j : ℕ) (hK : 2 ≤ K) :
    corridorStageStart K j+corridorStageWidth K j ≤ corridorStageStart K (j+1) := by
  unfold corridorStageStart corridorStageWidth
  rw [show K^((j+1)+1) = K*K^(j+1) from pow_succ' _ _]
  have hp : K^j ≤ K^(j+1) := pow_le_pow_right₀ (by omega) (Nat.le_succ _)
  have h := Nat.mul_le_mul_right (K^(j+1)) hK
  omega

/-- Every physical cell in the gap after an active stage is raw. -/
theorem selectorGatedTape_gap_fresh {q : ℕ} (R : SelectionRule 2 1 (Fin q)) (K M P j : ℕ)
    (hK : 2 ≤ K) (u : List (Fin 2)) (raw : ℕ → Fin 2) (n : ℕ) (hu : u.length ≤ n)
    (ha : corridorStageStart K j+corridorStageWidth K j ≤ n) (hb : n < corridorStageStart K (j+1)) :
    selectorGatedTape R K M P u raw n = raw n := by
  have hpow : Monotone (fun i : ℕ => K^i) := (pow_right_strictMono₀ (by omega : 1 < K)).monotone
  apply selectorGatedTape_eq_fresh R K M P u raw n hu
  intro i
  rcases le_or_gt i j with hi|hi
  · exact Or.inr ((Nat.add_le_add (hpow (Nat.succ_le_succ hi)) (hpow hi)).trans ha)
  · have H : corridorStageStart K (j+1) ≤ corridorStageStart K i := hpow (by omega : j+2 ≤ i+1)
    exact Or.inl (hb.trans_le (H.trans (Nat.le_add_right _ _)))

/-- This predicate identifies the physical cells that the stage
actually copies using its selected odd pair index. -/
def selectorStagePhysicalCopy {q : ℕ} (R : SelectionRule 2 1 (Fin q)) (K M P j : ℕ)
    (x : ℕ → Fin 2) (n : ℕ) : Prop :=
  adaptiveFlag R x n ∧ retained (adaptiveFlag R x) n%2 = 1 ∧
    selectorStageCopyPair R K M P j x (retained (adaptiveFlag R x) n/2)

/-- An actual copied physical cell lies in the second half of its
stage, and at its specified eligible odd rank. -/
theorem selectorStagePhysicalCopy_time {q : ℕ} (R : SelectionRule 2 1 (Fin q)) (K M P j : ℕ)
    (x : ℕ → Fin 2) (n : ℕ) (h : selectorStagePhysicalCopy R K M P j x n) :
    corridorStageStart K j+corridorStageWidth K j/2 ≤ n ∧ n < corridorStageStart K j+corridorStageWidth K j := by
  let F := adaptiveFlag R x
  have hr : 2*(retained F n/2)+1 = retained F n := by
    have H := h.2.1
    change retained F n%2 = 1 at H
    omega
  have h₀ := h.2.2.2.1
  have h₁ := h.2.2.2.2.1
  rw [hr] at h₀ h₁
  exact finiteSelectedRank_between F _ _ n h.1 h₀ h₁

/-- If a cell in the interval from one stage start to the next is
not a copied rank of this stage, it is its independent raw letter. -/
theorem selectorGatedTape_raw_of_noCopy {q : ℕ} (R : SelectionRule 2 1 (Fin q)) (K M P j : ℕ)
    (hK : 2 ≤ K) (u : List (Fin 2)) (raw : ℕ → Fin 2) (n : ℕ)
    (hu : u.length ≤ n) (ha : corridorStageStart K j ≤ n) (hb : n < corridorStageStart K (j+1)) :
    let x := selectorGatedTape R K M P u raw
    ¬ selectorStagePhysicalCopy R K M P j x n → x n = raw n := by
  intro x hno
  let F := adaptiveFlag R x
  let A := corridorStageStart K j
  let W := corridorStageWidth K j
  by_cases hmid : n < A+W/2
  · exact selectorGatedTape_firstHalf_fresh R K M P j hK u raw n hu ha hmid
  · by_cases hstop : n < A+W
    · have H := selectorGatedTape_stage_formula R K M P j n hK u raw hu (le_of_not_gt hmid) hstop
      change x n = (if corridorStageGate K M j ((R.run x A).2 0) ∧ F n ∧ retained F n%2 = 1 ∧
        retained F A ≤ 2*sparseSelectorSource P (output x F) (retained F n/2) ∧
        2*sparseSelectorSource P (output x F) (retained F n/2) < retained F (A+W/2) then _ else raw n) at H
      apply H.trans
      apply ite_eq_right
      rintro ⟨hgate,hf,hodd,hs,he⟩
      apply hno
      have hcount₀ := retainedMonotone F (le_of_not_gt hmid)
      have hcount₁ := retainedMonotone F (Nat.succ_le_of_lt hstop)
      rw [retained_succ,ite_eq_left hf] at hcount₁
      refine ⟨hf,hodd,hgate,?_,?_,hs,he⟩
      · change retained F (A+W/2) ≤ 2*(retained F n/2)+1
        omega
      · change 2*(retained F n/2)+1 < retained F (A+W)
        omega
    · exact selectorGatedTape_gap_fresh R K M P j hK u raw n hu (le_of_not_gt hstop) hb

end Agafonov.Algthermo.Heads
