module
public import Agafonov.Algthermo.Heads.BlindOccupation
public import Agafonov.Algthermo.Heads.BlindTransient
public import Agafonov.Algthermo.Heads.FairContinuation
@[expose] public section

/-!
# Passing a transient collar before blind occupation tests

In the restricted blind separator (§2.3), the erased chain may
start from any bounded record. A fixed physical collar precedes
the stride tests. The fair test on each passing collar uses its
reached closed class and translates the integer band by the
displacement already paid.
-/

namespace Agafonov.Algthermo.Heads

open Algthermo MeasureTheory Multihead
open scoped ENNReal Classical

noncomputable section

/-- Erased displacement accumulated over a finite leader word
from a prescribed entrance record. -/
def blindDriftWordWeight (k : ℕ) (F : List (Fin 2 × Bool) → Fin 2 → Bool)
    (s : BlindDriftState) (w : List (Fin 2)) : ℤ :=
  rejoiningPathWeight (blindDriftStep k F) (blindDriftIncrementInt F) (fun _ => 0) s w

private theorem blindClassWeight_eq (k : ℕ) (F : List (Fin 2 × Bool) → Fin 2 → Bool)
    (C : Finset BlindDriftState) (hC : ClosedLetterClass (blindDriftStep k F) C)
    (s : C) (w : List (Fin 2)) :
    rejoiningPathWeight (finiteClassStep (blindDriftStep k F) hC)
      (fun q => blindDriftIncrementInt F q.val) (fun _ => 0) s w =
      blindDriftWordWeight k F s.val w := by
  induction w generalizing s with
  | nil => rfl
  | cons b w ih =>
      change blindDriftIncrementInt F s.val b+rejoiningPathWeight _ _ _
        (finiteClassStep (blindDriftStep k F) hC s b) w =
        blindDriftIncrementInt F s.val b+blindDriftWordWeight k F (blindDriftStep k F s.val b) w
      rw [ih]
      rfl

/-- Joint mass of entering a closed class by the fixed collar
and then exceeding its stride-row budget. The band is measured
from the prescribed entrance, before the collar was read. -/
theorem blindDrift_collarRow_tail (k : ℕ) (F : List (Fin 2 × Bool) → Fin 2 → Bool) :
    ∃ B : ℝ, 0 < B ∧ ∀ (s : BlindDriftState) (N a d w n : ℕ) (y : ℤ) (t : ℝ),
      let κ := (w : ℝ)*B/Real.sqrt ((d : ℝ)+1)
      let hit (x : ℕ → Fin 2) (i : ℕ) :=
        let V := blindDriftWordWeight k F s (prefixList x (N+a+(i+1)*d))
        y ≤ V ∧ V < y+w
      fairRootLaw ℕ {x | (∃ C : Finset BlindDriftState,
        ClosedLetterClass (blindDriftStep k F) C ∧
        (prefixList x N).foldl (blindDriftStep k F) s ∈ C) ∧
        2*κ*n+t ≤ (bandHitCount (fun i : Fin n => decide (hit x i.val)) : ℝ)} ≤
        ENNReal.ofReal ((2 : ℝ)^(-t)) := by
  obtain ⟨B,hB,hband⟩ := blindDrift_strideBand_tail_uniform k F
  refine ⟨B,hB,?_⟩
  intro s N a d w n y t κ hit
  let M := a+n*d
  let step := blindDriftStep k F
  let good (v : Fin N → Fin 2) := ∃ C : Finset BlindDriftState,
    ClosedLetterClass step C ∧ (List.ofFn v).foldl step s ∈ C
  let test (v : Fin N → Fin 2) (u : Fin M → Fin 2) : Prop :=
    2*κ*n+t ≤ (bandHitCount (fun i : Fin n => decide (
      let p := (List.ofFn v).foldl step s
      let Y := y-blindDriftWordWeight k F s (List.ofFn v)
      let W := blindDriftWordWeight k F p ((List.ofFn u).take (a+(i.val+1)*d))
      Y ≤ W ∧ W < Y+w)) : ℝ)
  have htake (x : ℕ → Fin 2) (i : Fin n) :
      (prefixList x M).take (a+(i.val+1)*d) = prefixList x (a+(i.val+1)*d) := by
    let l := a+(i.val+1)*d
    have hl : l ≤ M := Nat.add_le_add_left (Nat.mul_le_mul_right d i.isLt) a
    have H := prefix_add x l (M-l)
    rw [Nat.add_sub_of_le hl] at H
    rw [H,List.take_left' (prefix_length _ _)]
  have hbound (v : Fin N → Fin 2) (hv : good v) :
      fairRootLaw ℕ {x | test v (fun i : Fin M => x i.val)} ≤ ENNReal.ofReal ((2 : ℝ)^(-t)) := by
    obtain ⟨C,hC,hp⟩ := hv
    let p : C := ⟨(List.ofFn v).foldl step s,hp⟩
    let Y := y-blindDriftWordWeight k F s (List.ofFn v)
    have H := hband C hC p a d w n Y t
    exact (measure_mono (fun x hx => by
      have hcut (i : Fin n) : finiteClassPrefixWeight step (blindDriftIncrementInt F) hC p x
          (a+(i.val+1)*d) = blindDriftWordWeight k F p.val ((prefixList x M).take (a+(i.val+1)*d)) := by
        rw [htake x i]
        exact blindClassWeight_eq k F C hC p _
      change 2*κ*n+t ≤ (bandHitCount (fun i : Fin n => decide (
        Y ≤ finiteClassPrefixWeight step (blindDriftIncrementInt F) hC p x (a+(i.val+1)*d) ∧
          finiteClassPrefixWeight step (blindDriftIncrementInt F) hC p x (a+(i.val+1)*d) < Y+w)) : ℝ)
      simp only [hcut]
      exact hx)).trans H
  apply (measure_mono ?_).trans (fairRoot_finiteContinuation_le N M good test _ hbound)
  rintro x ⟨hx,ht⟩
  refine ⟨hx,?_⟩
  have he (i : Fin n) :
      let V := blindDriftWordWeight k F s (prefixList x (N+a+(i.val+1)*d))
      let P := (prefixList x N).foldl step s
      V = blindDriftWordWeight k F s (prefixList x N)+
        blindDriftWordWeight k F P ((prefixList (fun j => x (N+j)) M).take (a+(i.val+1)*d)) := by
    intro V P
    change blindDriftWordWeight k F s (prefixList x (N+a+(i.val+1)*d)) = _
    rw [htake,add_assoc,prefix_add,blindDriftWordWeight,rejoiningPathWeight_append]
    rfl
  have hword : (fun i : Fin n => decide (hit x i.val)) =
      (fun i : Fin n => decide (
        let p := (List.ofFn (fun j : Fin N => x j.val)).foldl step s
        let Y := y-blindDriftWordWeight k F s (List.ofFn (fun j : Fin N => x j.val))
        let W := blindDriftWordWeight k F p
          ((List.ofFn (fun j : Fin M => x (N+j.val))).take (a+(i.val+1)*d))
        Y ≤ W ∧ W < Y+w)) := by
    funext i
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    unfold hit
    dsimp only
    rw [he i]
    simp only [prefixList]
    omega
  change 2*κ*n+t ≤ (bandHitCount (fun i : Fin n => decide (hit x i.val)) : ℝ) at ht
  rw [hword] at ht
  exact ht

end
end Agafonov.Algthermo.Heads
