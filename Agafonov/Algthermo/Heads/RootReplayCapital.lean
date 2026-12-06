module
public import Agafonov.Algthermo.Heads.BlockReplay
public import Agafonov.Algthermo.Heads.WindowCapitalLaw
public import Agafonov.Algthermo.Heads.RootReplayCylinders
public import Agafonov.Algthermo.Heads.WeightedReplayTree
@[expose] public section

/-!
# Fresh-root block capital in a fixed environment

The finite data-cell bound for the adaptive three-head separation
(§7) counts capital only at fresh roots. The controller continues
to read and move at all positions. For a fixed incoming configuration
this masked product has a Markov tail under the independent data law.
-/

namespace Agafonov.Algthermo.Heads

open Function MeasureTheory Multihead Algthermo
open scoped BigOperators ENNReal Classical

noncomputable section

/-- The local replay pays a factor only at a new data root. The
old word and the leader prefix determine the pre-read state. -/
def rootReplayFactor {I : Type*} {q k : ℕ} (G : AdaptiveMultiheadGambler (Fin 2) (Fin q) k)
    (address : ℕ → Option I) (old : Finset ℕ) (v : List (Fin 2))
    (s : Fin q) (p : Fin k → ℕ) (w : List (Fin 2)) (b : Fin 2) : ℝ :=
  if freshReplayCell address old v.length w.length then G.factor (blockTrace G v s p w).state b else 1

private theorem rootReplayFactor_nonneg {I : Type*} {q k : ℕ} (G : AdaptiveMultiheadGambler (Fin 2) (Fin q) k)
    (address : ℕ → Option I) (old : Finset ℕ) (v : List (Fin 2))
    (s : Fin q) (p : Fin k → ℕ) (w : List (Fin 2)) (b : Fin 2) :
    0 ≤ rootReplayFactor G address old v s p w b := by
  unfold rootReplayFactor
  split
  · exact G.factor_nonneg _ _
  · norm_num

private theorem rootReplay_row {I : Type*} [DecidableEq I] {q k : ℕ}
    (G : AdaptiveMultiheadGambler (Fin 2) (Fin q) k)
    (address : ℕ → Option I) (offset : ℕ → Fin 2) (old : Finset ℕ) (v : old → Fin 2)
    (V : List (Fin 2)) (s : Fin q) (p : Fin k → ℕ) {n : ℕ} (w : Fin n → Fin 2) :
    (∑ b : Fin 2, fairRootLaw I (rootReplayCylinder address offset old v V.length (Fin.snoc w b)) *
      ENNReal.ofReal (rootReplayFactor G address old V s p (List.ofFn w) b)) =
      fairRootLaw I (rootReplayCylinder address offset old v V.length w) := by
  by_cases h : freshReplayCell address old V.length n
  · simp only [rootReplayFactor,List.length_ofFn,ite_eq_left h]
    simp_rw [rootReplayCylinder_fresh address offset old v V.length w _ h,mul_assoc]
    rw [← Finset.mul_sum,← Finset.mul_sum,
      ← ENNReal.ofReal_sum_of_nonneg (fun b _ => G.factor_nonneg _ b)]
    simp only [G.sum_factor,Fintype.card_fin,Nat.cast_ofNat,ENNReal.ofReal_ofNat]
    rw [ENNReal.inv_mul_cancel (by norm_num) (by norm_num),mul_one]
  · simp only [rootReplayFactor,List.length_ofFn,ite_eq_right h,ENNReal.ofReal_one,mul_one]
    exact rootReplayCylinder_extension_sum address offset old v V.length w

/-- In the actual old tape and new leader block, the masked replay
multiplier exceeds a positive threshold with probability at most its
reciprocal, for every fixed incoming state and cursor vector. -/
theorem rootReplayCapital_tail {I : Type*} [DecidableEq I] (address : ℕ → Option I)
    (offset : ℕ → Fin 2) {q k : ℕ} (G : AdaptiveMultiheadGambler (Fin 2) (Fin q) k)
    (s : Fin q) (p : Fin k → ℕ) (N L : ℕ) (T : ℝ) (hT : 0 < T) :
    let x := addressedCell address offset
    let old := oldReadWindow N L p
    fairRootLaw I {z | T ≤ causalWordMultiplier (rootReplayFactor G address old (prefixList (x z) N) s p)
      [] (prefixList (fun i => x z (N+i)) L)} ≤ ENNReal.ofReal (1/T) := by
  intro x old
  let X (z : I → Fin 2) (i : old) := x z i.val
  let Y (z : I → Fin 2) (i : Fin L) := x z (N+i.val)
  let pad (v : old → Fin 2) (i : ℕ) := if hi : i ∈ old then v ⟨i,hi⟩ else 0
  let f (v : old → Fin 2) := rootReplayFactor G address old (prefixList (pad v) N) s p
  let C (v : old → Fin 2) (n : ℕ) (w : Fin n → Fin 2) :=
    rootReplayCylinder address offset old v N w
  have hreplay (z : I → Fin 2) (w : List (Fin 2)) (hw : w.length ≤ L) (b : Fin 2) :
      rootReplayFactor G address old (prefixList (x z) N) s p w b = f (X z) w b := by
    have hstate := (blockTrace_local G (prefixList (x z) N) (prefixList (pad (X z)) N)
      (by simp) s p w (by
        intro i t ht hleft hright
        have htN : t < N := by simpa only [prefix_length] using ht
        have htold : t ∈ old := Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr htN,i,hleft,hright.trans (Nat.add_le_add_left hw _)⟩
        simp [prefixList,pad,X,htold])).1
    simp only [f,rootReplayFactor,prefix_length,hstate]
  have heval (z : I → Fin 2) (u w : List (Fin 2)) (h : u.length+w.length ≤ L) :
      causalWordMultiplier (rootReplayFactor G address old (prefixList (x z) N) s p) u w =
        causalWordMultiplier (f (X z)) u w := by
    induction w generalizing u with
    | nil => rfl
    | cons b w ih =>
      simp only [causalWordMultiplier,hreplay z u (by simp only [List.length_cons] at h; omega) b]
      rw [ih]
      simp only [List.length_append,List.length_cons,List.length_nil] at h ⊢
      omega
  have he : {z | T ≤ causalWordMultiplier (rootReplayFactor G address old (prefixList (x z) N) s p)
      [] (prefixList (fun i => x z (N+i)) L)} =
      ⋃ v : old → Fin 2, ⋃ w : Fin L → Fin 2,
        if T ≤ causalWordMultiplier (f v) [] (List.ofFn w) then C v L w else ∅ := by
    ext z
    simp only [Set.mem_ofPred_eq,Set.mem_iUnion]
    change (T ≤ causalWordMultiplier _ [] (List.ofFn (Y z))) ↔ _
    rw [heval z [] (List.ofFn (Y z)) (by simp)]
    constructor
    · intro h
      refine ⟨X z,Y z,?_⟩
      rw [ite_eq_left (show T ≤ causalWordMultiplier (f (X z)) [] (List.ofFn (Y z)) from h)]
      exact ⟨fun _ => rfl,fun _ => rfl⟩
    · rintro ⟨v,w,h⟩
      split at h
      next ht =>
        have hv : X z = v := funext h.1
        have hw : Y z = w := funext h.2
        simpa only [← hv,← hw] using ht
      next => exact (Set.notMem_empty z h).elim
  have hsum : (∑ v : old → Fin 2, fairRootLaw I (C v 0 Fin.elim0)) = 1 := by
    have hu : (⋃ v, C v 0 Fin.elim0) = Set.univ := by
      ext z
      exact ⟨fun _ => Set.mem_univ z,fun _ => Set.mem_iUnion.mpr ⟨X z,fun _ => rfl,fun i => i.elim0⟩⟩
    have hd : Pairwise (Disjoint on fun v => C v 0 Fin.elim0) := by
      intro v w h
      exact Set.disjoint_left.mpr (fun _ hv hw => h ((funext hv.1).symm.trans (funext hw.1)))
    calc
      _ = ∑' v : old → Fin 2, fairRootLaw I (C v 0 Fin.elim0) := (tsum_fintype _).symm
      _ = fairRootLaw I (⋃ v, C v 0 Fin.elim0) := (measure_iUnion hd
        (fun v => rootReplayCylinder_measurable address offset old v N Fin.elim0)).symm
      _ = _ := by rw [hu,measure_univ]
  rw [he]
  calc
    _ ≤ ∑ v : old → Fin 2, ∑ w : Fin L → Fin 2,
        if T ≤ causalWordMultiplier (f v) [] (List.ofFn w) then fairRootLaw I (C v L w) else 0 := by
      refine (measure_iUnion_fintype_le _ _).trans (Finset.sum_le_sum (fun v _ => ?_))
      refine (measure_iUnion_fintype_le _ _).trans_eq (Finset.sum_congr rfl (fun w _ => ?_))
      split <;> simp_all
    _ ≤ ∑ v : old → Fin 2, fairRootLaw I (C v 0 Fin.elim0)*ENNReal.ofReal (1/T) := by
      apply Finset.sum_le_sum
      intro v _
      exact weightedReplayTree_tail (fun n w => fairRootLaw I (C v n w)) (f v)
        (rootReplayFactor_nonneg G address old (prefixList (pad v) N) s p)
        (fun n w => by simpa only [C,f,prefix_length] using
          rootReplay_row G address offset old v (prefixList (pad v) N) s p w) L T hT
    _ = _ := by rw [← Finset.sum_mul,hsum,one_mul]

end
end Agafonov.Algthermo.Heads
