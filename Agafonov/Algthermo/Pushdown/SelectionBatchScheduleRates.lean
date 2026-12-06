module
public import Agafonov.Algthermo.Pushdown.SelectionBatchSchedule
public import Agafonov.Algthermo.Pushdown.SelectionOutputBias
public import Mathlib.Tactic.FieldSimp
@[expose] public section

/-! # Uniform selection and bias on arbitrary prefixes of repeated batches

Theorem 8.3.
-/

namespace Agafonov.Algthermo.Pushdown

open Agafonov Agafonov.Algthermo.Storage Agafonov.Algthermo.Storage.ContextFreeSelection
open Filter
open scoped BigOperators Classical
noncomputable section

def batchReset (w : Word) : Prop :=
  ∀ v, macroSelector.decision (w++v) = macroSelector.decision v

theorem batchReset_append {u v : Word} (hu : batchReset u) (hv : batchReset v) :
    batchReset (u++v) := by
  intro w
  rw [List.append_assoc,hu,hv]

theorem macroBatchWord_reset (j : ℕ) : batchReset (macroBatchWord j) := by
  unfold macroBatchWord
  generalize macroBatch j = l
  induction l with
  | nil => intro v; rfl
  | cons a l ih =>
    rw [List.flatMap_cons]
    exact batchReset_append (macroDecision_stage_restart a) ih

theorem repeatBatch_reset (w : Word) (h : batchReset w) (k : ℕ) :
    batchReset (repeatBatch w k) := by
  induction k with
  | zero => intro v; rfl
  | succ k ih =>
    exact batchReset_append ih h

theorem macroBatchLevel_reset (j : ℕ) : batchReset (macroBatchLevel j) :=
  repeatBatch_reset _ (macroBatchWord_reset j) _

theorem macroBatchHorizon_reset (J : ℕ) : batchReset (stageJoin macroBatchLevel J) := by
  induction J with
  | zero => intro v; rfl
  | succ J ih =>
    rw [stageJoin_succ]
    exact batchReset_append ih (macroBatchLevel_reset (J+1))

/-- At a reset point, selection factors across an arbitrary suffix. -/
theorem batchSelected_append (u v : Word) (h : batchReset u) :
    selectedWord macroSelector.decision (u++v) =
      selectedWord macroSelector.decision u ++ selectedWord macroSelector.decision v :=
  indexedSelection_append_restart _ _ _ h

private theorem selectedLength_le_input (w : Word) :
    (selectedWord macroSelector.decision w).length ≤ w.length := by
  let x : Tape := fun i => (w[i]?).getD 0
  have he : prefixList x w.length = w := by
    apply List.ext_getElem
    · exact prefix_length _ _
    · intro i hi hj
      have H : w[i]? = some w[i] := List.getElem?_eq_getElem hj
      calc
        _ = (w[i]?).getD 0 := List.getElem_ofFn
          (f := fun j : Fin w.length => (w[j.val]?).getD 0) hi
        _ = w[i] := by rw [H, Option.getD_some]
  simpa only [he] using selectedWord_tape_length_le macroSelector.decision x w.length

/-- Exact selected length in one complete batch. -/
theorem macroBatchWord_selectedLength (j : ℕ) :
    ((selectedWord macroSelector.decision (macroBatchWord j)).length : ℝ) =
      macroBatchSelectedLength j := by
  unfold macroBatchWord macroBatchSelectedLength
  rw [macroSelectedWord_stages]
  have he : (fun w : List Macro => selectedWord macroSelector.decision (stageWord w)) = stageOutput :=
    funext macroSelectedWord_eq_stageOutput
  rw [he]
  generalize macroBatch j = l
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.flatMap_cons,List.length_append,Nat.cast_add,ih,List.map_cons,List.sum_cons]

/-- Exact selected zero count in one complete batch. -/
theorem macroBatchWord_selectedZeros (j : ℕ) :
    ((selectedWord macroSelector.decision (macroBatchWord j)).count 0 : ℝ) =
      macroBatchSelectedZeros j := by
  unfold macroBatchWord macroBatchSelectedZeros
  rw [macroSelectedWord_stages]
  have he : (fun w : List Macro => selectedWord macroSelector.decision (stageWord w)) = stageOutput :=
    funext macroSelectedWord_eq_stageOutput
  rw [he]
  generalize macroBatch j = l
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.flatMap_cons,List.count_append,Nat.cast_add,ih,List.map_cons,List.sum_cons]

/-- The rate and bias inequalities for a union of complete batches. -/
def completeBatchRates (w : Word) : Prop :=
  (w.length : ℝ)/16 ≤ ((selectedWord macroSelector.decision w).length : ℝ) ∧
  9 * ((selectedWord macroSelector.decision w).length : ℝ) ≤
    16 * ((selectedWord macroSelector.decision w).count 0 : ℝ)

theorem macroBatchWord_rates (j : ℕ) : completeBatchRates (macroBatchWord j) := by
  unfold completeBatchRates
  rw [macroBatchWord_length,macroBatchWord_selectedLength,macroBatchWord_selectedZeros]
  have h := macroBatch_selection_rates j
  constructor
  · push_cast
    linarith only [h.1]
  · exact h.2

theorem completeBatchRates_append {u v : Word} (hR : batchReset u)
    (hu : completeBatchRates u) (hv : completeBatchRates v) : completeBatchRates (u++v) := by
  unfold completeBatchRates at hu hv ⊢
  rw [batchSelected_append u v hR,List.length_append,List.length_append,List.count_append]
  push_cast
  constructor <;> linarith only [hu.1,hu.2,hv.1,hv.2]

theorem repeatBatch_rates (w : Word) (hR : batchReset w) (h : completeBatchRates w)
    (k : ℕ) : completeBatchRates (repeatBatch w k) := by
  induction k with
  | zero =>
    change completeBatchRates ([] : Word)
    have hs : selectedWord macroSelector.decision [] = [] := by
      simpa only [prefix_zero] using
        selectedWord_tape_zero macroSelector.decision (fun _ => 0)
    norm_num [completeBatchRates, hs]
  | succ k ih =>
    exact completeBatchRates_append (repeatBatch_reset w hR k) ih h

theorem macroBatchLevel_rates (j : ℕ) : completeBatchRates (macroBatchLevel j) :=
  repeatBatch_rates _ (macroBatchWord_reset j) (macroBatchWord_rates j) _

theorem macroBatchHorizon_rates (J : ℕ) : completeBatchRates (stageJoin macroBatchLevel J) := by
  induction J with
  | zero =>
    change completeBatchRates ([] : Word)
    have hs : selectedWord macroSelector.decision [] = [] := by
      simpa only [prefix_zero] using
        selectedWord_tape_zero macroSelector.decision (fun _ => 0)
    norm_num [completeBatchRates, hs]
  | succ J ih =>
    rw [stageJoin_succ]
    exact completeBatchRates_append (macroBatchHorizon_reset J) ih (macroBatchLevel_rates (J+1))

/-- A missing fraction of a single batch can be made arbitrarily small
relative to the consumed prefix. -/
theorem macroBatch_suffix_small (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ J, macroBatchHorizon J ≤ n → n < macroBatchHorizon (J+1) →
      (macroBatchWord (J+1)).length ≤ ε*(n:ℝ) := by
  obtain ⟨K,hK⟩ := exists_nat_gt (16/ε)
  let B := K+1
  have hB : 1 ≤ B := by dsimp [B]; omega
  have hBK : 16/ε < (B:ℝ) := hK.trans_le (by exact_mod_cast Nat.le_succ K)
  apply eventually_atTop.mpr
  refine ⟨macroBatchHorizon B,?_⟩
  intro n hn J hN hJ
  have hBJ := macroBatch_geometry_index n J B hn hJ
  have hJpos : 0 < J := by omega
  have hJge : (B:ℝ) ≤ J := by exact_mod_cast hBJ
  have hJone : 1 ≤ (J:ℝ) := by exact_mod_cast (show 1 ≤ J from hJpos)
  have hbig : 16 ≤ ε*(J:ℝ)*(J:ℝ) := by
    have hA : 16 < ε*(B:ℝ) := by
      have H := (div_lt_iff₀ hε).mp hBK
      linarith only [H]
    have hC : 16 ≤ ε*(J:ℝ) := hA.le.trans (mul_le_mul_of_nonneg_left hJge hε.le)
    exact hC.trans (by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hJone
        (mul_nonneg hε.le (Nat.cast_nonneg J)))
  have hlast : ((J*J*(macroBatchWord J).length : ℕ):ℝ) ≤ n :=
    Nat.cast_le.mpr ((macroBatchHorizon_last J hJpos).trans hN)
  have hgrowth : ((macroBatchWord (J+1)).length : ℝ) ≤ 16*((macroBatchWord J).length:ℝ) := by
    exact_mod_cast macroBatchWord_growth J hJpos
  calc
    _ ≤ 16*((macroBatchWord J).length:ℝ) := hgrowth
    _ ≤ (ε*(J:ℝ)*(J:ℝ))*((macroBatchWord J).length:ℝ) :=
      mul_le_mul_of_nonneg_right hbig (Nat.cast_nonneg _)
    _ ≤ ε*(n:ℝ) := by
      push_cast at hlast
      calc
        _ = ε*((J:ℝ)*(J:ℝ)*((macroBatchWord J).length:ℝ)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hlast hε.le

/-- At every prefix the omitted tail costs at most its physical length
in the two exact batch inequalities. -/
theorem macroBatch_prefix_rates (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      (n:ℝ)/16 - ε*(n:ℝ) ≤ ((selectedWord macroSelector.decision
        (prefixList macroBatchTape n)).length : ℝ) ∧
      (9/16 : ℝ)*((selectedWord macroSelector.decision
        (prefixList macroBatchTape n)).length : ℝ) ≤
        ((selectedWord macroSelector.decision (prefixList macroBatchTape n)).count 0 : ℝ) +
          ε*(n:ℝ) := by
  filter_upwards [macroBatch_suffix_small ε hε] with n hn
  obtain ⟨J,k,r,_,hr,hJ,hJ',hw,_⟩ := macroBatch_prefix_geometry n
  let u := stageJoin macroBatchLevel J ++ repeatBatch (macroBatchWord (J+1)) k
  have huReset : batchReset u := batchReset_append (macroBatchHorizon_reset J)
    (repeatBatch_reset _ (macroBatchWord_reset _) _)
  have hu : completeBatchRates u :=
    completeBatchRates_append (macroBatchHorizon_reset J) (macroBatchHorizon_rates J)
      (repeatBatch_rates _ (macroBatchWord_reset _) (macroBatchWord_rates _) _)
  have huword : prefixList macroBatchTape n = u++r := hw
  have hLen : (n:ℝ) = (u.length:ℝ) + (r.length:ℝ) := by
    have h := congrArg List.length huword
    rw [prefix_length,List.length_append] at h
    exact_mod_cast h
  have hTail : (r.length:ℝ) ≤ ε*(n:ℝ) :=
    (Nat.cast_le.mpr hr.le).trans (hn J hJ hJ')
  have hSel : ((selectedWord macroSelector.decision r).length : ℝ) ≤ (r.length:ℝ) :=
    Nat.cast_le.mpr (selectedLength_le_input r)
  unfold completeBatchRates at hu
  rw [huword,batchSelected_append u r huReset,List.length_append,List.count_append]
  push_cast
  have hr0 : (0:ℝ) ≤ r.length := Nat.cast_nonneg _
  have hs0 : (0:ℝ) ≤ (selectedWord macroSelector.decision r).length := Nat.cast_nonneg _
  have hc0 : (0:ℝ) ≤ (selectedWord macroSelector.decision r).count 0 := Nat.cast_nonneg _
  constructor <;> linarith only [hu.1,hu.2,hLen,hTail,hSel,hr0,hs0,hc0]

theorem macroBatch_lower_density :
    (1/16 : ℝ) ≤ selectionDensity macroSelector.decision macroBatchTape := by
  let f (n : ℕ) := ((selectedWord macroSelector.decision (prefixList macroBatchTape n)).length : ℝ)/(n:ℝ)
  have hf0 (n : ℕ) : 0 ≤ f n := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hf1 (n : ℕ) : f n ≤ 1 := by
    by_cases h : n = 0
    · simp [f,h]
    · have hp : (0:ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero h)
      exact (div_le_iff₀ hp).mpr (by
        simpa using (Nat.cast_le.mpr (selectedWord_tape_length_le macroSelector.decision macroBatchTape n) :
          ((selectedWord macroSelector.decision (prefixList macroBatchTape n)).length:ℝ) ≤ (n:ℝ)))
  have hfb : (atTop : Filter ℕ).IsBoundedUnder (· ≥ ·) f :=
    Filter.isBoundedUnder_of ⟨0,hf0⟩
  have hfc : (atTop : Filter ℕ).IsCoboundedUnder (· ≥ ·) f :=
    IsCoboundedUnder.of_frequently_le (a := (1:ℝ)) (Frequently.of_forall hf1)
  change (1/16:ℝ) ≤ liminf f atTop
  apply (le_liminf_iff' hfc hfb).2
  intro y hy
  let ε := (1/16:ℝ)-y
  have hε : 0 < ε := sub_pos.mpr hy
  filter_upwards [macroBatch_prefix_rates ε hε,eventually_ge_atTop 1] with n hn hnpos
  have hp : (0:ℝ) < n := Nat.cast_pos.mpr (by omega)
  apply (le_div_iff₀ hp).mpr
  have h := hn.1
  dsimp only [ε] at h
  nlinarith only [h]

theorem macroBatch_output_defect (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in atTop,
      (9/16:ℝ)*((selectedWord macroSelector.decision (prefixList macroBatchTape n)).length:ℝ) ≤
        ((selectedWord macroSelector.decision (prefixList macroBatchTape n)).count 0:ℝ) + ε*(n:ℝ) :=
  (macroBatch_prefix_rates ε hε).mono (fun _ h => h.2)

end
end Agafonov.Algthermo.Pushdown
