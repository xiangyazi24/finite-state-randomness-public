module
public import Agafonov.Algthermo.StorageGibbs.ReadScores
public import Agafonov.Algthermo.MirrorStageGeometry
@[expose] public section

/-!
# Square-root cost from dyadic capture lengths

Only complete stage scores are needed for the prefix bound in
Theorem 7.6 of the half-barrier paper. A mass monotonicity inequality
then covers a prefix ending inside a stage.
-/

namespace Agafonov.Algthermo.StorageGibbs

open Algthermo.Storage

noncomputable section

/-- The tape's prefix at a stage endpoint is the assembled stage word. -/
theorem prefixList_concatenate_endpoint (stage : ℕ → Word)
    (hstage : ∀ j, 0 < (stage (j+1)).length) (j : ℕ) :
    prefixList (concatenate stage) (stageAssembly stage j).length = stageAssembly stage j := by
  apply List.ext_getElem
  · exact prefix_length _ _
  · intro i _ hi
    simp only [prefixList, List.getElem_ofFn]
    rw [concatenate_agrees_assembly stage hstage j i hi, List.getElem?_eq_getElem hi,
      Option.getD_some]

/-- A dyadic endpoint cost gives the required square-root prefix bound. -/
theorem sublinearCost_of_stage_mass {C : Type} (M : Control C) (bet : C → Wager)
    (stage : ℕ → Word) (hstage : ∀ j, (2^(j+1))^2 ≤ (stage (j+1)).length)
    (hend : ∀ j, (1/2 : ℝ)^(2^(j+1) : ℕ) ≤ mass M .early bet
      (stageAssembly stage j)) :
    sublinearCost (mass M .early bet) (concatenate stage) := by
  let x := concatenate stage
  let H (j : ℕ) := (stageAssembly stage j).length
  have hpos (j : ℕ) : 0 < (stage (j+1)).length := (by positivity :
    0 < (2^(j+1) : ℕ)^2).trans_le (hstage j)
  intro n hn
  have ex : ∃ j, n ≤ H (j+1) :=
    ⟨n, (Nat.le_succ _).trans (stageAssembly_length_ge stage hpos _)⟩
  let j := Nat.find ex
  have hEnd : n ≤ H (j+1) := Nat.find_spec ex
  have hBegin : H j ≤ n := by
    cases hj : j with
    | zero => simp [H, stageAssembly]
    | succ l =>
        have hmin := Nat.find_min ex (show l < Nat.find ex by change l < j; omega)
        exact (Nat.le_of_lt (Nat.lt_of_not_ge hmin))
  have hMass : (1/2 : ℝ)^(2^(j+2) : ℕ) ≤ mass M .early bet (prefixList x n) := by
    have h := hend (j+1)
    rw [← prefixList_concatenate_endpoint stage hpos (j+1)] at h
    exact h.trans (storageMass_tape_mono M .early bet x n (H (j+1)) hEnd)
  refine ⟨(show 0 < (1/2 : ℝ)^(2^(j+2) : ℕ) by positivity).trans_le hMass, ?_⟩
  have hlog := Real.log_le_log (by positivity : 0 < (1/2 : ℝ)^(2^(j+2) : ℕ)) hMass
  rw [Real.log_pow, one_div, Real.log_inv] at hlog
  have hCost : logBits (1 / mass M .early bet (prefixList x n)) ≤
      ((2^(j+2) : ℕ) : ℝ) := by
    unfold logBits
    rw [one_div, Real.log_inv]
    apply (div_le_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < 2))).mpr
    linarith only [hlog]
  refine hCost.trans ?_
  cases hj : j with
  | zero =>
      simp only [zero_add]
      norm_num
  | succ l =>
      have hL : (2^(l+1) : ℕ)^2 ≤ n := by
        apply (hstage l).trans
        rw [hj] at hBegin
        exact (by simp [H, stageAssembly_succ] : (stage (l+1)).length ≤ H (l+1)).trans hBegin
      have hL' : ((2 : ℝ)^(l+1))^2 ≤ (n : ℝ) := by exact_mod_cast hL
      have hR : (2 : ℝ)^(l+1) ≤ Real.sqrt (n : ℝ) := by
        rw [← Real.sqrt_sq (show 0 ≤ (2 : ℝ)^(l+1) by positivity)]
        exact Real.sqrt_le_sqrt hL'
      rw [Nat.cast_pow, Nat.cast_ofNat, pow_add (2 : ℝ) (l+1) 2]
      norm_num
      linarith

end

end Agafonov.Algthermo.StorageGibbs
