module
public import Agafonov.Algthermo.StorageGibbs.CopyDiscrepancy
public import Agafonov.Algthermo.MirrorStageGeometry
public import Agafonov.Algthermo.StorageAlternatives
@[expose] public section

/-!
# Normality of repeated-prefix stage tapes

The repeated-prefix lemma in the half-barrier paper, §7.2, applies
to any schedule of dyadic prefixes and their reversals whose stage
lengths are at least quadratic in the length of a copy.
-/

namespace Agafonov.Algthermo.StorageGibbs

open Algthermo.Storage

noncomputable section

private def agreesWord (x : Tape) (a : ℕ) (v : Word) : Prop :=
  ∀ i < v.length, x (a+i) = v[i]?.getD 0

private theorem agreesWord_append {x : Tape} {a : ℕ} {u v : Word}
    (h : agreesWord x a (u ++ v)) :
    agreesWord x a u ∧ agreesWord x (a+u.length) v := by
  constructor
  · intro i hi
    rw [h i (by simp; omega), List.getElem?_append_left hi]
  · intro i hi
    have he := h (u.length+i) (by simp; omega)
    rw [List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left] at he
    simpa only [Nat.add_assoc] using he

private theorem chunkDiscrepancy (x : Tape) (w : Word) (L : ℕ) (ε : ℝ)
    (F : List Word) (hε : 0 ≤ ε)
    (hlen : ∀ v ∈ F, v.length = L)
    (hgood : ∀ v ∈ F, ∀ a, agreesWord x a v → copyDiscrepancy x w a L ≤ ε * L) :
    ∀ a n, n ≤ F.flatten.length → agreesWord x a F.flatten →
      copyDiscrepancy x w a n ≤ ε * n +
        if n < F.flatten.length then (2 : ℝ)^w.length * L else 0 := by
  induction F with
  | nil =>
      intro a n h _
      have hn : n = 0 := by simpa using h
      simp [hn, copyDiscrepancy, cutSegmentCount]
  | cons v F ih =>
      intro a n hn hx
      have hv := hlen v (by simp)
      have hsplit := agreesWord_append hx
      simp only [List.flatten_cons, List.length_append, hv] at hn ⊢
      by_cases hs : n < L
      · rw [ite_eq_left (by omega)]
        have hb := copyDiscrepancy_le_length x w a n
        have hle : (n : ℝ) ≤ L := by exact_mod_cast hs.le
        have hmul := mul_le_mul_of_nonneg_left hle
          (show (0 : ℝ) ≤ (2 : ℝ)^w.length by positivity)
        have hεn : 0 ≤ ε * (n : ℝ) := mul_nonneg hε (Nat.cast_nonneg n)
        linarith only [hb, hmul, hεn]
      · have hl : L ≤ n := by omega
        have hf := ih (fun v h => hlen v (by simp [h]))
          (fun v h => hgood v (by simp [h])) (a+L) (n-L) (by omega)
          (by simpa only [hv] using hsplit.2)
        have hv' := hgood v (by simp) a hsplit.1
        have ht := copyDiscrepancy_add_le x w a L (n-L)
        rw [Nat.add_sub_of_le hl] at ht
        have hsum : (L : ℝ) + ((n-L : ℕ) : ℝ) = n := by
          exact_mod_cast Nat.add_sub_of_le hl
        have hiff : n-L < F.flatten.length ↔ n < L+F.flatten.length := by omega
        simp only [hiff] at hf
        linarith only [ht, hf, hv', congrArg (ε * ·) hsum]

/-- A concatenation of dyadic prefix copies and reverse copies is normal
when the preceding complete stage dominates the length of the next copy. -/
theorem repeatedPrefix_isNormal (y : Tape) (hy : IsNormal y) (chunks : ℕ → List Word)
    (hcopies : ∀ j, ∀ v ∈ chunks j,
      v = prefixList y (2^j) ∨ v = (prefixList y (2^j)).reverse)
    (hlen : ∀ j, (2^(j+1))^2 ≤ (chunks (j+1)).flatten.length) :
    IsNormal (concatenate fun j => (chunks j).flatten) := by
  intro w e he
  let stage := fun j => (chunks j).flatten
  let x := concatenate stage
  let H := fun j => (stageAssembly stage j).length
  let q : ℝ := 2^w.length
  let ε := 1 / (4 * (e : ℝ))
  have heR : (0 : ℝ) < e := by exact_mod_cast he
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hq : 0 ≤ q := by dsimp [q]; positivity
  obtain ⟨N, hgood⟩ := normal_copyDiscrepancy hy w ε hε
  obtain ⟨M, hM⟩ := exists_nat_ge (2*q / ε)
  let J := max (max N M) 1
  have hJpos : 0 < J := (by omega : 0 < 1).trans_le (le_max_right _ _)
  have hStage (j : ℕ) : 0 < (stage (j+1)).length :=
    (by positivity : 0 < (2^(j+1) : ℕ)^2).trans_le (hlen j)
  have hHstep (j : ℕ) : H (j+1) = H j + (stage (j+1)).length := by
    simp [H, stageAssembly_succ]
  have hHmono : Monotone H := monotone_nat_of_le_succ (fun j => by rw [hHstep]; omega)
  have hHlower (j : ℕ) (hj : 0 < j) : (2^j)^2 ≤ H j := by
    obtain ⟨l, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
    rw [hHstep]
    exact (hlen l).trans (Nat.le_add_left _ _)
  have hPiece (j : ℕ) (hj : J ≤ j) (n : ℕ) (hn : n ≤ (stage (j+1)).length) :
      copyDiscrepancy x w (H j) n ≤ ε*n +
        if n < (stage (j+1)).length then q * (2 : ℝ)^(j+1) else 0 := by
    have hNj : N ≤ j := (le_max_left N M).trans ((le_max_left _ _).trans hj)
    have hN : N ≤ 2^(j+1) := hNj.trans
      ((show j < 2^j from Nat.lt_two_pow_self).le.trans (by rw [pow_succ]; omega))
    have hread : agreesWord x (H j) (stage (j+1)) := by
      intro i hi
      exact concatenate_stage_symbol stage hStage j i hi
    have hlen' (v : Word) (hv : v ∈ chunks (j+1)) : v.length = 2^(j+1) := by
      rcases hcopies _ _ hv with h | h <;> simp [h]
    have hgood' (v : Word) (hv : v ∈ chunks (j+1)) (a : ℕ) (hv' : agreesWord x a v) :
        copyDiscrepancy x w a (2^(j+1)) ≤ ε * (2^(j+1) : ℕ) := by
      rcases hcopies _ _ hv with h | h
      · exact hgood _ hN _ _ false (by simpa [agreesWord, h] using hv')
      · exact hgood _ hN _ _ true (by simpa [agreesWord, h] using hv')
    have hc := chunkDiscrepancy x w (2^(j+1)) ε (chunks (j+1)) hε.le hlen' hgood' (H j) n hn hread
    simpa only [q, stage, Nat.cast_pow, Nat.cast_ofNat] using hc
  have hComplete (j : ℕ) (hj : J ≤ j) :
      copyDiscrepancy x w 0 (H j) ≤ q*H J + ε*H j := by
    induction j, hj using Nat.le_induction with
    | base =>
        exact (copyDiscrepancy_le_length x w 0 (H J)).trans
          (le_add_of_nonneg_right (mul_nonneg hε.le (Nat.cast_nonneg _)))
    | succ j hj ih =>
        have hp := hPiece j hj (stage (j+1)).length le_rfl
        rw [ite_eq_right (lt_irrefl _), add_zero] at hp
        rw [hHstep, Nat.cast_add]
        have h := copyDiscrepancy_add_le x w 0 (H j) (stage (j+1)).length
        simp only [zero_add] at h
        linarith only [h, ih, hp]
  obtain ⟨K, hK⟩ := exists_nat_ge (q*H J / ε)
  refine ⟨max K (H J), ?_⟩
  intro n hn
  have ex : ∃ j, n < H (j+1) := ⟨n, (Nat.lt_succ_self n).trans_le
    (stageAssembly_length_ge stage hStage (n+1))⟩
  let j := Nat.find ex
  have hend : n < H (j+1) := Nat.find_spec ex
  have hbeg : H j ≤ n := by
    cases hj : j with
    | zero => simp [H, stageAssembly]
    | succ l =>
        have hh := Nat.find_min ex (show l < Nat.find ex by change l < j; omega)
        exact Nat.le_of_not_gt hh
  have hJj : J ≤ j := by
    by_contra h
    have hhh := hHmono (show j+1 ≤ J by omega)
    have hnJ : H J ≤ n := (le_max_right _ _).trans hn
    omega
  have hNf : (K : ℝ) ≤ n := by exact_mod_cast (le_max_left _ _).trans hn
  have hconst : q * H J ≤ ε * (n : ℝ) := by
    linarith only [(div_le_iff₀ hε).mp (hK.trans hNf)]
  have hcopy : q * (2 : ℝ)^(j+1) ≤ ε * (n : ℝ) := by
    have hsize : (M : ℝ) ≤ (2 : ℝ)^j := by
      exact_mod_cast (le_max_right N M).trans ((le_max_left _ _).trans
        (hJj.trans (show j < 2^j from Nat.lt_two_pow_self).le))
    have hco := (div_le_iff₀ hε).mp (hM.trans hsize)
    have hprod := mul_le_mul_of_nonneg_right hco (show (0 : ℝ) ≤ (2 : ℝ)^j by positivity)
    have hpow : ((2 : ℝ)^j)^2 ≤ (n : ℝ) := by
      exact_mod_cast (hHlower j (hJpos.trans_le hJj)).trans hbeg
    have hb := mul_le_mul_of_nonneg_left hpow hε.le
    rw [pow_succ]
    linarith only [hprod, hb]
  let t := n-H j
  have ht : H j+t = n := Nat.add_sub_of_le hbeg
  have ht' : t < (stage (j+1)).length := by rw [hHstep] at hend; dsimp [t]; omega
  have hp := hPiece j hJj t ht'.le
  rw [ite_eq_left ht'] at hp
  have ha := copyDiscrepancy_add_le x w 0 (H j) t
  rw [ht, zero_add] at ha
  have htR : (H j : ℝ)+(t : ℝ) = n := by exact_mod_cast ht
  have hf : copyDiscrepancy x w 0 n ≤ 3*ε*n := by
    linarith only [ha, hp, hComplete j hJj, hconst, hcopy, congrArg (ε * ·) htR]
  have heps : (e : ℝ)*(3*ε) = 3/4 := by dsimp [ε]; field_simp [heR.ne']
  have hf' := mul_le_mul_of_nonneg_left hf heR.le
  rw [← mul_assoc, heps] at hf'
  have hb : cutSegmentCount x w 0 n = blockCount x w n := by
    simp only [cutSegmentCount, blockCount_eq_sum, zero_add]
  rw [copyDiscrepancy, hb] at hf'
  have hl := mul_le_mul_of_nonneg_left (neg_abs_le ((2 : ℝ)^w.length *
    blockCount x w n - n)) heR.le
  have hu := mul_le_mul_of_nonneg_left (le_abs_self ((2 : ℝ)^w.length *
    blockCount x w n - n)) heR.le
  have hnR : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have hUpper : (e : ℝ)*((2 : ℝ)^w.length * blockCount x w n) ≤ e*n+n := by
    linarith only [hf', hl, hu, hnR]
  have hLower : (e : ℝ)*n ≤ e*((2 : ℝ)^w.length * blockCount x w n)+n := by
    linarith only [hf', hl, hu, hnR]
  exact ⟨by exact_mod_cast hUpper, by exact_mod_cast hLower⟩

/-- The frozen queue tape is normal. -/
theorem queueTape_isNormal : IsNormal queueTape := by
  apply repeatedPrefix_isNormal lexTape lexTape_isNormal
    (fun j => List.replicate (2^j+1) (prefixList lexTape (2^j)))
  · intro j v hv
    exact Or.inl (List.eq_of_mem_replicate hv)
  · intro j
    have hh : (List.replicate (2^(j+1)+1) (prefixList lexTape (2^(j+1)))).flatten.length =
        (2^(j+1)+1)*2^(j+1) := by
      simp [List.length_flatten, List.map_replicate, List.sum_replicate]
    rw [hh,pow_two]
    exact Nat.mul_le_mul_right _ (Nat.le_succ _)

end

end Agafonov.Algthermo.StorageGibbs
