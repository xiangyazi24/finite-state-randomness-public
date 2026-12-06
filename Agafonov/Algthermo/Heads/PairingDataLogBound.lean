module
public import Agafonov.Algthermo.Heads.PairingBlockContacts
@[expose] public section

/-!
# Data decay estimates on a fixed physical grid

For the adaptive three-head separation (§7), fix one horizon and
tile its prefix with equal blocks. Add logarithmic gains through
complete blocks, charge all repeated roots to the actual contacts,
and pay for at most one incomplete block.
-/

namespace Agafonov.Algthermo.Heads

open Algthermo Multihead
open scoped BigOperators Classical

noncomputable section

private theorem positiveWordMultiplier (f : List (Fin 2) → Fin 2 → ℝ)
    (hf : ∀ u b, 0 < f u b) (u w : List (Fin 2)) :
    0 < causalWordMultiplier f u w := by
  induction w generalizing u with
  | nil => exact zero_lt_one
  | cons b w ih => exact mul_pos (hf u b) (ih (u++[b]))

private theorem binary_factor_pos {q k : ℕ} (G : AdaptiveMultiheadGambler (Fin 2) (Fin q) k)
    (hG : ∀ s b, 0 < G.bet s b) (s : Fin q) (b : Fin 2) :
    0 < G.factor s b := by
  unfold AdaptiveMultiheadGambler.factor
  rw [Fintype.card_fin]
  exact mul_pos (by norm_num) (by exact_mod_cast hG s b)

private theorem binary_factor_le {q k : ℕ} (G : AdaptiveMultiheadGambler (Fin 2) (Fin q) k)
    (s : Fin q) (b : Fin 2) : G.factor s b ≤ 2 :=
  (Finset.single_le_sum (fun c _ => G.factor_nonneg s c) (Finset.mem_univ b)).trans_eq
    (by simpa only [Fintype.card_fin,Nat.cast_ofNat] using G.sum_factor s)

/-- With positive wagers the data-only prefix product is positive. -/
theorem pairingDataCapital_pos {q k : ℕ} (G : AdaptiveMultiheadGambler (Fin 2) (Fin q) k)
    (hG : ∀ s b, 0 < G.bet s b) (w : List (Fin 2)) :
    0 < pairingDataCapital G w := by
  apply positiveWordMultiplier
  intro u b
  unfold pairingDataFactor
  split
  · exact binary_factor_pos G hG _ _
  · norm_num

private theorem pairingFreshDataCapital_pos {q k : ℕ} (G : AdaptiveMultiheadGambler (Fin 2) (Fin q) k)
    (hG : ∀ s b, 0 < G.bet s b) (s : Fin q) (p : Fin k → ℕ) (N L : ℕ) (x : PairingReferenceSpace) :
    0 < pairingFreshDataCapital G s p N L x := by
  apply positiveWordMultiplier
  intro u b
  unfold rootReplayFactor
  split
  · exact binary_factor_pos G hG _ _
  · norm_num

/-- If every complete block at a fixed scale has small fresh-root
gain, the loss after any prefix cutoff is bounded by the contact
charge and the width of a final incomplete block. -/
theorem pairingDataLog_prefix_le {q k : ℕ} (G : AdaptiveMultiheadGambler (Fin 2) (Fin q) k)
    (hG : ∀ s b, 0 < G.bet s b) (x : PairingReferenceSpace)
    (h : pairingUnbounded (fun i => x.1 (0,i)) (fun i => x.1 (1,i)))
    (U L : ℕ) (hL : 0 < L) (ε : ℝ) (hε : 0 ≤ ε)
    (hgood : ∀ j, (j+1)*L ≤ U →
      let c := G.run (pairedProductTape x) (j*L)
      pairingFreshDataCapital G c.1 c.2 (j*L) L x ≤ Real.exp (ε*(L : ℝ))) :
    let tape := pairedProductTape x
    let pos := fun i n => (G.run tape n).2 i
    let start := fun n => (n/L)*L
    let contacts := ((Finset.range U).filter (fun r => pairingLaterCell h r < U ∧
      pairingWindowContact (pairingEarlierCell h) (pairingLaterCell h) start pos (L+1) r)).card
    ∀ n ≤ U, Real.log (pairingDataCapital G (prefixList tape n)) ≤
      ε*(n : ℝ)+Real.log 2*((contacts : ℝ)+L) := by
  intro tape pos start contacts n hn
  let u (n : ℕ) := Real.log (pairingDataCapital G (prefixList tape n))
  let ch (j : ℕ) := pairingDataSkipped (fun i => pos i (j*L)) (j*L) L x
  have hstep (n : ℕ) : u (n+1) ≤ u n+Real.log 2 := by
    have hf : 0 < pairingDataFactor G (prefixList tape n) (tape n) := by
      unfold pairingDataFactor
      split
      · exact binary_factor_pos G hG _ _
      · norm_num
    have hf₂ : pairingDataFactor G (prefixList tape n) (tape n) ≤ 2 := by
      unfold pairingDataFactor
      split
      · exact binary_factor_le G _ _
      · norm_num
    unfold u
    rw [AdaptiveMultiheadGambler.prefixList_snoc',pairingDataCapital_snoc,
      Real.log_mul (pairingDataCapital_pos G hG _).ne' hf.ne']
    exact add_le_add_right (Real.log_le_log hf hf₂) _
  have hblock (j : ℕ) (hj : (j+1)*L ≤ U) : u ((j+1)*L) ≤ u (j*L)+ε*(L : ℝ)+Real.log 2*(ch j : ℝ) := by
    let c := G.run tape (j*L)
    let F := pairingFreshDataCapital G c.1 c.2 (j*L) L x
    have hf : 0 < F := pairingFreshDataCapital_pos G hG _ _ _ _ _
    have hcap := pairingDataCapital_block_le G (j*L) L x
    dsimp only at hcap
    have H := Real.log_le_log (pairingDataCapital_pos G hG _) hcap
    rw [Real.log_mul (pairingDataCapital_pos G hG _).ne'
      (mul_pos hf (by positivity)).ne',Real.log_mul hf.ne' (by positivity),Real.log_pow] at H
    have hlog := Real.log_le_log hf (hgood j hj)
    rw [Real.log_exp] at hlog
    change u (j*L+L) ≤ _ at H
    rw [Nat.succ_mul]
    dsimp only [u,ch,F,c,pos,tape] at *
    linarith only [H,hlog]
  have hsum (m : ℕ) (hm : m*L ≤ U) :
      u (m*L) ≤ ε*((m*L : ℕ) : ℝ)+Real.log 2*(∑ j ∈ Finset.range m, (ch j : ℝ)) := by
    induction m with
    | zero => simp [u,pairingDataCapital,causalWordMultiplier,prefix_zero]
    | succ m ih =>
      have h := hblock m hm
      have hi := ih ((Nat.mul_le_mul_right L (Nat.le_succ m)).trans hm)
      rw [Nat.succ_mul] at h
      rw [Finset.sum_range_succ,Nat.succ_mul,Nat.cast_add]
      linarith only [h,hi]
  let m := n/L
  have hml : m*L ≤ n := Nat.div_mul_le_self _ _
  let B := (Finset.range m).image (fun j => j*L)
  have hend (N : ℕ) (hN : N ∈ B) : N+L ≤ U := by
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hN
    rw [← Nat.succ_mul]
    exact (Nat.mul_le_mul_right L (Finset.mem_range.mp hj)).trans (hml.trans hn)
  have hs (N : ℕ) (hN : N ∈ B) (j : ℕ) (hj : j < L) : start (N+j) = N := by
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hN
    change ((i*L+j)/L)*L = i*L
    rw [Nat.add_comm (i*L) j,Nat.mul_comm i L,Nat.add_mul_div_left _ _ hL,
      Nat.div_eq_of_lt hj,Nat.zero_add,Nat.mul_comm i L]
  have hcharge := pairingDataSkipped_sum_le x h U L B start pos hend hs
  change (∑ N ∈ B, pairingDataSkipped (fun i => pos i N) N L x) ≤ contacts at hcharge
  unfold B at hcharge
  rw [Finset.sum_image (fun a _ b _ e => Nat.eq_of_mul_eq_mul_right hL e)] at hcharge
  have hch : (∑ j ∈ Finset.range m, (ch j : ℝ)) ≤ (contacts : ℝ) := by exact_mod_cast hcharge
  have htail (r : ℕ) : u (m*L+r) ≤ u (m*L)+Real.log 2*(r : ℝ) := by
    induction r with
    | zero => simp
    | succ r ih =>
      have H := hstep (m*L+r)
      rw [Nat.cast_succ,← Nat.add_assoc]
      linarith only [H,ih]
  have hmod := Nat.mod_lt n hL
  have hcut : m*L+n%L = n := by
    dsimp [m]
    simpa only [Nat.mul_comm L (n/L)] using Nat.div_add_mod n L
  have H := htail (n%L)
  rw [hcut] at H
  have ha := hsum m (hml.trans hn)
  have hεn := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hml) hε
  have hlog₂ : 0 ≤ Real.log (2 : ℝ) := Real.log_nonneg (by norm_num)
  have hc := mul_le_mul_of_nonneg_left hch hlog₂
  have ht := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hmod.le) hlog₂
  exact (show u n ≤ _ by linarith only [H,ha,hεn,hc,ht])

end
end Agafonov.Algthermo.Heads
