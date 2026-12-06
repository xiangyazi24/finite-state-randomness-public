module
public import Agafonov.Algthermo.Order.MaskFiniteTraces
@[expose] public section

/-!
# Complete determinism of a mask placed on a residue

The chart indicators in item 7, Theorem P, are placed on physical
anchor progressions. A padded window is determined by its starting
residue and a shorter window of the original tape.
-/

namespace Agafonov.Algthermo.Order

open Agafonov.Algthermo Agafonov.Kamae1973 Filter Topology
open scoped BigOperators Classical

noncomputable section

/-- Read the mask on one residue and return false at the other cells. -/
def zeroPaddedMask (D s : ℕ) (x : ℕ → Bool) (t : ℕ) : Bool :=
  if t % D = s then x (t / D) else false

private theorem quotientSampleEntropy_le {A : Type*} [Fintype A]
    (x : ℕ → A) {N D : ℕ} (hD : 0 < D) (hN : D ≤ N) :
    sampleEntropy (fun t => x (t/D)) N ≤ 2 * sampleEntropy x (N/D+1) := by
  let Q := N/D+1
  let u (t : ℕ) := x (t/D)
  have hpN : 0 < N := hD.trans_le hN
  apply finiteLawEntropy_le_of_domination _ _ (sampleMass_nonneg u N) (sampleMass_nonneg x Q)
    (sampleMass_sum u hpN) (sampleMass_sum x (Nat.succ_pos _)) (by norm_num)
  intro a
  let U := (Finset.range N).filter (fun t => u t = a)
  let X := (Finset.range Q).filter (fun t => x t = a)
  have H : U.card ≤ X.card * D := by
    calc
      _ ≤ (X ×ˢ (Finset.univ : Finset (Fin D))).card := by
        apply Finset.card_le_card_of_injOn (fun t => (t/D, (⟨t%D, Nat.mod_lt _ hD⟩ : Fin D)))
        · intro t ht
          obtain ⟨ht, hx⟩ := Finset.mem_filter.mp ht
          have h := Nat.div_le_div_right (c := D) (Finset.mem_range.mp ht).le
          exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr
            ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le h), hx⟩, Finset.mem_univ _⟩
        · intro t _ v _ he
          have hq := congrArg Prod.fst he
          have hr := congrArg (fun w => w.2.val) he
          change t / D = v / D at hq
          change t % D = v % D at hr
          have ht := Nat.div_add_mod t D
          have hv := Nat.div_add_mod v D
          rw [hq, hr] at ht
          exact ht.symm.trans hv
      _ = _ := by simp
  have hn : (0 : ℝ) < N := by exact_mod_cast hpN
  have hq : (0 : ℝ) < Q := by exact_mod_cast Nat.succ_pos (N/D)
  have hDQ : D * Q ≤ 2*N := by
    have h := Nat.div_add_mod N D
    dsimp [Q]
    rw [Nat.mul_add, Nat.mul_one]
    omega
  change (U.card : ℝ) / N ≤ 2 * ((X.card : ℝ) / Q)
  rw [← mul_div_assoc, div_le_div_iff₀ hn hq]
  have H₁ : (U.card : ℝ) ≤ (X.card : ℝ) * D := by exact_mod_cast H
  have H₂ : (D : ℝ) * Q ≤ 2 * N := by exact_mod_cast hDQ
  nlinarith only [mul_le_mul_of_nonneg_right H₁ hq.le,
    mul_le_mul_of_nonneg_left H₂ (Nat.cast_nonneg X.card)]

private theorem zeroPaddedMask_blockEntropy_le (x : ℕ → Bool) {D s N L : ℕ}
    (hD : 0 < D) (hN : D ≤ N) (hL : 0 < L) :
    let K := D * (L-1) + 1
    finiteLawEntropy (empiricalLaw (zeroPaddedMask D s x) N K) ≤
      2 * finiteLawEntropy (empiricalLaw x (N/D+1) L) + Real.log D := by
  dsimp only
  let K := D * (L-1)+1
  let X := blockSample x L
  let U (t : ℕ) := X (t/D)
  let v (t : ℕ) : Fin D := ⟨t%D, Nat.mod_lt _ hD⟩
  let address (r : Fin D) (i : Fin K) : Fin L :=
    ⟨(r.val+i.val)/D, (Nat.div_lt_iff_lt_mul hD).mpr (by
      have hr := r.isLt
      have hi := i.isLt
      have hm : D * (L-1) + D = L * D := by
        rw [Nat.mul_comm D (L-1), ← Nat.succ_mul]
        congr 1
        omega
      change i.val < D * (L-1)+1 at hi
      omega)⟩
  let F (w : (Fin L → Bool) × Fin D) (i : Fin K) : Bool :=
    if (w.2.val + i.val) % D = s then w.1 (address w.2 i) else false
  have he : blockSample (zeroPaddedMask D s x) K = F ∘ (fun t => (U t, v t)) := by
    funext t i
    change (if (t+i.val)%D = s then x ((t+i.val)/D) else false) =
      if (t%D+i.val)%D = s then x (t/D + (t%D+i.val)/D) else false
    have ht := Nat.div_add_mod t D
    have heq : t+i.val = D*(t/D)+(t%D+i.val) := by omega
    conv_lhs => rw [heq, Nat.mul_add_div hD, Nat.mul_add_mod]
  simp only [← sampleEntropy_eq_blockEntropy]
  rw [he]
  have hn := hD.trans_le hN
  exact (sampleEntropy_factor _ _ hn).trans ((sampleEntropy_pair _ _ hn).trans
    (add_le_add (quotientSampleEntropy_le X hD hN) (by simpa using sampleEntropy_le_log_card v hn)))

/-- Zero padding on a fixed progression preserves complete determinism. -/
theorem cd_zeroPaddedMask (x : ℕ → Bool) (hx : IsCompletelyDeterministic x)
    {D : ℕ} (hD : 0 < D) (s : ℕ) : IsCompletelyDeterministic (zeroPaddedMask D s x) := by
  apply (binary_vanishingBlockEntropy_iff _).mp
  intro ε hε
  obtain ⟨R, hR, small⟩ := (binary_vanishingBlockEntropy_iff x).mpr hx (ε/8) (by positivity)
  obtain ⟨a, ha⟩ := exists_nat_gt (Real.log (D : ℝ) / (ε/4))
  let L := R * (a+1)
  let K := D*(L-1)+1
  have hL : 0 < L := Nat.mul_pos hR (Nat.succ_pos _)
  have hLK : L ≤ K := by
    have H := Nat.le_mul_of_pos_left (L-1) hD
    dsimp only [K]
    omega
  have hLr : (0 : ℝ) < L := by exact_mod_cast hL
  have hKr : (0 : ℝ) < K := by exact_mod_cast hL.trans_le hLK
  have hlog : Real.log (D : ℝ) / L < ε/4 := by
    apply (div_lt_iff₀ hLr).mpr
    have hcast : (a : ℝ) ≤ L := by
      exact_mod_cast (Nat.le_succ a).trans (Nat.le_mul_of_pos_left _ hR)
    have H := (div_lt_iff₀ (by positivity : (0 : ℝ) < ε/4)).mp ha
    nlinarith [mul_le_mul_of_nonneg_left hcast (show 0 ≤ ε/4 by positivity)]
  have hLlim : empiricalEntropyRatioLimsup x L < ε/8 :=
    (empiricalEntropyRatioLimsup_le_of_dvd x hR hL ⟨a+1, rfl⟩).trans_lt small
  have hQ : Tendsto (fun N : ℕ => N/D+1) atTop atTop := by
    apply tendsto_atTop.mpr
    intro a
    filter_upwards [eventually_ge_atTop (a*D)] with N hN
    have H := (Nat.le_div_iff_mul_le hD).mpr hN
    omega
  have hX := hQ.eventually (eventually_lt_of_limsup_lt hLlim (empiricalEntropyRatio_upper x L))
  have hB : ∀ᶠ N : ℕ in atTop,
      finiteLawEntropy (empiricalLaw (zeroPaddedMask D s x) N K) / (K : ℝ) ≤ ε/2 := by
    filter_upwards [hX, eventually_ge_atTop D] with N hn hd
    have hE := zeroPaddedMask_blockEntropy_le x (s := s) hD hd hL
    have hS : (2 * finiteLawEntropy (empiricalLaw x (N/D+1) L) + Real.log D) / L ≤ ε/2 := by
      rw [add_div, mul_div_assoc]
      linarith
    apply (div_le_iff₀ hKr).mpr
    exact hE.trans (((div_le_iff₀ hLr).mp hS).trans
      (mul_le_mul_of_nonneg_left (by exact_mod_cast hLK) (by positivity)))
  exact ⟨K, hL.trans_le hLK, (limsup_le_of_le
    (empiricalEntropyRatio_lower _ K).isCoboundedUnder_le hB).trans_lt (by linarith)⟩

end

end Agafonov.Algthermo.Order
