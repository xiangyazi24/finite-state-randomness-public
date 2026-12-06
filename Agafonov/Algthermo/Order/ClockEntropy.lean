module
public import Agafonov.Algthermo.Order.ClockWindows
public import Agafonov.Algthermo.Order.SampleEntropy
public import Agafonov.Kamae1973.SectionFiveEmpiricalMultiples
public import Agafonov.Kamae1973.CompleteDeterminism
public import Agafonov.Kamae1973.BlockEntropyRatios
public import Agafonov.Kamae1973.EntropyIncrements
@[expose] public section

/-!
# Entropy of finite clock extensions

Item 7, Lemma C uses the mask trace and a bounded description of the
initial clock value to encode the zero tests in a whole block.
-/

namespace Agafonov.Algthermo.Order

open Agafonov.Algthermo Agafonov.Kamae1973 Filter Topology
open scoped BigOperators Classical

noncomputable section

/-- The finite-block criterion for a sequence over an arbitrary finite alphabet. -/
def VanishingBlockEntropy {A : Type*} [Fintype A] [DecidableEq A]
    (x : ℕ → A) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ L : ℕ, 0 < L ∧ empiricalEntropyRatioLimsup x L < ε

/-- On a binary alphabet the vanishing-block criterion is complete determinism. -/
theorem binary_vanishingBlockEntropy_iff (x : ℕ → Bool) :
    VanishingBlockEntropy x ↔ IsCompletelyDeterministic x :=
  (completelyDeterministic_iff x).symm

/-- Read the consecutive length-`r` block at each start. -/
def blockSample {A : Type*} (x : ℕ → A) (L t : ℕ) (i : Fin L) : A :=
  x (t + i.val)

/-- The entropy of sampled consecutive blocks agrees with the block entropy. -/
theorem sampleEntropy_eq_blockEntropy {A : Type*} [Fintype A] [DecidableEq A]
    (x : ℕ → A) (N L : ℕ) :
    sampleEntropy (blockSample x L) N = finiteLawEntropy (empiricalLaw x N L) := by
  unfold sampleEntropy
  congr 1
  funext w
  exact (sliding_empirical_eq_frequency x N L w).symm

/-- The normalized empirical block entropies are eventually bounded above. -/
theorem empiricalEntropyRatio_upper {A : Type*} [Fintype A] [DecidableEq A]
    (x : ℕ → A) (L : ℕ) :
    (atTop : Filter ℕ).IsBoundedUnder (· ≤ ·) (fun N =>
      finiteLawEntropy (empiricalLaw x N L) / (L : ℝ)) := by
  apply isBoundedUnder_of_eventually_le
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN
  rw [← sampleEntropy_eq_blockEntropy x N L]
  exact div_le_div_of_nonneg_right
    (sampleEntropy_le_log_card (blockSample x L) (by omega : 0 < N)) (Nat.cast_nonneg _)

/-- The normalized empirical block entropies are eventually bounded below by zero. -/
theorem empiricalEntropyRatio_lower {A : Type*} [Fintype A] [DecidableEq A]
    (x : ℕ → A) (L : ℕ) :
    (atTop : Filter ℕ).IsBoundedUnder (· ≥ ·) (fun N =>
      finiteLawEntropy (empiricalLaw x N L) / (L : ℝ)) := by
  apply isBoundedUnder_of_eventually_ge
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN
  exact div_nonneg (finiteLawEntropy_nonneg _ (empiricalLaw_nonneg _ _ _)
    (empiricalLaw_sum_eq_one x (by omega : 0 < N) L)) (Nat.cast_nonneg _)

private theorem vanishingBlockEntropy_of_empirical_upper
    {A B : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (x : ℕ → A) (y : ℕ → B) (hx : VanishingBlockEntropy x)
    (f : ℕ → ℝ) (hf : Tendsto (fun L : ℕ => f L / (L : ℝ)) atTop (𝓝 0))
    (hbound : ∀ L, 0 < L → ∀ N, 0 < N →
      finiteLawEntropy (empiricalLaw y N L) ≤ finiteLawEntropy (empiricalLaw x N L) + f L) :
    VanishingBlockEntropy y := by
  intro ε hε
  obtain ⟨L, hL, hLlim⟩ := hx (ε / 2) (by linarith)
  have htop : Tendsto (fun k : ℕ => L * k) atTop atTop :=
    (show StrictMono (fun k : ℕ => L * k) from
      fun _ _ h => Nat.mul_lt_mul_of_pos_left h hL).tendsto_atTop
  obtain ⟨t, ht, hsmall⟩ := ((eventually_ge_atTop (1 : ℕ)).and
    ((hf.comp htop).eventually (Iio_mem_nhds (show 0 < ε / 2 by linarith)))).exists
  let R := L * t
  have hR : 0 < R := Nat.mul_pos hL ht
  have hR' : 0 < (R : ℝ) := by exact_mod_cast hR
  have H : empiricalEntropyRatioLimsup x R < ε / 2 :=
    (empiricalEntropyRatioLimsup_le_of_dvd x hL hR ⟨t, rfl⟩).trans_lt hLlim
  have hX := eventually_lt_of_limsup_lt H (empiricalEntropyRatio_upper x R)
  have hY : ∀ᶠ N : ℕ in atTop,
      finiteLawEntropy (empiricalLaw y N R) / (R : ℝ) ≤ ε / 2 + f R / (R : ℝ) := by
    filter_upwards [hX, eventually_ge_atTop (1 : ℕ)] with N hXN hN
    have Hb := (div_le_div_iff_of_pos_right hR').mpr (hbound R hR N (by omega))
    rw [add_div] at Hb
    exact Hb.trans (by linarith)
  refine ⟨R, hR, ?_⟩
  exact (limsup_le_of_le (empiricalEntropyRatio_lower y R).isCoboundedUnder_le hY).trans_lt
    (by change f R / (R : ℝ) < ε / 2 at hsmall; linarith)

/-- Finite observations of a vanishing-entropy tape have vanishing
empirical block entropy. -/
theorem VanishingBlockEntropy.map {A B : Type*}
    [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    {x : ℕ → A} (hx : VanishingBlockEntropy x) (g : A → B) :
    VanishingBlockEntropy (g ∘ x) := by
  apply vanishingBlockEntropy_of_empirical_upper x _ hx (fun _ => 0)
    (by simpa only [zero_div] using tendsto_const_nhds)
  intro L _ N hN
  rw [add_zero, ← sampleEntropy_eq_blockEntropy, ← sampleEntropy_eq_blockEntropy]
  exact sampleEntropy_factor (blockSample x L) (fun w i => g (w i)) hN

/-- The joint trace of two vanishing-entropy tapes has vanishing
empirical block entropy. -/
theorem VanishingBlockEntropy.pair {A B : Type*}
    [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    {x : ℕ → A} {y : ℕ → B} (hx : VanishingBlockEntropy x)
    (hy : VanishingBlockEntropy y) : VanishingBlockEntropy (fun t => (x t, y t)) := by
  intro ε hε
  obtain ⟨H, hH, Hx⟩ := hx (ε / 3) (by linarith)
  obtain ⟨K, hK, Hy⟩ := hy (ε / 3) (by linarith)
  let L := H * K
  have hL : 0 < L := Nat.mul_pos hH hK
  have hL' : 0 < (L : ℝ) := by exact_mod_cast hL
  have H' : empiricalEntropyRatioLimsup x L < ε / 3 :=
    (empiricalEntropyRatioLimsup_le_of_dvd x hH hL ⟨K, rfl⟩).trans_lt Hx
  have K' : empiricalEntropyRatioLimsup y L < ε / 3 :=
    (empiricalEntropyRatioLimsup_le_of_dvd y hK hL ⟨H, Nat.mul_comm H K⟩).trans_lt Hy
  let z (t : ℕ) := (x t, y t)
  have hbound : ∀ᶠ N : ℕ in atTop,
      finiteLawEntropy (empiricalLaw z N L) / (L : ℝ) ≤ 2 * ε / 3 := by
    filter_upwards [eventually_lt_of_limsup_lt H' (empiricalEntropyRatio_upper x L),
      eventually_lt_of_limsup_lt K' (empiricalEntropyRatio_upper y L),
      eventually_ge_atTop (1 : ℕ)] with N hNX hNY hN
    have hN' : 0 < N := by omega
    have hE : finiteLawEntropy (empiricalLaw z N L) ≤
        finiteLawEntropy (empiricalLaw x N L) + finiteLawEntropy (empiricalLaw y N L) := by
      simp only [← sampleEntropy_eq_blockEntropy]
      calc
        _ ≤ sampleEntropy (fun t => (blockSample x L t, blockSample y L t)) N :=
          sampleEntropy_factor _ (fun w j => (w.1 j, w.2 j)) hN'
        _ ≤ _ := sampleEntropy_pair _ _ hN'
    have H := (div_le_div_iff_of_pos_right hL').mpr hE
    rw [add_div] at H
    linarith
  exact ⟨L, hL, (limsup_le_of_le (empiricalEntropyRatio_lower z L).isCoboundedUnder_le hbound)
    |>.trans_lt (by linarith)⟩

private theorem log_linear_div_tendsto (c : ℝ) (hc : 0 < c) :
    Tendsto (fun L : ℕ => Real.log (c * ((L : ℝ) + 1)) / (L : ℝ)) atTop (𝓝 0) := by
  have H₁ : Tendsto (fun L : ℕ => Real.log c / (L : ℝ)) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat _
  have H₂ : Tendsto (fun L : ℕ => Real.log ((L : ℝ) + 1) / ((L : ℝ) + 1))
      atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp
      (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ))))
  have H₃ : Tendsto (fun L : ℕ => 1 + (1 : ℝ) / (L : ℝ)) atTop (𝓝 1) := by
    simpa only [add_zero] using tendsto_const_nhds.add
      (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ))
  have H := H₁.add (H₂.mul H₃)
  simp only [zero_mul, add_zero] at H
  apply H.congr'
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with L hL
  have hn : (L : ℝ) ≠ 0 := by exact_mod_cast (show L ≠ 0 by omega)
  have hp : 0 < (L : ℝ) + 1 := by positivity
  rw [Real.log_mul hc.ne' hp.ne']
  field_simp

/-- Adjoining the zero tests of a clock with bounded trace-dependent
increments preserves vanishing empirical block entropy. -/
theorem VanishingBlockEntropy.clock_zero {A : Type*} [Fintype A] [DecidableEq A]
    {x : ℕ → A} (hx : VanishingBlockEntropy x) {step : A → ℤ} {clock : ℕ → ℤ}
    (h : ClockIncrements x step clock) {D : ℕ} (hD : ∀ a, |step a| ≤ (D : ℤ)) :
    VanishingBlockEntropy (fun t => (x t, decide (clock t = 0))) := by
  let c : ℝ := 2 * (D : ℝ) + 2
  have hc : 0 < c := by dsimp [c]; positivity
  apply vanishingBlockEntropy_of_empirical_upper x _ hx
    (fun L => Real.log (c * ((L : ℝ) + 1))) (log_linear_div_tendsto c hc)
  intro L _ N hN
  let X := blockSample x L
  let C (t : ℕ) := clockWindowCode D L (clock t)
  let F (u : (Fin L → A) × Option (Fin (2 * D * L + 1))) (i : Fin L) :=
    (u.1 i, clockZeroWindow step u.2 u.1 i)
  have hfactor : (blockSample (fun t => (x t, decide (clock t = 0))) L) =
      F ∘ (fun t => (X t, C t)) := by
    funext t i
    change (x (t + i.val), decide (clock (t + i.val) = 0)) =
      (x (t + i.val), clockZeroWindow step (clockWindowCode D L (clock t))
        (fun j => x (t + j.val)) i)
    rw [clockZeroWindow_eq h hD]
  rw [← sampleEntropy_eq_blockEntropy, hfactor, ← sampleEntropy_eq_blockEntropy]
  calc
    _ ≤ sampleEntropy (fun t => (X t, C t)) N := sampleEntropy_factor _ _ hN
    _ ≤ sampleEntropy X N + sampleEntropy C N := sampleEntropy_pair _ _ hN
    _ ≤ sampleEntropy X N + Real.log (c * ((L : ℝ) + 1)) := by
      apply add_le_add_right _ _
      apply (sampleEntropy_le_log_card C hN).trans
      apply Real.log_le_log
      · simp only [Fintype.card_option, Fintype.card_fin]
        positivity
      · simp only [Fintype.card_option, Fintype.card_fin, Nat.cast_add, Nat.cast_mul,
          Nat.cast_one, Nat.cast_ofNat, c]
        nlinarith [Nat.cast_nonneg (α := ℝ) D, Nat.cast_nonneg (α := ℝ) L]

/-- Joint limit profiles of a vanishing-entropy tape have zero entropy rate. -/
theorem VanishingBlockEntropy.profile_zero {A : Type*} [Fintype A] [DecidableEq A]
    {x : ℕ → A} (hx : VanishingBlockEntropy x) {S : Set ℕ} {ν : BlockFamily A}
    (hν : IsLimitProfile x S ν) : ν.entropyRate = 0 := by
  by_contra! H
  have hp : 0 < ν.entropyRate := lt_of_le_of_ne (entropyRate_nonneg ν) (Ne.symm H)
  obtain ⟨L, hL, hsmall⟩ := hx (ν.entropyRate / 2) (by linarith)
  let l : Filter ℕ := atTop ⊓ principal S
  let : NeBot l := by
    dsimp [l]
    rw [← Nat.cofinite_eq_atTop]
    exact hν.1.cofinite_inf_principal_neBot
  have hlim : Tendsto (fun N => finiteLawEntropy (empiricalLaw x N L) / (L : ℝ))
      l (𝓝 (ν.blockEntropy L / (L : ℝ))) := by
    have H' : Tendsto (fun N => empiricalLaw x N L) l (𝓝 (ν.law L)) :=
      tendsto_pi_nhds.mpr fun w => hν.2 L w
    exact ((finiteLawEntropy_continuous (C := A) L).continuousAt.tendsto.comp H').div_const _
  have hle : ν.blockEntropy L / (L : ℝ) ≤ ν.entropyRate / 2 :=
    le_of_tendsto hlim (((eventually_lt_of_limsup_lt hsmall
      (empiricalEntropyRatio_upper x L)).mono fun _ h => h.le).filter_mono inf_le_left)
  have H' := entropyRate_le_blockRatio ν hL
  linarith

end

end Agafonov.Algthermo.Order
