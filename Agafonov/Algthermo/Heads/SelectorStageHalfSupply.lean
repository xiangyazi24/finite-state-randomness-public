module
public import Agafonov.Algthermo.Heads.SelectorStageGoodProperties
@[expose] public section

/-!
# Retained supply in both active half-stages

For the output argument of *Selection-based multi-head Kamae–Weiss*
(§3.14.16), the first half is raw. The second half consists of
a raw prefix, an interval of copied odd pairs with its intervening
leader cells, and a raw suffix. The uniform stage tests cover all
three intervals and yield linear selected supply.
-/

namespace Agafonov.Algthermo.Heads

open Algthermo Multihead
open scoped Classical

private theorem retained_three_intervals (F : ℕ → Prop) (a b c H L : ℕ)
    (hab : a ≤ b) (hbc : b ≤ c) (hcH : c+1 ≤ H)
    (δ : ℝ) (hδ : 0 ≤ δ)
    (h₁ : L ≤ b-a → δ*(b-a : ℕ)/2 ≤ (retained F b : ℝ)-retained F a)
    (h₂ : L ≤ c-b → δ*(c-b : ℕ)/2 ≤ (retained F c : ℝ)-retained F b)
    (h₃ : L ≤ H-(c+1) → δ*(H-(c+1) : ℕ)/2 ≤ (retained F H : ℝ)-retained F (c+1)) :
    δ*((H : ℝ)-a-3*L-1)/2 ≤ (retained F H : ℝ)-retained F a := by
  have hinterval (s t : ℕ) (hst : s ≤ t)
      (h : L ≤ t-s → δ*(t-s : ℕ)/2 ≤ (retained F t : ℝ)-retained F s) :
      δ*((t : ℝ)-s-L)/2 ≤ (retained F t : ℝ)-retained F s := by
    have hmono : (retained F s : ℝ) ≤ retained F t := by exact_mod_cast retainedMonotone F hst
    by_cases hL : L ≤ t-s
    · have H := h hL
      rw [Nat.cast_sub hst] at H
      nlinarith only [H,mul_nonneg hδ (Nat.cast_nonneg (α := ℝ) L)]
    · have H₀ : (t : ℝ) ≤ (s : ℝ)+(L : ℝ) := by
        exact_mod_cast (show t ≤ s+L by omega)
      have H : (t : ℝ)-s ≤ L := by linarith only [H₀]
      nlinarith only [hmono,mul_nonneg hδ (show 0 ≤ (L : ℝ)-((t : ℝ)-s) by linarith)]
  have H₁ := hinterval a b hab h₁
  have H₂ := hinterval b c hbc h₂
  have H₃ := hinterval (c+1) H hcH h₃
  have H₄ : (retained F c : ℝ) ≤ retained F (c+1) := by exact_mod_cast retainedMonotone F (Nat.le_succ c)
  push_cast at H₃
  linarith only [H₁,H₂,H₃,H₄]

/-- Under the two uniform supply tests, each sufficiently large
open active stage has a linear retained increment in both halves. -/
theorem selectorStageHalfSupply_of_good {q r k : ℕ} (R : SelectionRule 2 1 (Fin q))
    (C : Finset (Fin q × Fin 2)) (D : Finset ((Fin q × Fin 2) × Bool)) (K M P j : ℕ)
    (hM : 0 < M) (hK : 4*M ≤ K) (u : List (Fin 2)) (raw : ℕ → Fin 2)
    (hu : u.length ≤ corridorStageStart K j+corridorStageWidth K j)
    (stride width radius L : ℕ) (hwidth : 0 < width)
    (κ τ δ δ' : ℝ) (hκ : 0 ≤ κ) (hτ : 0 ≤ τ) (hδ : 0 < δ) (hδ' : 0 < δ')
    (G : AdaptiveMultiheadGambler (Fin 2) (Fin r) k) :
    let x := selectorGatedTape R K M P u raw
    let F := adaptiveFlag R x
    let A := corridorStageStart K (j+1)
    let W := corridorStageWidth K (j+1)
    let mid := A+W/2
    let H := A+W
    8*(L+1) ≤ W →
    corridorStageGate K M (j+1) ((R.run x A).2 0) →
    (∀ n ≥ A, selectorFreeState R x n ∈ C ∧ selectorActualParityVertex R x n ∈ D) →
    raw ∉ (⋃ θ : SelectorFreshInterface q H, selectorFreshInterfaceBad R C H L δ' (selectorGatedTape R K M P u) θ) →
    raw ∉ (⋃ θ : SelectorPairInterface R D H,
      selectorPairInterfaceBad R D H W stride (4*width) radius L κ τ δ (selectorGatedTape R K M P u) θ) →
    (min δ δ')*(W : ℝ)/32 ≤ (retained F mid : ℝ)-retained F A ∧
      (min δ δ')*(W : ℝ)/32 ≤ (retained F H : ℝ)-retained F mid := by
  intro x F A W mid H hlarge hgate hclass hfresh hpair
  have hK₂ : 2 ≤ K := by omega
  have hprefix : u.length ≤ A := hu.trans (selectorStageEnd_le_next K j hK₂)
  have hR := selectorStageFreshSupply_of_good R C K M P j hM hK u raw hu L δ' hgate
    (fun n hn => (hclass n hn).1) hfresh
  have hraw (a n : ℕ) (ha : A ≤ a) (hn : a+n ≤ H) (hL : L ≤ n)
      (hcopy : ∀ i < n, ¬ selectorStagePhysicalCopy R K M P (j+1) x (a+i)) :
      (min δ δ')*(n : ℝ)/2 ≤ (retained F (a+n) : ℝ)-retained F a := by
    have hv := hR a n ha hn hL (fun i hi =>
      selectorGatedTape_raw_of_noCopy R K M P (j+1) hK₂ u raw (a+i) (by omega) (by omega)
        (lt_of_lt_of_le (by omega : a+i < H) (selectorStageEnd_le_next K (j+1) hK₂)) (hcopy i hi))
    exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (min_le_right δ δ')
      (Nat.cast_nonneg _)) (by norm_num)).trans hv.le
  have hδmin : 0 ≤ min δ δ' := le_min hδ.le hδ'.le
  have hhalf : L ≤ W/2 := by omega
  have hW : (W : ℝ) ≤ 2*(W/2 : ℕ)+1 := by exact_mod_cast (show W ≤ 2*(W/2)+1 by omega)
  have hlarge' : 8*((L : ℝ)+1) ≤ W := by exact_mod_cast hlarge
  constructor
  · have hv := hraw A (W/2) le_rfl (by omega) hhalf (fun i hi h => by
      have H' := (selectorStagePhysicalCopy_time R K M P (j+1) x (A+i) h).1
      omega)
    change _ ≤ (retained F (A+W/2) : ℝ)-retained F A
    have H' : (W : ℝ)/32 ≤ (W/2 : ℕ)/2 := by linarith only [hW,hlarge',Nat.cast_nonneg (α := ℝ) L]
    nlinarith only [hv,mul_le_mul_of_nonneg_left H' hδmin]
  · obtain ⟨first,last,lag,hfl,hlast,hlagFirst,hinterval,hlag⟩ :=
      selectorStageCopySchedule_exists R K M P (j+1) hK₂ u raw (by omega)
    by_cases he : first = last
    · have hv := hraw mid (H-mid) (by omega) (by omega) (by omega) (fun i hi h => by
        have H' := (hinterval _).mp h.2.2
        omega)
      rw [Nat.add_sub_of_le (by omega : mid ≤ H)] at hv
      have hm : (H : ℝ)-(mid : ℝ) ≥ (W : ℝ)/2 := by
        have H' : 2*(W/2 : ℕ) ≤ W := by omega
        have H'' : (2 : ℝ)*(W/2 : ℕ) ≤ W := by exact_mod_cast H'
        dsimp [H,mid]; push_cast; linarith
      rw [Nat.cast_sub (by omega : mid ≤ H)] at hv
      nlinarith only [hv,mul_le_mul_of_nonneg_left (show (W : ℝ)/32 ≤ ((H : ℝ)-mid)/2 by linarith [Nat.cast_nonneg (α := ℝ) W]) hδmin]
    · have hne : first < last := lt_of_le_of_ne hfl he
      let front := selectorStageFrontTime F first last
      let d := last-first-1
      let b := front 0
      let c := front d
      have hb := selectorStagePairTimes_rank R K M P (j+1) x first last lag hne hinterval hlag 0 (by omega)
      have hc := selectorStagePairTimes_rank R K M P (j+1) x first last lag hne hinterval hlag d (by omega)
      have hbc : b ≤ c := (selectorStagePairTimes_mono R K M P (j+1) x first last lag hne hinterval hlag).2 (Nat.zero_le d)
      have hmb : mid ≤ b := hb.2.2.1
      have hcH : c+1 ≤ H := hc.2.2.2.1
      have h₁ (hL : L ≤ b-mid) : (min δ δ')*(b-mid : ℕ)/2 ≤ (retained F b : ℝ)-retained F mid := by
        have hv := hraw mid (b-mid) (by omega) (by omega) hL (fun i hi h => by
          have hr := (hinterval _).mp h.2.2
          have hr' := h.2.1
          change first ≤ retained F (mid+i)/2 ∧ retained F (mid+i)/2 < last at hr
          change retained F (mid+i)%2=1 at hr'
          have htime : b ≤ mid+i := finiteSelectedRank_mono F b (mid+i) h.1 (by
            have H' := hb.2.2.2.2.2.2.2
            change retained F b = 2*(first+0)+1 at H'
            rw [H']
            omega)
          omega)
        rwa [Nat.add_sub_of_le hmb] at hv
      have h₂ (hL : L ≤ c-b) : (min δ δ')*(c-b : ℕ)/2 ≤ (retained F c : ℝ)-retained F b := by
        have hv := (selectorStagePairGood_contacts R D K M P j hM hK u raw hu first last lag stride width radius L
          hne hlagFirst hwidth κ τ δ hκ hτ G hlast hinterval hlag (fun n hn => (hclass n hn).2) hpair).2 hL
        exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (min_le_left δ δ')
          (Nat.cast_nonneg _)) (by norm_num)).trans hv.le
      have h₃ (hL : L ≤ H-(c+1)) : (min δ δ')*(H-(c+1) : ℕ)/2 ≤ (retained F H : ℝ)-retained F (c+1) := by
        have hv := hraw (c+1) (H-(c+1)) (by omega) (by omega) hL (fun i hi h => by
          have hr := (hinterval _).mp h.2.2
          have hodd := h.2.1
          change first ≤ retained F (c+1+i)/2 ∧ retained F (c+1+i)/2 < last at hr
          change retained F (c+1+i)%2=1 at hodd
          have hr' := hc.2.2.2.2.2.2.2
          change retained F c = 2*(first+d)+1 at hr'
          have htime : c+1+i ≤ c := finiteSelectedRank_mono F _ c hc.2.2.2.2.2.1 (by
            rw [hr']
            dsimp [d]
            omega)
          omega)
        rwa [Nat.add_sub_of_le hcH] at hv
      have hv := retained_three_intervals F mid b c H L hmb hbc hcH (min δ δ') hδmin h₁ h₂ h₃
      have hm : (H : ℝ)-mid ≥ (W : ℝ)/2 := by
        have H' : (2 : ℝ)*(W/2 : ℕ) ≤ W := by exact_mod_cast (show 2*(W/2) ≤ W by omega)
        dsimp [H,mid]; push_cast; linarith
      have H' : (W : ℝ)/32 ≤ ((H : ℝ)-mid-3*L-1)/2 := by
        linarith only [hm,hlarge',Nat.cast_nonneg (α := ℝ) L]
      nlinarith only [hv,mul_le_mul_of_nonneg_left H' hδmin]

end Agafonov.Algthermo.Heads
