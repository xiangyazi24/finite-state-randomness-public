module
public import Agafonov.Algthermo.Heads.FlagPhaseScales
@[expose] public section

/-!
# Physical exception budget of one flagged copy phase

For Theorem E of *Selection-based multi-head Kamae–Weiss*
(§3.7.2), blocks in the initial catch-up and terminal crossing
intervals are charged by rank span. Interior bad blocks are
charged by the monotone lag-band bound. The entire exceptional
budget is the phase length times a vanishing coefficient plus
a polynomial in the phase index.
-/

namespace Agafonov.Algthermo.Heads

open Algthermo Multihead
open scoped BigOperators Classical

noncomputable section

private theorem grid_left_distance {M : ℕ → ℕ} (hM : StrictMono M) {a b : ℕ} (hab : a ≤ b) :
    b-a ≤ M b-M a := by
  have h : StrictMono (fun t => M (a+t)-M a) := by
    intro t u htu
    have ht : M a ≤ M (a+t) := hM.monotone (by omega)
    have H := hM (show a+t < a+u by omega)
    change M (a+t)-M a < M (a+u)-M a
    omega
  have H := h.id_le (b-a)
  rwa [Nat.add_sub_of_le hab] at H

private theorem grid_card_of_span (M : ℕ → ℕ) (hM : StrictMono M) (S : Finset ℕ) (D : ℕ)
    (hspan : ∀ a ∈ S, ∀ b ∈ S, a ≤ b → M b-M a ≤ D) :
    S.card ≤ D+1 := by
  by_cases hS : S.Nonempty
  · let a := S.min' hS
    let b := S.max' hS
    have ha := S.min'_mem hS
    have hb := S.max'_mem hS
    have hab := S.min'_le b hb
    have hboundary := (grid_left_distance hM hab).trans (hspan a ha b hb hab)
    have hsub : S ⊆ Finset.Ico a (b+1) := fun u hu =>
      Finset.mem_Ico.mpr ⟨S.min'_le u hu,Nat.lt_succ_of_le (S.le_max' u hu)⟩
    exact (Finset.card_le_card hsub).trans (by rw [Nat.card_Ico]; omega)
  · simp [Finset.not_nonempty_iff_eq_empty.mp hS]

private theorem phase_weight_upper (j : ℕ) : (j+7)^2 ≤ 49*(j+1)^2 := by
  have h : j+7 ≤ 7*(j+1) := by omega
  exact (Nat.pow_le_pow_left h 2).trans_eq (by ring)

private theorem phase_shorter_than_lag (j : ℕ) (hj : 2 ≤ j) : (j+7)^2 < (j+1)^6 := by
  have hp : 3 ≤ j+1 := by omega
  have h : j+7 ≤ 3*(j+1) := by omega
  have h₂ : 3*(j+1) < (j+1)^3 := by
    rw [show (j+1)^3 = (j+1)*(j+1)^2 by ring,Nat.mul_comm 3]
    exact Nat.mul_lt_mul_of_pos_left (by
      exact (by decide : 3 < 3^2).trans_le (Nat.pow_le_pow_left hp 2)) (by omega)
  have H := Nat.pow_lt_pow_left (h.trans_lt h₂) (show 2 ≠ 0 by decide)
  rwa [← pow_mul] at H

/-- The exceptional length in an interval of one late phase is at
most a small multiple of that interval's physical length plus
the explicit costs of its two phase edges and the residue rows. -/
theorem flagPhase_exception_length {q k : ℕ} (G : AdaptiveMultiheadGambler (Fin 2) (Fin q) k)
    (x : FlagCopyRoots → Fin 2) (s m j : ℕ) (hj : 2 ≤ j)
    (hH : flagLagWindow j ≤ 2^j-1)
    (hphase : ∀ b < m, copyPhase
      (retained (fun t => copyFlags x t = 1) (flagBlockStart (s+b))/2) = j)
    (hden : ∀ a, a+flagDensityWidth j ≤ 2^(j+6) → flagDensityWidth j ≤
      4*(retained (fun v => copyFlags x v = 1) (a+flagDensityWidth j)-
         retained (fun v => copyFlags x v = 1) a))
    (hlocal : ∀ a L z, a+L ≤ 2^(j+6) → z ≤ 2*flagLagWindow j → flagLagWindow j ≤ flagBlockStart a →
      (((Finset.Ico a (a+L)).filter (fun b =>
        backwardFlagBand (copyFlags x) (flagBlockStart b) (flagLagRank j)
          (flagLagWindow j) z (4*flagLagWidth j))).card : ℝ) ≤
        2*((4*flagLagWidth j : ℕ) / Real.sqrt (flagLagRank j : ℝ))*(L : ℝ) +
          (flagLagWindow j : ℝ)*(30*((j : ℝ)+1))) :
    let r := 2*((4*flagLagWidth j : ℕ) / Real.sqrt (flagLagRank j : ℝ))
    let e := (flagLagWindow j : ℝ)*(30*((j : ℝ)+1))
    let C : ℕ := 8*(j+1)^6+8*(j+7)^2+2*flagDensityWidth j+10
    (∑ b ∈ Finset.range m, if flaggedExceptional copyLagSchedule G x (s+b)
      then (flagBlockLength (flagBlockStart (s+b)) : ℝ) else 0) ≤
        (49*(k : ℝ)*r)*((flagBlockStart (s+m) : ℝ)-flagBlockStart s) +
          ((j+7 : ℕ) : ℝ)^2*((C : ℝ)+
            (k : ℝ)*(((2*flagLagWindow j)/(2*flagLagWidth j)+1 : ℕ) : ℝ)*e) := by
  intro r e C
  have hr : 0 ≤ r := by
    change 0 ≤ (2 : ℝ)*(((4*flagLagWidth j : ℕ) : ℝ)/Real.sqrt (flagLagRank j : ℝ))
    exact mul_nonneg (by norm_num) (div_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _))
  have he : 0 ≤ e := by
    change 0 ≤ (flagLagWindow j : ℝ)*(30*((j : ℝ)+1))
    exact mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (by norm_num) (by positivity))
  by_cases hm₀ : m = 0
  · subst m
    simp only [Nat.add_zero,Finset.range_zero,Finset.sum_empty,sub_self,mul_zero,zero_add]
    exact mul_nonneg (by positivity)
      (add_nonneg (Nat.cast_nonneg _) (mul_nonneg (by positivity) he))
  let M (b : ℕ) := flagBlockStart (s+b)
  let L (b : ℕ) := flagBlockLength (M b)
  let R := retained (fun t => copyFlags x t = 1)
  let W := flagDensityWidth j
  let H := flagLagWindow j
  let w := flagLagWidth j
  let I := Finset.range m
  have hM : StrictMono M := fun _ _ h => flagBlockStart_strictMono (Nat.add_lt_add_left h s)
  have hW : 0 < W := by dsimp [W,flagDensityWidth]; positivity
  have hDenWidth : W ≤ 2^(j+5) := by
    have h := hH
    unfold flagLagWindow at h
    change W ≤ _
    have hp : (2 : ℕ)^j ≤ 2^(j+5) := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have hb (b : ℕ) (hb : b < m) := flagPhase_physical_bounds (copyFlags x) (M b) j W
    hW (hphase b hb) hden hDenWidth
  have hH' : H ≤ M 0 := hH.trans (hb 0 (by omega)).1
  have hL (b : ℕ) (hb' : b ∈ I) : (j+1)^2 ≤ L b ∧ L b ≤ (j+7)^2 :=
    (hb b (Finset.mem_range.mp hb')).2.2
  have hq (b : ℕ) (hb : b ∈ I) : 2^j-1 ≤ R (M b)/2 ∧ R (M b)/2 < 2^(j+1)-1 := by
    have h := copyPhase_bounds (R (M b)/2)
    rw [hphase b (Finset.mem_range.mp hb)] at h
    omega
  let A := I.filter (fun b => R (M b)/2 ≤ (2^j-1)+(j+1)^6)
  let F := I.filter (fun b => 2^(j+1)-1 ≤ R (M b)/2+L b)
  let P := I.filter (fun b => L b < (j+1)^6 ∧ (2^j-1)+(j+1)^6 < R (M b)/2 ∧
    R (M b)/2+L b < 2^(j+1)-1 ∧ flaggedExceptional copyLagSchedule G x (s+b))
  have hA : A.card ≤ 8*(j+1)^6+W+5 := by
    apply grid_card_of_span M hM A (8*(j+1)^6+W+4)
    intro a ha b hbb hab
    obtain ⟨haI,ha⟩ := Finset.mem_filter.mp ha
    obtain ⟨hbI,hbb⟩ := Finset.mem_filter.mp hbb
    exact flagPhase_short_interval (copyFlags x) W (2^(j+6)) (M a) (M b)
      ((j+1)^6) hW (hM.monotone hab) (hb b (Finset.mem_range.mp hbI)).2.1.le hden
      (by
        change R (M b)/2 ≤ R (M a)/2+(j+1)^6
        have hq₀ := (hq a haI).1
        change R (M b)/2 ≤ (2^j-1)+(j+1)^6 at hbb
        omega)
  have hF : F.card ≤ 8*(j+7)^2+W+5 := by
    apply grid_card_of_span M hM F (8*(j+7)^2+W+4)
    intro a ha b hbb hab
    obtain ⟨haI,ha⟩ := Finset.mem_filter.mp ha
    obtain ⟨hbI,_⟩ := Finset.mem_filter.mp hbb
    exact flagPhase_short_interval (copyFlags x) W (2^(j+6)) (M a) (M b)
      ((j+7)^2) hW (hM.monotone hab) (hb b (Finset.mem_range.mp hbI)).2.1.le hden
      (by
        change R (M b)/2 ≤ R (M a)/2+(j+7)^2
        have hu := (hL a haI).2
        have hv := (hq b hbI).2
        change 2^(j+1)-1 ≤ R (M a)/2+L a at ha
        omega)
  have hprefix : s+m ≤ 2^(j+6) := by
    have hlast := (hb (m-1) (by omega)).2.1
    have hmono : s+(m-1) ≤ flagBlockStart (s+(m-1)) := flagBlockStart_strictMono.id_le _
    change flagBlockStart (s+(m-1)) < 2^(j+6) at hlast
    omega
  have hP : (P.card : ℝ) ≤ (k : ℝ)*(r*(m : ℝ)+(((2*H)/(2*w)+1 : ℕ) : ℝ)*e) := by
    have Hcount := flagPhase_near_count G x s m j H W w hW
      (by unfold w flagLagWidth; positivity) hH' (by rfl)
      (fun b h => (hb b h).2.1.le) (fun b h => by
        have hL' := (hb b h).2.2.2
        change 10*flagBlockLength (M b)+2*W+10 ≤ 10*(j+7)^2+2*W+10
        omega)
      hden r e hr he
      (fun a d z hsize hmin hz => hlocal a d z (hsize.trans hprefix) hz
        (hH'.trans (flagBlockStart_strictMono.monotone (by simpa [M] using hmin))))
    simpa only [P,I,Nat.cast_ofNat,and_assoc] using Hcount
  let E := I.filter (fun b => flaggedExceptional copyLagSchedule G x (s+b))
  have hsub : E ⊆ (A∪F)∪P := by
    intro b hb
    obtain ⟨hbI,hbad⟩ := Finset.mem_filter.mp hb
    by_cases h₁ : b ∈ A∪F
    · exact Finset.mem_union.mpr (Or.inl h₁)
    · have hA' : ¬ b ∈ A := fun h => h₁ (Finset.mem_union.mpr (Or.inl h))
      have hF' : ¬ b ∈ F := fun h => h₁ (Finset.mem_union.mpr (Or.inr h))
      exact Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨hbI,
        ((hL b hbI).2.trans_lt (phase_shorter_than_lag j hj)),
        lt_of_not_ge (fun h => hA' (Finset.mem_filter.mpr ⟨hbI,h⟩)),
        lt_of_not_ge (fun h => hF' (Finset.mem_filter.mpr ⟨hbI,h⟩)),hbad⟩))
  have hcard : E.card ≤ A.card+F.card+P.card :=
    (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add_right (Finset.card_union_le _ _) _))
  have hC : A.card+F.card ≤ C := by
    change A.card+F.card ≤ 8*(j+1)^6+8*(j+7)^2+2*W+10
    omega
  have hsum : (∑ b ∈ I, (L b : ℝ)) =
      (flagBlockStart (s+m) : ℝ)-flagBlockStart s := by
    have hs (u : ℕ) : (∑ b ∈ Finset.range u, L b) + M 0 = M u := by
      induction u with
      | zero => simp
      | succ u ih =>
        rw [Finset.sum_range_succ]
        have he : M (u+1) = M u+L u := by
          change flagBlockStart (s+(u+1)) = flagBlockStart (s+u)+flagBlockLength (flagBlockStart (s+u))
          rw [show s+(u+1) = (s+u)+1 by omega,flagBlockStart]
        rw [he,← ih]
        ac_rfl
    have h := congrArg (fun n : ℕ => (n : ℝ)) (hs m)
    push_cast at h
    exact eq_sub_of_add_eq h
  have hlin : ((j+7 : ℕ) : ℝ)^2*(m : ℝ) ≤
      49*((flagBlockStart (s+m) : ℝ)-flagBlockStart s) := by
    have hlower : (((j+1 : ℕ) : ℝ)^2)*(m : ℝ) ≤ ∑ b ∈ I, (L b : ℝ) := by
      calc
        _ = ∑ _b ∈ I, ((j+1 : ℕ) : ℝ)^2 := by simp [I,nsmul_eq_mul,mul_comm]
        _ ≤ _ := Finset.sum_le_sum (fun b hb => by exact_mod_cast (hL b hb).1)
    have hupper : ((j+7 : ℕ) : ℝ)^2 ≤ 49*((j+1 : ℕ) : ℝ)^2 := by
      exact_mod_cast phase_weight_upper j
    rw [← hsum]
    exact (mul_le_mul_of_nonneg_right hupper (by positivity)).trans (by linarith)
  have hcast : (E.card : ℝ) ≤ (C : ℝ)+(k : ℝ)*(r*(m : ℝ)+(((2*H)/(2*w)+1 : ℕ) : ℝ)*e) :=
    by
      have hcard' : (E.card : ℝ) ≤ (A.card : ℝ)+(F.card : ℝ)+(P.card : ℝ) := by exact_mod_cast hcard
      have hC' : (A.card : ℝ)+(F.card : ℝ) ≤ (C : ℝ) := by exact_mod_cast hC
      exact hcard'.trans (add_le_add hC' hP)
  calc
    _ = ∑ b ∈ E, (L b : ℝ) := (Finset.sum_filter _ _).symm
    _ ≤ ((j+7 : ℕ) : ℝ)^2*(E.card : ℝ) := by
      rw [mul_comm,← nsmul_eq_mul,← Finset.sum_const]
      exact Finset.sum_le_sum (fun b hb => by
        exact_mod_cast (hL b (Finset.mem_filter.mp hb).1).2)
    _ ≤ ((j+7 : ℕ) : ℝ)^2*((C : ℝ)+(k : ℝ)*(r*(m : ℝ)+(((2*H)/(2*w)+1 : ℕ) : ℝ)*e)) :=
      mul_le_mul_of_nonneg_left hcast (by positivity)
    _ ≤ _ := by
      have h := mul_le_mul_of_nonneg_left hlin (mul_nonneg (Nat.cast_nonneg k) hr)
      dsimp only [H,w]
      linarith only [h]

end
end Agafonov.Algthermo.Heads
