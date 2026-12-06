module
public import Agafonov.Algthermo.Heads.SelectorStageUniformTests
public import Agafonov.Algthermo.Heads.SelectorStageBudgetLimit
public import Agafonov.Algthermo.Heads.SelectorStageCapitalRate
public import Agafonov.Algthermo.Heads.AdaptiveFamily
@[expose] public section

/-!
# Full input logarithmic rates from the physical stage tests

The physical noncontact argument in *Selection-based multi-head
Kamae–Weiss* (§3.14.15) gives a bound at every prefix of a
geometric stage. Its normalized charge vanishes. Intersecting
the good tests for the countable machine family gives all-head
normality of the same causal input.
-/

namespace Agafonov.Algthermo.Heads

open Algthermo Multihead Filter MeasureTheory Topology
open scoped Classical

private theorem selectorLog_of_blockCount {r k : ℕ}
    (G : AdaptiveMultiheadGambler (Fin 2) (Fin r) k) (hG : ∀ s a, 0 < G.bet s a)
    (x : ℕ → Fin 2) (a O L : ℕ) (hL : 0 < L) (τ : ℝ) (hτ : 0 ≤ τ)
    (n : ℕ) (hn : a ≤ n) (hn' : n ≤ O) :
    let cap (n : ℕ) := Real.log (G.finiteNormalizedCapital (prefixList x n))
    let T := (2 : ℝ)^τ
    let bad (i : ℕ) : Prop :=
      let t := a+i*L
      T ≤ (blockTrace G (prefixList x t) (G.run x t).1 (G.run x t).2
        (prefixList (fun j => x (t+j)) L)).factors.prod
    let E := ((Finset.range ((O-a)/L)).filter bad).card
    cap n ≤ cap a+(τ*Real.log 2)*((O-a)/L : ℕ)+Real.log 2*(L : ℝ)*(E+1) := by
  intro cap T bad E
  have hfactor (s : Fin r) (c : Fin 2) : 0 < G.factor s c := by
    apply mul_pos (by norm_num [Fintype.card_fin])
    exact_mod_cast hG s c
  have hstep (n : ℕ) : cap (n+1) ≤ cap n+Real.log 2 := by
    unfold cap
    rw [AdaptiveMultiheadGambler.prefixList_snoc',G.finiteNormalizedCapital_snoc,G.finiteBetState_prefix,
      Real.log_mul (adaptiveTapeCapital_pos G x (fun t => hfactor (G.betState x t) (x t)) n).ne'
        (hfactor _ _).ne']
    apply add_le_add le_rfl
    apply Real.log_le_log (hfactor _ _)
    have H' := Finset.single_le_sum (f := fun c => G.factor (G.betState x n) c)
      (fun c _ => G.factor_nonneg _ c) (Finset.mem_univ (x n))
    simpa only [G.sum_factor,Fintype.card_fin,Nat.cast_ofNat] using H'
  have hlog : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hgoodGain (i : ℕ) (_ : i < (O-a)/L) (hb' : ¬ bad i) :
      cap (a+(i+1)*L) ≤ cap (a+i*L)+τ*Real.log 2 := by
    let t := a+i*L
    let m := (blockTrace G (prefixList x t) (G.run x t).1 (G.run x t).2
      (prefixList (fun j => x (t+j)) L)).factors.prod
    have hcap := finiteCapital_append_block G x t L
    have hstart := adaptiveTapeCapital_pos G x (fun n => hfactor (G.betState x n) (x n)) t
    have hend := adaptiveTapeCapital_pos G x (fun n => hfactor (G.betState x n) (x n)) (t+L)
    rw [hcap] at hend
    have hm : 0 < m := pos_of_mul_pos_right hend hstart.le
    have hT : m < T := lt_of_not_ge hb'
    rw [show a+(i+1)*L = t+L by unfold t; ring]
    change cap (t+L) ≤ cap t+τ*Real.log 2
    unfold cap
    rw [hcap,Real.log_mul hstart.ne' hm.ne']
    apply add_le_add le_rfl
    have H' := Real.log_le_log hm hT.le
    change Real.log m ≤ Real.log ((2 : ℝ)^τ) at H'
    rwa [Real.log_rpow (by norm_num : (0 : ℝ) < 2)] at H'
  exact selectorStagePrefix_log_le cap (Real.log 2) (τ*Real.log 2) hlog
    (mul_nonneg hτ hlog) hstep a O L hL bad E le_rfl hgoodGain n hn hn'


private theorem selectorPhysicalStage_log_le {q r k : ℕ} (R : SelectionRule 2 1 (Fin q))
    (C : Finset (Fin q × Fin 2)) (D : Finset ((Fin q × Fin 2) × Bool))
    (b M P j B C₀ D₀ e : ℕ) (hb : 2 ≤ b) (hM : 0 < M) (hK : 4*M ≤ b^2)
    (A δ δ' : ℝ) (hA : 0 ≤ A) (hδ' : 0 < δ') (hD₀ : 4 ≤ δ'*D₀)
    (u : List (Fin 2)) (raw : ℕ → Fin 2) (hu : u.length ≤ corridorStageStart (b^2) j+corridorStageWidth (b^2) j)
    (G : AdaptiveMultiheadGambler (Fin 2) (Fin r) k) (hG : ∀ s a, 0 < G.bet s a)
    (hgood : selectorPhysicalStageGood R C D b M P j B C₀ D₀ e A δ δ' u G raw) :
    let x := selectorGatedTape R (b^2) M P u raw
    let cap (n : ℕ) := Real.log (G.finiteNormalizedCapital (prefixList x n))
    let a := corridorStageStart (b^2) (j+1)
    let O := corridorStageStart (b^2) (j+2)
    (∀ n ≥ a, selectorFreeState R x n ∈ C ∧ selectorActualParityVertex R x n ∈ D) →
    ∀ n, a ≤ n → n ≤ O → cap n ≤ cap a+selectorPhysicalStageCharge b B C₀ D₀ e k j A := by
  intro x cap a O hclass n hn hn'
  let K := b^2
  let L := selectorPhysicalStageLength j
  let w := selectorPhysicalSourceWidth D₀ j
  let d := selectorPhysicalStageStride j*B
  let radius := selectorPhysicalStageRadius C₀ b j
  let κ := ((4*(w+L) : ℕ) : ℝ)*(A/Real.sqrt ((selectorPhysicalStageStride j : ℝ)+1))
  let τ := selectorPhysicalStageExponent b e j
  let T := (2 : ℝ)^τ
  let H := a+corridorStageWidth K (j+1)
  have hL : 0 < L := by unfold L selectorPhysicalStageLength; positivity
  have hD : 0 < D₀ := Nat.cast_pos.mp
    (pos_of_mul_pos_right (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 4) hD₀) hδ'.le)
  have hwidth : L ≤ w := by
    change L ≤ D₀*(L+1)
    have H' := Nat.mul_le_mul_right (L+1) (show 1 ≤ D₀ by omega)
    rw [one_mul] at H'
    omega
  have hw : 2*(L+1 : ℕ) ≤ δ'*(w : ℝ)/2 := by
    have H' := mul_le_mul_of_nonneg_right hD₀ (show 0 ≤ (L : ℝ)+1 by positivity)
    unfold w selectorPhysicalSourceWidth
    push_cast
    change 2*((L : ℝ)+1) ≤ δ'*((D₀ : ℝ)*((L : ℝ)+1))/2
    nlinarith only [H']
  have hτ : 0 ≤ τ := by
    unfold τ selectorPhysicalStageExponent
    have hlog : 0 ≤ Real.log (b : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ b by omega))
    have hlog' : 0 < Real.log 2 := Real.log_pos (by norm_num)
    positivity
  obtain ⟨hfresh,hpair,hnoncontact,hraw⟩ := hgood
  let bad (i : ℕ) : Prop :=
    let t := a+i*L
    T ≤ (blockTrace G (prefixList x t) (G.run x t).1 (G.run x t).2
      (prefixList (fun j => x (t+j)) L)).factors.prod
  let E := ((Finset.range ((O-a)/L)).filter bad).card
  have hκ : 0 ≤ κ := mul_nonneg (Nat.cast_nonneg _) (div_nonneg hA (Real.sqrt_nonneg _))
  have hE : (E : ℝ) ≤ 2+(k : ℝ)*(2*κ*(H+1 : ℕ)+
      ((2*radius/(2*(w+L))+1 : ℕ) : ℝ)*(d : ℝ)*(τ+1)) :=
    selectorStageBadBlockCount_le R C D K M P j hM hK u raw hu L w d radius L hL hwidth κ τ δ δ'
      hκ hτ hw G T hclass hfresh hpair hnoncontact hraw
  have H' := selectorLog_of_blockCount G hG x a O L hL τ hτ n hn hn'
  change cap n ≤ cap a+(τ*Real.log 2)*((O-a)/L : ℕ)+Real.log 2*(L : ℝ)*(E+1) at H'
  apply H'.trans
  unfold selectorPhysicalStageCharge
  rw [← add_assoc]
  apply add_le_add le_rfl
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (Real.log_nonneg (by norm_num)) (Nat.cast_nonneg L))
  calc
    _ ≤ (2+(k : ℝ)*(2*κ*(H+1 : ℕ)+((2*radius/(2*(w+L))+1 : ℕ) : ℝ)*(d : ℝ)*(τ+1)))+1 :=
      add_le_add hE le_rfl
    _ = _ := by ring

/-- On any tape whose lifted entrance remains in the closed class,
eventually good uniform stages imply zero upper log-capital rate. -/
theorem selectorPhysicalInput_logRate {q r k : ℕ} (R : SelectionRule 2 1 (Fin q))
    (C : Finset (Fin q × Fin 2)) (D : Finset ((Fin q × Fin 2) × Bool))
    (b M P B C₀ D₀ e : ℕ) (hb : 2 ≤ b) (hM : 0 < M) (hK : 4*M ≤ b^2)
    (A δ δ' : ℝ) (hA : 0 ≤ A) (hδ' : 0 < δ') (hD₀ : 4 ≤ δ'*D₀)
    (u : List (Fin 2)) (raw : ℕ → Fin 2)
    (G : AdaptiveMultiheadGambler (Fin 2) (Fin r) k) (hG : ∀ s a, 0 < G.bet s a)
    (hgood : ∀ᶠ j : ℕ in atTop, selectorPhysicalStageGood R C D b M P j B C₀ D₀ e A δ δ' u G raw) :
    let x := selectorGatedTape R (b^2) M P u raw
    (∀ n ≥ u.length, selectorFreeState R x n ∈ C ∧ selectorActualParityVertex R x n ∈ D) →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      Real.log (G.finiteNormalizedCapital (prefixList x n))/(n : ℝ) < ε := by
  intro x hclass
  let cap (n : ℕ) := Real.log (G.finiteNormalizedCapital (prefixList x n))
  apply selectorGeometric_logRate cap (b^2) (by nlinarith)
  intro ε hε
  have he := (tendsto_order.1 (selectorPhysicalStageCharge_zero b B C₀ D₀ e k hb A hA)).2 ε hε
  have hlarge := selectorStage_eventually_large b u.length 0 0 hb
  obtain ⟨J,hJ⟩ := eventually_atTop.mp ((hgood.and he).and hlarge)
  filter_upwards [eventually_ge_atTop (J+1)] with j hj
  let j₀ := j-1
  have hj₀ : j₀+1 = j := by unfold j₀; omega
  obtain ⟨⟨hgood',hε'⟩,hu,_,_,_⟩ := hJ j₀ (by unfold j₀; omega)
  have hstart : u.length ≤ corridorStageStart (b^2) (j₀+1) :=
    hu.trans (selectorStageEnd_le_next (b^2) j₀ (by nlinarith))
  intro n hn hn'
  rw [← hj₀] at hn hn' ⊢
  have H' := selectorPhysicalStage_log_le R C D b M P j₀ B C₀ D₀ e hb hM hK A δ δ'
    hA hδ' hD₀ u raw hu G hG hgood' (fun n hn => hclass n (hstart.trans hn)) n hn hn'
  have hp : 0 < (corridorStageStart (b^2) (j₀+1) : ℝ) := by unfold corridorStageStart; positivity
  exact H'.trans (add_le_add le_rfl ((div_lt_iff₀ hp).mp hε').le)

end Agafonov.Algthermo.Heads
