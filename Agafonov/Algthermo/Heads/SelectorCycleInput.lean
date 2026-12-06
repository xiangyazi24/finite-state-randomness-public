module
public import Agafonov.Algthermo.Heads.AdaptiveFamily
public import Agafonov.Algthermo.Heads.SelectorPhaseCharges
@[expose] public section

/-!
# Full adaptive dimension of the causal selector source

The unbalanced selector construction in *Selection-based multi-head
Kamae–Weiss* (§3.9.3) combines noncontact replay with a sublinear
physical charge for exceptional blocks. Both bounds concern the
same selector tape. The countable family of machines gives one
full-dimension tape for every finite head count.
-/

namespace Agafonov.Algthermo.Heads

open Algthermo Filter MeasureTheory Multihead Topology
open scoped BigOperators Classical

noncomputable section

private theorem selectorCycle_phase_small : ∀ᶠ j : ℕ in atTop, (j+1)^2 ≤ 2^j := by
  filter_upwards [(tendsto_order.1 (selectorPhase_poly_ratio_zero 2)).2 1 zero_lt_one] with j hj
  have H := (div_lt_iff₀ (by positivity : (0 : ℝ) < 2^j)).1 hj
  rw [one_mul] at H
  exact_mod_cast H.le

private theorem selectorCycle_phase_rank (b : ℕ) :
    2*flagBlockStart b ≤ 2^(copyPhase (flagBlockStart b)+4) := by
  let j := copyPhase (flagBlockStart b)
  have H := (copyPhase_bounds (flagBlockStart b)).2
  have h₁ : (2 : ℕ)^(j+1) = 2^j*2 := pow_succ _ _
  have h₂ : (2 : ℕ)^(j+4) = 2^j*16 := by simp only [pow_add,show (2 : ℕ)^4 = 16 by decide]
  change 2*flagBlockStart b ≤ 2^(j+4)
  change flagBlockStart b+1 < 2^(j+1) at H
  omega

private theorem selectorCycle_logRate {q r k : ℕ} (S : Selector (Fin 2) (Fin q))
    (initial : List (Fin 2)) (C : Finset (Fin q)) (hC : ClosedLetterClass S.step C)
    (hi : S.run S.start initial ∈ C) (z : Fin q) (hz : z ∈ C) (hk : S.keep z = true)
    (hbad : ¬ ∃ δ : ℝ, 0 < δ ∧ ∀ s ∈ C, ∀ w : List (Fin 2),
      w ≠ [] → S.run s w = s → ((S.select s w).length : ℝ) = δ*(w.length : ℝ))
    (G : AdaptiveMultiheadGambler (Fin 2) (Fin r) k) (hG : ∀ s b, 0 < G.bet s b) :
    ∀ᵐ x ∂fairRootLaw SelectorCopyRoots, ∀ c : ℝ, 0 < c → ∀ᶠ n : ℕ in atTop,
      Real.log (G.finiteNormalizedCapital (prefixList (selectorCycleTape S initial x) n))/(n : ℝ) < c := by
  let s := S.run S.start initial
  have hfactor (t : Fin r) (b : Fin 2) : 0 < G.factor t b := by
    apply mul_pos (by norm_num [Fintype.card_fin])
    exact_mod_cast hG t b
  obtain ⟨A,hA,hoccup⟩ := selectorPhase_ae_occupation S s C hC hi z hz hk hbad
  have hrow (D : ℕ) := hoccup (fun j => 2^(j+1)) (selectorPhaseDelayBound D)
    (fun j => 4*selectorPhaseReadWidth D j) (fun j => 8*((j : ℝ)+1))
    (fun j => by positivity) (selectorPhase_union_summable D)
  have hcap (c a : ℕ) := selectorCycleGrid_good_log S initial G hfactor c
    (1/((a : ℝ)+1)) (by positivity)
  filter_upwards [selectorPosition_ae_scales S s C hC hi z hz hk selectorCycleLag,
    ae_all_iff.mpr hrow,ae_all_iff.mpr (fun c => ae_all_iff.mpr (hcap c))] with x hx hr hg
  obtain ⟨d,D,hD,hP,ht⟩ := hx
  let P := selectorPosition S s selectorCycleLag x
  let B := selectorCycleGridTime S initial x
  let bad (b : ℕ) := ¬ selectorCycleBlockGood S initial G x b
  let fee (b : ℕ) : ℝ := if bad b then ((B (b+1)-B b : ℕ) : ℝ) else 0
  let φ (b : ℕ) := copyPhase (flagBlockStart b)
  have hφ : Tendsto φ atTop atTop := copyPhase_tendsto.comp flagBlockStart_strictMono.tendsto_atTop
  have hB : StrictMono B := by
    intro a b hab
    exact Nat.add_lt_add_left ((selectorPosition_strictMono S s selectorCycleLag x hP)
      (Nat.mul_lt_mul_of_pos_left (flagBlockStart_strictMono hab) (by decide))) _
  have hBR (b : ℕ) : flagBlockStart b ≤ B b := by
    have H := (selectorPosition_strictMono S s selectorCycleLag x hP).id_le (2*flagBlockStart b)
    change flagBlockStart b ≤ initial.length+P (2*flagBlockStart b)
    change 2*flagBlockStart b ≤ P (2*flagBlockStart b) at H
    omega
  have hfee (b : ℕ) : 0 ≤ fee b := by unfold fee; split <;> positivity
  let K := 32*(k : ℝ)*(q : ℝ)*(D : ℝ)^2*A
  let M := 2*(D : ℝ)*(5+27*(k : ℝ)*(2*(D : ℝ)+1))
  have hcoeff : Tendsto (fun j : ℕ => K/((j : ℝ)+1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
  have hzero := flagGrid_sublinear_charge φ (copyPhase_mono.comp flagBlockStart_strictMono.monotone)
    hφ (fun _ => le_rfl) fee hfee 33 M (by unfold M; positivity) (by
      intro ε hε
      filter_upwards [ht,hr D,selectorCycle_phase_small,(tendsto_order.1 hcoeff).2 ε hε]
        with j hj hrow hsmall hδ
      intro a m hphase
      exact (selectorPhase_exceptionCharge S initial G x j a m D hD A hA.le hphase hsmall hP
        (fun r h => (hj r h).2) hrow).trans (add_le_add
        (mul_le_mul_of_nonneg_right hδ.le (sub_nonneg.mpr (Nat.cast_le.mpr
          (flagBlockStart_strictMono.monotone (Nat.le_add_right _ _))))) le_rfl))
  have hcharge : Tendsto (fun n : ℕ => (∑ b ∈ Finset.range n, fee b)/(B n : ℝ)) atTop (𝓝 0) := by
    apply squeeze_zero' (Eventually.of_forall
      (fun _ => div_nonneg (Finset.sum_nonneg (fun b _ => hfee b)) (Nat.cast_nonneg _))) _ hzero
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    exact div_le_div_of_nonneg_left (Finset.sum_nonneg (fun b _ => hfee b))
      (Nat.cast_pos.mpr (hn.trans (flagBlockStart_strictMono.id_le n))) (Nat.cast_le.mpr (hBR n))
  have hlen : ∀ᶠ b : ℕ in atTop, B (b+1)-B b ≤ 2*D*(φ b+1)^3 := by
    filter_upwards [hφ.eventually (ht.and selectorCycle_phase_small)] with b hb
    exact selectorCycleGrid_length_le S initial x b (φ b) D rfl hb.2 (fun r h => (hb.1 r h).2)
  have hlength : Tendsto (fun b : ℕ => ((B (b+1)-B b : ℕ) : ℝ)/(B b : ℝ)) atTop (𝓝 0) := by
    have H := ((phase_poly_tendsto 3).comp flagBlockStart_strictMono.tendsto_atTop).const_mul (2*(D : ℝ))
    rw [mul_zero] at H
    change Tendsto (fun b : ℕ => 2*(D : ℝ)*
      (((φ b+1 : ℕ) : ℝ)^3/(flagBlockStart b : ℝ))) atTop (𝓝 0) at H
    push_cast at H
    apply squeeze_zero' (Eventually.of_forall (fun b => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))) _ H
    filter_upwards [hlen,eventually_ge_atTop (1 : ℕ)] with b hb hb₁
    have hpos : 0 < (flagBlockStart b : ℝ) := Nat.cast_pos.mpr (hb₁.trans (flagBlockStart_strictMono.id_le b))
    rw [← mul_div_assoc]
    refine (div_le_div_of_nonneg_right (show ((B (b+1)-B b : ℕ) : ℝ) ≤
      2*(D : ℝ)*((φ b : ℝ)+1)^3 by exact_mod_cast hb) (Nat.cast_nonneg _)).trans ?_
    exact div_le_div_of_nonneg_left (by positivity) hpos (Nat.cast_le.mpr (hBR b))
  let tape := selectorCycleTape S initial x
  let u (n : ℕ) := Real.log (G.finiteNormalizedCapital (prefixList tape n))
  have hs (n : ℕ) : u (n+1) ≤ u n+Real.log 2 := by
    unfold u
    rw [AdaptiveMultiheadGambler.prefixList_snoc',G.finiteNormalizedCapital_snoc,G.finiteBetState_prefix,
      Real.log_mul (adaptiveTapeCapital_pos G tape (fun t => hfactor (G.betState tape t) (tape t)) n).ne'
        (hfactor _ _).ne']
    apply add_le_add le_rfl
    apply Real.log_le_log (hfactor _ _)
    have hb := Finset.single_le_sum (f := fun a => G.factor (G.betState tape n) a)
      (fun a _ => G.factor_nonneg _ a) (Finset.mem_univ (tape n))
    simpa only [G.sum_factor,Fintype.card_fin,Nat.cast_ofNat] using hb
  have hcharge' : Tendsto (fun n : ℕ => (∑ i ∈ Finset.range n,
      @ite ℝ (bad i) (Classical.propDecidable (bad i)) ((B (i+1)-B i : ℕ) : ℝ) 0)/(B n : ℝ)) atTop (𝓝 0) := by
    apply hcharge.congr
    intro n
    apply congrArg (fun v : ℝ => v/(B n : ℝ))
    apply Finset.sum_congr rfl
    intro i hi
    unfold fee
    by_cases hb : bad i
    · simp only [ite_eq_left hb]
    · simp only [ite_eq_right hb]
  apply logRate_of_small_exception_length u B hB bad (Real.log 2) (Real.log_nonneg (by norm_num))
    hs hcharge' hlength
  intro ε hε
  obtain ⟨a,ha⟩ := exists_nat_one_div_lt hε
  filter_upwards [hg d a,hφ.eventually ht,hlen,hφ.eventually (eventually_ge_atTop D)]
    with b hgood hb hL hD' hnot
  change D ≤ φ b at hD'
  have hlin := (hb _ (selectorCycle_phase_rank b)).1
  have hbud : B (b+1)-B b ≤ 2*selectorPhaseBudget (φ b) := by
    refine hL.trans ?_
    unfold selectorPhaseBudget
    have H := Nat.mul_le_mul_right ((φ b+1)^3) (show 2*D ≤ 2*(φ b+1) by omega)
    rwa [show (φ b+1)^4 = (φ b+1)*(φ b+1)^3 from pow_succ' _ _,← Nat.mul_assoc]
  exact (hgood hP (Nat.le_of_lt hlin) hbud (not_not.mp hnot)).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_right ha.le (Nat.cast_nonneg _)))

/-- In a reachable unbalanced class that retains letters, the
causal selected-rank copy tape has full adaptive dimension almost surely. -/
theorem selectorCycleTape_ae_allHeadNormal {q : ℕ} (S : Selector (Fin 2) (Fin q))
    (initial : List (Fin 2)) (C : Finset (Fin q)) (hC : ClosedLetterClass S.step C)
    (hi : S.run S.start initial ∈ C) (z : Fin q) (hz : z ∈ C) (hk : S.keep z = true)
    (hbad : ¬ ∃ δ : ℝ, 0 < δ ∧ ∀ s ∈ C, ∀ w : List (Fin 2),
      w ≠ [] → S.run s w = s → ((S.select s w).length : ℝ) = δ*(w.length : ℝ)) :
    ∀ᵐ x ∂fairRootLaw SelectorCopyRoots, AllHeadNormal (selectorCycleTape S initial x) := by
  have H (k r : ℕ) : ∀ᵐ x ∂fairRootLaw SelectorCopyRoots,
      ∀ G : AdaptiveMultiheadGambler (Fin 2) (Fin r) k, (∀ s b, 0 < G.bet s b) →
      ∀ c : ℝ, 0 < c → ∀ᶠ n : ℕ in atTop,
        Real.log (G.finiteNormalizedCapital (prefixList (selectorCycleTape S initial x) n))/(n : ℝ) < c := by
    let := adaptiveGambler_countable r k
    refine ae_all_iff.mpr (fun G => ?_)
    by_cases hG : ∀ s b, 0 < G.bet s b
    · filter_upwards [selectorCycle_logRate S initial C hC hi z hz hk hbad G hG] with x hx _
      exact hx
    · exact ae_of_all _ (fun _ h => (hG h).elim)
  filter_upwards [ae_all_iff.mpr (fun k => ae_all_iff.mpr (H k))] with x hx
  exact allHeadNormal_of_logRate_bound (by decide) _ (fun h _ r G hG c hc => hx (h-1) r G hG c hc)

end
end Agafonov.Algthermo.Heads
