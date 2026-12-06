module
public import Agafonov.Algthermo.Heads.AdaptiveFamily
public import Agafonov.Algthermo.Heads.BlockExceptionRates
public import Agafonov.Algthermo.Heads.FlagBlockGrid
public import Agafonov.Algthermo.Heads.FlaggedNoncontact
public import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
@[expose] public section

/-!
# Adaptive capital rates on the flagged source

For Theorem E of *Selection-based multi-head Kamae–Weiss* (§3.7.2),
the configuration union and Borel–Cantelli turn the clean-window
law into block bounds on the actual machine. A separate geometric
bound on the physical lengths of exceptional blocks then yields
all-head normality.
-/

namespace Agafonov.Algthermo.Heads

open Algthermo Filter MeasureTheory Multihead Topology
open scoped BigOperators ENNReal Classical

noncomputable section

/-- A fixed machine's block fails eligibility when its actual
incoming read windows meet the possible copy sources or the
leader block crosses a copy-phase boundary. -/
def flaggedExceptional {q k : ℕ} (g : ℕ → ℕ) (G : AdaptiveMultiheadGambler (Fin 2) (Fin q) k)
    (x : FlagCopyRoots → Fin 2) (j : ℕ) : Prop :=
  let N := flagBlockStart j
  let L := flagBlockLength N
  ¬ flaggedNoncontact g (copyFlags x) N L
      (flaggedPastData N L (G.run (flaggedRootTape g x) (2*N)).2)

private theorem flaggedBlock_union {q k : ℕ} (g : ℕ → ℕ)
    (G : AdaptiveMultiheadGambler (Fin 2) (Fin q) k) (j : ℕ) (c : ℝ) :
    let N := flagBlockStart j
    let L := flagBlockLength N
    let T := Real.exp (2*c*(L : ℝ))
    let x := flaggedRootTape g
    fairRootLaw FlagCopyRoots {z | ¬ flaggedExceptional g G z j ∧ T ≤
      (blockTrace G (prefixList (x z) (2*N)) (G.run (x z) (2*N)).1 (G.run (x z) (2*N)).2
        (prefixList (fun t => x z (2*N+t)) (2*L))).factors.prod} ≤
      ENNReal.ofReal ((q : ℝ)*2^k*((N : ℝ)+1)^k*Real.exp (-2*c*(L : ℝ))) := by
  intro N L T x
  let C := Fin q × (Fin k → Fin (2*N+1))
  let E (d : C) : Set (FlagCopyRoots → Fin 2) := {z |
    flaggedNoncontact g (copyFlags z) N L (flaggedPastData N L (fun i => (d.2 i).val)) ∧
    T ≤ (blockTrace G (prefixList (x z) (2*N)) d.1 (fun i => (d.2 i).val)
      (prefixList (fun t => x z (2*N+t)) (2*L))).factors.prod}
  have hsub : {z | ¬ flaggedExceptional g G z j ∧ T ≤
      (blockTrace G (prefixList (x z) (2*N)) (G.run (x z) (2*N)).1 (G.run (x z) (2*N)).2
        (prefixList (fun t => x z (2*N+t)) (2*L))).factors.prod} ⊆ ⋃ d, E d := by
    rintro z ⟨hg,hcapital⟩
    let d : C := ((G.run (x z) (2*N)).1,fun i =>
      ⟨(G.run (x z) (2*N)).2 i,Nat.lt_succ_of_le (G.position_le (x z) (2*N) i)⟩)
    exact Set.mem_iUnion.mpr ⟨d,not_not.mp hg,hcapital⟩
  have hrow (d : C) : fairRootLaw FlagCopyRoots (E d) ≤ ENNReal.ofReal (1/T) :=
    flaggedNoncontact_block_tail g N L G d.1 (fun i => (d.2 i).val) T (Real.exp_pos _)
  have hcard : Fintype.card C = q*(2*N+1)^k := by simp [C]
  have hT : 1/T = Real.exp (-2*c*(L : ℝ)) := by
    rw [one_div,← Real.exp_neg]
    congr 1
    ring
  have hcast : ((2*N+1 : ℕ) : ℝ) ≤ 2*((N : ℝ)+1) := by push_cast; linarith
  calc
    _ ≤ fairRootLaw FlagCopyRoots (⋃ d, E d) := measure_mono hsub
    _ ≤ ∑ d, fairRootLaw FlagCopyRoots (E d) := measure_iUnion_fintype_le _ _
    _ ≤ ∑ _d : C, ENNReal.ofReal (1/T) := Finset.sum_le_sum (fun d _ => hrow d)
    _ = ENNReal.ofReal ((q : ℝ)*((2*N+1 : ℕ) : ℝ)^k*Real.exp (-2*c*(L : ℝ))) := by
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
        ENNReal.ofReal_natCast,ENNReal.ofReal_pow (by positivity),ENNReal.ofReal_natCast]
      simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,hcard,hT,Nat.cast_mul,Nat.cast_pow]
    _ ≤ _ := ENNReal.ofReal_le_ofReal (by
      rw [mul_assoc (q : ℝ) (2^k) ((↑N+1)^k),← mul_pow]
      gcongr)

private theorem flaggedLog_blocks {q k : ℕ} (g : ℕ → ℕ)
    (G : AdaptiveMultiheadGambler (Fin 2) (Fin q) k)
    (hp : ∀ s b, 0 < G.factor s b) (c : ℝ) (hc : 0 < c) :
    ∀ᵐ z ∂(fairRootLaw FlagCopyRoots), ∀ᶠ j : ℕ in atTop,
      ¬ flaggedExceptional g G z j →
      let x := flaggedRootTape g z
      let N := flagBlockStart j
      let L := flagBlockLength N
      Real.log (G.finiteNormalizedCapital (prefixList x (2*flagBlockStart (j+1)))) ≤
        Real.log (G.finiteNormalizedCapital (prefixList x (2*N))) + c*(2*(L : ℝ)) := by
  let E (j : ℕ) : Set (FlagCopyRoots → Fin 2) :=
    let N := flagBlockStart j
    let L := flagBlockLength N
    let T := Real.exp (2*c*(L : ℝ))
    let x := flaggedRootTape g
    {z | ¬ flaggedExceptional g G z j ∧ T ≤
      (blockTrace G (prefixList (x z) (2*N)) (G.run (x z) (2*N)).1 (G.run (x z) (2*N)).2
        (prefixList (fun t => x z (2*N+t)) (2*L))).factors.prod}
  have hs := (flagBlock_tail_summable k (2*c) (by positivity)).mul_left ((q : ℝ)*2^k)
  have hsum : (∑' j, fairRootLaw FlagCopyRoots (E j)) ≠ ∞ :=
    ne_top_of_le_ne_top hs.tsum_ofReal_ne_top
      (tsum_le_tsum (fun j => (flaggedBlock_union g G j c).trans_eq (by
        congr 1
        ring_nf)))
  filter_upwards [ae_eventually_notMem (μ := fairRootLaw FlagCopyRoots) hsum] with z hz
  filter_upwards [hz] with j hj
  intro hgood x N L
  have htime : 2*flagBlockStart (j+1) = 2*N+2*L := by rw [flagBlockStart]; dsimp [N,L]; ring
  let M := (blockTrace G (prefixList x (2*N)) (G.run x (2*N)).1 (G.run x (2*N)).2
      (prefixList (fun t => x (2*N+t)) (2*L))).factors.prod
  have hbound : M < Real.exp (2*c*(L : ℝ)) :=
    lt_of_not_ge (fun h => hj ⟨hgood,h⟩)
  have hcap : G.finiteNormalizedCapital (prefixList x (2*N+2*L)) =
      G.finiteNormalizedCapital (prefixList x (2*N))*M := finiteCapital_append_block G x _ _
  have hpos := adaptiveTapeCapital_pos G x (fun t => hp (G.betState x t) (x t)) (2*N)
  have hend := adaptiveTapeCapital_pos G x (fun t => hp (G.betState x t) (x t)) (2*N+2*L)
  rw [hcap] at hend
  have hM := pos_of_mul_pos_right hend hpos.le
  rw [htime,hcap,Real.log_mul hpos.ne' hM.ne']
  have hlog := (Real.log_lt_log hM hbound).le
  rw [Real.log_exp] at hlog
  linarith

/-- If the physical lengths of exceptional blocks are sublinear for
each machine, the canonical flagged rank-copy source is all-head normal. -/
theorem flaggedRoot_ae_normal_of_exception_length (g : ℕ → ℕ)
    (hgeometry : ∀ q k (G : AdaptiveMultiheadGambler (Fin 2) (Fin q) k),
      ∀ᵐ z ∂(fairRootLaw FlagCopyRoots), Tendsto (fun j : ℕ =>
        (∑ i ∈ Finset.range j, if flaggedExceptional g G z i then
          (flagBlockLength (flagBlockStart i) : ℝ) else 0) / (flagBlockStart j : ℝ))
        atTop (𝓝 0)) :
    ∀ᵐ z ∂(fairRootLaw FlagCopyRoots), AllHeadNormal (flaggedRootTape g z) := by
  have H (k q : ℕ) : ∀ᵐ z ∂(fairRootLaw FlagCopyRoots),
      ∀ G : AdaptiveMultiheadGambler (Fin 2) (Fin q) k,
      (∀ s b, 0 < G.bet s b) →
      ∀ c : ℝ, 0 < c → ∀ᶠ n : ℕ in atTop,
        Real.log (G.finiteNormalizedCapital (prefixList (flaggedRootTape g z) n)) / (n : ℝ) < c := by
    let := adaptiveGambler_countable q k
    refine ae_all_iff.mpr (fun G => ?_)
    by_cases hG : ∀ s b, 0 < G.bet s b
    · have hp (s : Fin q) (b : Fin 2) : 0 < G.factor s b := by
        apply mul_pos (by norm_num [Fintype.card_fin])
        exact_mod_cast hG s b
      have hgrid (a : ℕ) : ∀ᵐ z ∂(fairRootLaw FlagCopyRoots), ∀ᶠ j : ℕ in atTop,
          ¬ flaggedExceptional g G z j →
          Real.log (G.finiteNormalizedCapital (prefixList (flaggedRootTape g z)
            (2*flagBlockStart (j+1)))) ≤
            Real.log (G.finiteNormalizedCapital (prefixList (flaggedRootTape g z)
              (2*flagBlockStart j))) + (1/((a : ℝ)+1))*(2*(flagBlockLength (flagBlockStart j) : ℝ)) :=
        flaggedLog_blocks g G hp _ (by positivity)
      filter_upwards [ae_all_iff.mpr hgrid, hgeometry q k G] with z hz hzero
      intro _
      let x := flaggedRootTape g z
      let u (n : ℕ) := Real.log (G.finiteNormalizedCapital (prefixList x n))
      let B (j : ℕ) := 2*flagBlockStart j
      have hB : StrictMono B := fun _ _ h =>
        Nat.mul_lt_mul_of_pos_left (flagBlockStart_strictMono h) (by decide)
      have hl (j : ℕ) : ((B (j+1)-B j : ℕ) : ℝ) = 2*(flagBlockLength (flagBlockStart j) : ℝ) := by
        have hn : B (j+1)-B j = 2*flagBlockLength (flagBlockStart j) := by
          unfold B
          rw [flagBlockStart,Nat.mul_add,Nat.add_sub_cancel_left]
        rw [hn,Nat.cast_mul,Nat.cast_ofNat]
      have hcast (j : ℕ) : (B j : ℝ) = 2*(flagBlockStart j : ℝ) := by dsimp [B]; push_cast; rfl
      have hs (n : ℕ) : u (n+1) ≤ u n+Real.log 2 := by
        unfold u
        rw [AdaptiveMultiheadGambler.prefixList_snoc',G.finiteNormalizedCapital_snoc,
          G.finiteBetState_prefix,
          Real.log_mul (adaptiveTapeCapital_pos G x (fun t => hp (G.betState x t) (x t)) n).ne'
            (hp _ _).ne']
        apply add_le_add_right
        apply Real.log_le_log (hp _ _)
        have hb := Finset.single_le_sum (f := fun a => G.factor (G.betState x n) a)
          (fun a _ => G.factor_nonneg _ a) (Finset.mem_univ (x n))
        simpa only [G.sum_factor,Fintype.card_fin,Nat.cast_ofNat] using hb
      apply logRate_of_small_exception_length u B hB (flaggedExceptional g G z) (Real.log 2)
        (Real.log_nonneg (by norm_num)) hs
      · convert hzero using 1
        funext j
        simp only [hl,hcast]
        have hcoeff :
            (∑ i ∈ Finset.range j, if flaggedExceptional g G z i then
                2*(flagBlockLength (flagBlockStart i) : ℝ) else 0) =
              2*∑ i ∈ Finset.range j, if flaggedExceptional g G z i then
                (flagBlockLength (flagBlockStart i) : ℝ) else 0 := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro i _
          by_cases h : flaggedExceptional g G z i <;> simp [h]
        rw [hcoeff,mul_div_mul_left _ _ (by norm_num : (2 : ℝ) ≠ 0)]
      · have H := flagBlockStart_strictMono.tendsto_atTop
        convert flagBlockLength_sublinear.comp H using 1
        funext j
        rw [hl,hcast]
        exact mul_div_mul_left _ _ (by norm_num)
      · intro c hc
        obtain ⟨a,ha⟩ := exists_nat_one_div_lt hc
        filter_upwards [hz a] with j hj hgood
        rw [hl]
        exact (hj hgood).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right ha.le (by positivity)))
    · exact ae_of_all _ (fun _ h => (hG h).elim)
  filter_upwards [ae_all_iff.mpr (fun k => ae_all_iff.mpr (H k))] with z hz
  exact allHeadNormal_of_logRate_bound (by decide) _
    (fun h _ q G hG c hc => hz (h-1) q G hG c hc)

end
end Agafonov.Algthermo.Heads
