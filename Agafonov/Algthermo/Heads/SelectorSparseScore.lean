module
public import Agafonov.Algthermo.Heads.SelectorGatedSource
public import Agafonov.Algthermo.Heads.PredictableSignRate
public import Mathlib.Probability.Independence.InfinitePi
@[expose] public section

/-!
# The output score of the geometrically gated selector

In *Selection-based multi-head Kamae–Weiss* (§3.14.16), a
sparse tested copy contributes one unit of reward. Every
remaining test has a bounded predictable coefficient on its
current independent raw letter.
-/

namespace Agafonov.Algthermo.Heads

open Algthermo Filter MeasureTheory Multihead Topology
open scoped BigOperators ENNReal Classical

noncomputable section

def selectorShiftFresh (u : List (Fin 2)) (f : ℕ → Fin 2) (i : ℕ) : Fin 2 :=
  if u.length ≤ i then f (i-u.length) else 0

/-- Extend the prescribed access word with raw roots starting
at index zero and the geometric adaptive copy rule. -/
def selectorGatedContinuation {q : ℕ} (R : SelectionRule 2 1 (Fin q)) (K M P : ℕ)
    (u : List (Fin 2)) (f : ℕ → Fin 2) : ℕ → Fin 2 :=
  selectorGatedTape R K M P u (selectorShiftFresh u f)

/-- At this pre-read physical prefix the constructed input
copies a letter and the finite output predictor tests it. -/
def selectorCopiedTest {q : ℕ} (R : SelectionRule 2 1 (Fin q)) (K M P : ℕ) (w : List (Fin 2)) : Prop :=
  (selectorGatedCopy R K M P w).isSome ∧ (selectorSparseNext R P w).isSome

def selectorFreshScoreCoeff {q : ℕ} (R : SelectionRule 2 1 (Fin q)) (K M P : ℕ)
    (u w : List (Fin 2)) : ℝ :=
  let v := selectorGatedWord R K M P u (selectorShiftFresh u (fun j => w[j]?.getD 0)) w.length
  if (selectorGatedCopy R K M P v).isSome then 0 else
    ((selectorSparseNext R P v).map kernelLetterSign).getD 0

private theorem selectorFreshScoreCoeff_bound {q : ℕ} (R : SelectionRule 2 1 (Fin q)) (K M P : ℕ)
    (u w : List (Fin 2)) : |selectorFreshScoreCoeff R K M P u w| ≤ 1 := by
  unfold selectorFreshScoreCoeff
  dsimp only
  split
  · norm_num
  · generalize selectorSparseNext R P
      (selectorGatedWord R K M P u (selectorShiftFresh u (fun j => w[j]?.getD 0)) w.length) = p
    cases p with
    | none => norm_num
    | some a => fin_cases a <;> norm_num [kernelLetterSign]

private theorem selectorGatedContinuation_prefix_coeff {q : ℕ} (R : SelectionRule 2 1 (Fin q)) (K M P : ℕ)
    (u : List (Fin 2)) (f : ℕ → Fin 2) (j : ℕ) :
    let x := selectorGatedContinuation R K M P u f
    let w := prefixList x (u.length+j)
    selectorFreshScoreCoeff R K M P u (prefixList f j) =
      if (selectorGatedCopy R K M P w).isSome then 0 else ((selectorSparseNext R P w).map kernelLetterSign).getD 0 := by
  intro x w
  let raw (i : ℕ) := (prefixList f j)[i]?.getD 0
  have hr (i : ℕ) (hi : i < u.length+j) : selectorShiftFresh u raw i = selectorShiftFresh u f i := by
    unfold selectorShiftFresh
    by_cases h : u.length ≤ i
    · rw [ite_eq_left h,ite_eq_left h]
      have h' : i-u.length < j := by omega
      simp only [raw,prefixList,List.getElem?_ofFn,dite_eq_left h',Option.getD_some]
    · rw [ite_eq_right h,ite_eq_right h]
  unfold selectorFreshScoreCoeff
  rw [prefix_length,selectorGatedWord_congr_fresh R K M P u _ _ j hr]
  rw [← selectorGatedTape_prefix R K M P u (selectorShiftFresh u f) j]
  rfl

private theorem selectorGatedContinuation_one_score {q : ℕ} (R : SelectionRule 2 1 (Fin q)) (K M P : ℕ)
    (u : List (Fin 2)) (f : ℕ → Fin 2) (j : ℕ) :
    let x := selectorGatedContinuation R K M P u f
    let w := prefixList x (u.length+j)
    ((selectorSparseNext R P w).map (fun a => kernelLetterSign a*kernelLetterSign (x (u.length+j)))).getD 0 =
      (if selectorCopiedTest R K M P w then 1 else 0)+
        selectorFreshScoreCoeff R K M P u (prefixList f j)*kernelLetterSign (f j) := by
  intro x w
  have hx := selectorGatedTape_next R K M P u (selectorShiftFresh u f) (u.length+j) (Nat.le_add_right _ _)
  have hraw : selectorShiftFresh u f (u.length+j) = f j := by
    simp only [selectorShiftFresh,ite_eq_left (Nat.le_add_right _ _),Nat.add_sub_cancel_left]
  have hnext : x (u.length+j) = (selectorGatedCopy R K M P w).getD (f j) := by
    dsimp only at hx
    rwa [hraw] at hx
  rw [selectorGatedContinuation_prefix_coeff R K M P u f j,hnext]
  unfold selectorCopiedTest
  cases hcopy : selectorGatedCopy R K M P w with
  | none => cases hpred : selectorSparseNext R P w <;> simp
  | some b =>
    cases hpred : selectorSparseNext R P w with
    | none => simp
    | some a =>
        have H := selectorSparseNext_eq_copy R K M P w hpred hcopy
        subst a
        fin_cases b <;> norm_num [hcopy,hpred,kernelLetterSign]

/-- The signed output reward of the causal continuation is
its initial reward, plus the number of tested copies and the
predictable score of its uncopied letters. -/
theorem selectorGatedContinuation_score {q : ℕ} (R : SelectionRule 2 1 (Fin q)) (K M P : ℕ)
    (u : List (Fin 2)) (f : ℕ → Fin 2) (n : ℕ) :
    let x := selectorGatedContinuation R K M P u f
    let y := output x (adaptiveFlag R x)
    (∑ i ∈ Finset.range (retained (adaptiveFlag R x) (u.length+n)), sparseSelectorReward P y i) =
      (∑ i ∈ Finset.range (retained (adaptiveFlag R x) u.length), sparseSelectorReward P y i)+
        (((Finset.range n).filter (fun j => selectorCopiedTest R K M P (prefixList x (u.length+j)))).card : ℝ)+
        predictableSignReward (selectorFreshScoreCoeff R K M P u) [] (prefixList f n) := by
  intro x y
  rw [← selectorSparseNext_sum R P x (u.length+n),← selectorSparseNext_sum R P x u.length]
  induction n with
  | zero => simp [predictableSignReward,prefix_zero]
  | succ n ih =>
    rw [Nat.add_succ,Finset.sum_range_succ,selectorGatedContinuation_one_score R K M P u f n,ih,
      AdaptiveMultiheadGambler.prefixList_snoc',predictableSignReward_snoc]
    simp only [Finset.card_filter,Finset.sum_range_succ,Nat.cast_add,Nat.cast_ite,Nat.cast_one,Nat.cast_zero]
    ring

/-- For almost every raw stream, cofinally many tested copies
at positive linear density give the selected tape strict
two-head dimension loss. -/
theorem selectorGatedContinuation_ae_dimension {q : ℕ} (R : SelectionRule 2 1 (Fin q))
    (K M P : ℕ) (hP : 0 < P) (u : List (Fin 2)) :
    ∀ᵐ f ∂(fairRootLaw ℕ),
      let x := selectorGatedContinuation R K M P u f
      let y := output x (adaptiveFlag R x)
      ∀ N : ℕ → ℕ, Tendsto N atTop atTop →
        Tendsto (fun j => retained (adaptiveFlag R x) (u.length+N j)) atTop atTop →
        ∀ ρ : ℝ, 0 < ρ →
          (∀ᶠ j in atTop, ρ*(N j : ℝ) ≤
            (((Finset.range (N j)).filter (fun i => selectorCopiedTest R K M P (prefixList x (u.length+i)))).card : ℝ)) →
          adim 2 {y} < 1 := by
  filter_upwards [predictableSignReward_ae_rate (selectorFreshScoreCoeff R K M P u)
    (selectorFreshScoreCoeff_bound R K M P u)] with f hf
  intro x y N hN hrank ρ hρ hcopy
  obtain ⟨δ,hδ,hδupper⟩ := exists_rat_btwn (show (0 : ℝ) < min 1 (ρ/4) by positivity)
  have hδ' : 0 < δ := by exact_mod_cast hδ
  have hmax : δ ≤ 1 := by exact_mod_cast (hδupper.le.trans (min_le_left _ _))
  let score (n : ℕ) := predictableSignReward (selectorFreshScoreCoeff R K M P u) [] (prefixList f n)
  let b : ℝ := ∑ i ∈ Finset.range (retained (adaptiveFlag R x) u.length), sparseSelectorReward P y i
  have herr : ∀ᶠ j in atTop, -(ρ/4)*(N j : ℝ) ≤ score (N j) := by
    have H := Metric.tendsto_nhds.1 (hf.comp hN) (ρ/4) (by positivity)
    filter_upwards [H,hN.eventually (eventually_ge_atTop (1 : ℕ))] with j hj hpos
    have hn : (0 : ℝ) < N j := Nat.cast_pos.mpr hpos
    have hj' : |score (N j)/(N j : ℝ)| < ρ/4 := by simpa only [Function.comp_apply,Real.dist_eq,sub_zero,score] using hj
    exact (le_div_iff₀ hn).1 (neg_le_of_abs_le hj'.le)
  have hb : ∀ᶠ j in atTop, -(ρ/4)*(N j : ℝ) ≤ b := by
    have hNR := (tendsto_natCast_atTop_atTop (R := ℝ)).comp hN
    have H := (hNR.const_mul_atTop (show 0 < ρ/4 by positivity)).eventually
      (eventually_ge_atTop (-b))
    exact H.mono (fun j hj => by simp only [Function.comp_apply] at hj; linarith only [hj])
  apply sparseSelector_dimension_of_reward P hP δ hδ' hmax y _ hrank
  filter_upwards [hcopy,herr,hb,hN.eventually (eventually_ge_atTop u.length)] with j hj hc hb hu
  rw [selectorGatedContinuation_score R K M P u f (N j)]
  have hret : (retained (adaptiveFlag R x) (u.length+N j) : ℝ) ≤ 2*(N j : ℝ) := by
    exact_mod_cast (retained_le (adaptiveFlag R x) _).trans (by omega)
  have h₁ := mul_le_mul_of_nonneg_left hret hδ.le
  have h₂ := mul_le_mul_of_nonneg_right (hδupper.le.trans (min_le_right _ _))
    (by positivity : 0 ≤ 2*(N j : ℝ))
  change _ ≤ b+_+score (N j)
  linarith only [hj,hc,hb,h₁,h₂]

private theorem selectorGatedTape_shift {q : ℕ} (R : SelectionRule 2 1 (Fin q))
    (K M P : ℕ) (u : List (Fin 2)) (raw : ℕ → Fin 2) :
    selectorGatedTape R K M P u raw =
      selectorGatedContinuation R K M P u (fun i => raw (u.length+i)) := by
  have hraw (i : ℕ) (hi : u.length ≤ i) :
      selectorShiftFresh u (fun j => raw (u.length+j)) i = raw i := by
    simp only [selectorShiftFresh,ite_eq_left hi,Nat.add_sub_of_le hi]
  funext i
  unfold selectorGatedContinuation selectorGatedTape
  by_cases h : i < u.length
  · rw [ite_eq_left h,ite_eq_left h]
  · rw [ite_eq_right h,ite_eq_right h,hraw i (by omega)]
    rw [selectorGatedWord_congr_suffix R K M P u raw _ (i-u.length)
      (fun j hj _ => (hraw j hj).symm)]

private theorem selectorRawShift_preserving (u : List (Fin 2)) :
    MeasurePreserving (fun (raw : ℕ → Fin 2) (i : ℕ) => raw (u.length+i))
      (fairRootLaw ℕ) (fairRootLaw ℕ) := by
  refine ⟨Measurable.of_eval (fun i => measurable_pi_apply _),?_⟩
  unfold fairRootLaw
  exact Measure.map_infinitePi_infinitePi_of_inj (fun a b h => Nat.add_left_cancel h)

/-- The original physical root stream has a sublinear noise score
after the prescribed prefix, and the count of tested copies is the
remaining signed gain. -/
theorem selectorGatedTape_ae_score {q : ℕ} (R : SelectionRule 2 1 (Fin q))
    (K M P : ℕ) (u : List (Fin 2)) :
    ∀ᵐ raw ∂(fairRootLaw ℕ),
      let x := selectorGatedTape R K M P u raw
      let y := output x (adaptiveFlag R x)
      ∃ noise : ℕ → ℝ, Tendsto (fun n => noise n/(n : ℝ)) atTop (𝓝 0) ∧
        ∀ n, (∑ i ∈ Finset.range (retained (adaptiveFlag R x) (u.length+n)), sparseSelectorReward P y i) =
          (∑ i ∈ Finset.range (retained (adaptiveFlag R x) u.length), sparseSelectorReward P y i)+
          (((Finset.range n).filter (fun j => selectorCopiedTest R K M P (prefixList x (u.length+j)))).card : ℝ)+noise n := by
  filter_upwards [(selectorRawShift_preserving u).quasiMeasurePreserving.ae
    (predictableSignReward_ae_rate (selectorFreshScoreCoeff R K M P u)
      (selectorFreshScoreCoeff_bound R K M P u))] with raw hnoise
  rw [selectorGatedTape_shift R K M P u raw]
  refine ⟨fun n => predictableSignReward (selectorFreshScoreCoeff R K M P u) []
    (prefixList (fun i => raw (u.length+i)) n),hnoise,?_⟩
  exact selectorGatedContinuation_score R K M P u (fun i => raw (u.length+i))

/-- The output dimension-loss criterion works on the original
physical root stream as well as the shifted continuation law. -/
theorem selectorGatedTape_ae_dimension {q : ℕ} (R : SelectionRule 2 1 (Fin q))
    (K M P : ℕ) (hP : 0 < P) (u : List (Fin 2)) :
    ∀ᵐ raw ∂(fairRootLaw ℕ),
      let x := selectorGatedTape R K M P u raw
      let y := output x (adaptiveFlag R x)
      ∀ N : ℕ → ℕ, Tendsto N atTop atTop →
        Tendsto (fun j => retained (adaptiveFlag R x) (u.length+N j)) atTop atTop →
        ∀ ρ : ℝ, 0 < ρ →
          (∀ᶠ j in atTop, ρ*(N j : ℝ) ≤
            (((Finset.range (N j)).filter (fun i => selectorCopiedTest R K M P (prefixList x (u.length+i)))).card : ℝ)) →
          adim 2 {y} < 1 := by
  filter_upwards [(selectorRawShift_preserving u).quasiMeasurePreserving.ae
    (selectorGatedContinuation_ae_dimension R K M P hP u)] with raw h
  rwa [selectorGatedTape_shift R K M P u raw]

end
end Agafonov.Algthermo.Heads
