module
public import Agafonov.Algthermo.Heads.PairingPhysicalPrefix
public import Agafonov.Algthermo.SelectorExitBounds
public import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
public import Agafonov.Algthermo.Heads.WeightedReplayTree
@[expose] public section

/-!
# Capital factors at the flag positions

For each fixed adaptive machine in the three-head separation
(§7.2), keep its controller updates but count only its wagers
at the two flag columns. The reference law gives mean one to
this product. Polynomial prefix domination then excludes a
positive exponential flag-only gain under the actual law.
-/

namespace Agafonov.Algthermo.Heads

open Algthermo Filter Function MeasureTheory Multihead
open scoped BigOperators ENNReal Classical

noncomputable section

def flagFactor {q k : ℕ} (G : AdaptiveMultiheadGambler (Fin 2) (Fin q) k)
    (w : List (Fin 2)) (b : Fin 2) : ℝ :=
  if w.length%4 < 2 then G.factor (G.finiteBetState w) b else 1

/-- Product of the machine's factors at the two flag columns. -/
def pairingFlagCapital {q k : ℕ} (G : AdaptiveMultiheadGambler (Fin 2) (Fin q) k)
    (w : List (Fin 2)) : ℝ :=
  causalWordMultiplier (flagFactor G) [] w

/-- The data-only factor uses the same pre-read state, and skips
the two flag positions. -/
def pairingDataFactor {q k : ℕ} (G : AdaptiveMultiheadGambler (Fin 2) (Fin q) k)
    (w : List (Fin 2)) (b : Fin 2) : ℝ :=
  if 2 ≤ w.length%4 then G.factor (G.finiteBetState w) b else 1

/-- Product of all wagers at data positions while keeping the full run. -/
def pairingDataCapital {q k : ℕ} (G : AdaptiveMultiheadGambler (Fin 2) (Fin q) k)
    (w : List (Fin 2)) : ℝ :=
  causalWordMultiplier (pairingDataFactor G) [] w

private theorem flagFactor_nonneg {q k : ℕ} (G : AdaptiveMultiheadGambler (Fin 2) (Fin q) k)
    (w : List (Fin 2)) (b : Fin 2) : 0 ≤ flagFactor G w b := by
  unfold flagFactor
  split
  · exact G.factor_nonneg _ _
  · norm_num

private theorem pairingFlagCapital_snoc {q k : ℕ} (G : AdaptiveMultiheadGambler (Fin 2) (Fin q) k)
    (w : List (Fin 2)) (b : Fin 2) :
    pairingFlagCapital G (w++[b]) = pairingFlagCapital G w*flagFactor G w b := by
  unfold pairingFlagCapital
  rw [causalWordMultiplier_append]
  simp only [causalWordMultiplier,List.nil_append,mul_one]

/-- Add one physical letter to the data-only capital. -/
theorem pairingDataCapital_snoc {q k : ℕ} (G : AdaptiveMultiheadGambler (Fin 2) (Fin q) k)
    (w : List (Fin 2)) (b : Fin 2) :
    pairingDataCapital G (w++[b]) = pairingDataCapital G w*pairingDataFactor G w b := by
  unfold pairingDataCapital
  rw [causalWordMultiplier_append]
  simp only [causalWordMultiplier,List.nil_append,mul_one]

/-- The flag and data products multiply to the normalized capital
on any physical prefix. Both products use all observed letters. -/
theorem pairingCapital_factorization {q k : ℕ} (G : AdaptiveMultiheadGambler (Fin 2) (Fin q) k)
    (w : List (Fin 2)) :
    G.finiteNormalizedCapital w = pairingFlagCapital G w*pairingDataCapital G w := by
  induction w using List.reverseRecOn with
  | nil => simp [AdaptiveMultiheadGambler.finiteNormalizedCapital,AdaptiveMultiheadGambler.finiteFactors,
      AdaptiveMultiheadGambler.wordTrace,pairingFlagCapital,pairingDataCapital,causalWordMultiplier]
  | append_singleton w a ih =>
    rw [G.finiteNormalizedCapital_snoc,ih,pairingFlagCapital_snoc,pairingDataCapital_snoc]
    by_cases h : w.length%4 < 2
    · simp only [flagFactor,ite_eq_left h,pairingDataFactor,ite_eq_right (not_le.mpr h),mul_one]
      ring
    · simp only [flagFactor,ite_eq_right h,pairingDataFactor,ite_eq_left (le_of_not_gt h),mul_one]
      ring

def wordCylinder (x : PairingReferenceSpace → ℕ → Fin 2) {n : ℕ}
    (w : Fin n → Fin 2) : Set PairingReferenceSpace :=
  {z | ∀ i : Fin n, x z i.val = w i}

private theorem wordCylinder_snoc (x : PairingReferenceSpace → ℕ → Fin 2)
    {n : ℕ} (w : Fin n → Fin 2) (b : Fin 2) :
    wordCylinder x (Fin.snoc w b) = wordCylinder x w ∩ {z | x z n = b} := by
  ext z
  constructor
  · intro h
    refine ⟨fun i => ?_,?_⟩
    · have H := h i.castSucc
      simpa only [Fin.val_castSucc,Fin.snoc_castSucc] using H
    · have H := h (Fin.last n)
      change x z n = b
      simpa only [Fin.val_last,Fin.snoc_last] using H
  · rintro ⟨h,hb⟩ i
    refine Fin.lastCases ?_ (fun a => ?_) i
    · simpa only [Fin.val_last,Fin.snoc_last,Set.mem_ofPred_eq] using hb
    · simpa only [Fin.val_castSucc,Fin.snoc_castSucc,Set.mem_ofPred_eq] using h a

private theorem wordCylinder_refExtension {n : ℕ} (w : Fin n → Fin 2) (b : Fin 2)
    (h : n%4 < 2) :
    pairingReferenceLaw (wordCylinder pairingReferenceTape (Fin.snoc w b)) =
      pairingReferenceLaw (wordCylinder pairingReferenceTape w)*(2 : ℝ≥0∞)⁻¹ := by
  rw [wordCylinder_snoc]
  let f (i : ℕ) := if h : i < n then w ⟨i,h⟩ else 0
  have he : {z | ∀ i < n, pairingReferenceTape z i = f i} =
      wordCylinder pairingReferenceTape w := by
    ext z
    constructor
    · intro h i
      simpa only [f,dite_eq_left i.isLt] using h i.val i.isLt
    · intro h i hi
      simpa only [f,dite_eq_left hi] using h ⟨i,hi⟩
  have H := pairingReference_nextFlag n h f b
  change pairingReferenceLaw
      ({z | ∀ t < n, pairingReferenceTape z t = f t} ∩
        {z | pairingReferenceTape z n = b}) =
      pairingReferenceLaw {z | ∀ t < n, pairingReferenceTape z t = f t} *
        (2 : ℝ≥0∞)⁻¹ at H
  rwa [he] at H

private theorem wordCylinder_extensionSum {n : ℕ} (w : Fin n → Fin 2) :
    (∑ b : Fin 2, pairingReferenceLaw (wordCylinder pairingReferenceTape (Fin.snoc w b))) =
      pairingReferenceLaw (wordCylinder pairingReferenceTape w) := by
  have he : (⋃ b : Fin 2, wordCylinder pairingReferenceTape (Fin.snoc w b)) =
      wordCylinder pairingReferenceTape w := by
    ext z
    simp only [wordCylinder_snoc,Set.mem_iUnion,Set.mem_inter_iff,Set.mem_ofPred_eq]
    exact ⟨fun ⟨_,h,_⟩ => h,fun h => ⟨_,h,rfl⟩⟩
  have hd : Pairwise (Disjoint on fun b : Fin 2 => wordCylinder pairingReferenceTape (Fin.snoc w b)) := by
    intro a b h
    change Disjoint (wordCylinder pairingReferenceTape (Fin.snoc w a))
      (wordCylinder pairingReferenceTape (Fin.snoc w b))
    rw [wordCylinder_snoc,wordCylinder_snoc]
    exact Set.disjoint_left.mpr (fun z h₁ h₂ => h (h₁.2.symm.trans h₂.2))
  have hm (b : Fin 2) : MeasurableSet (wordCylinder pairingReferenceTape (Fin.snoc w b)) := by
    let v : Fin (n+1) → Fin 2 := Fin.snoc w b
    have hv : wordCylinder pairingReferenceTape v =
        ⋂ i : Fin (n+1), {z | pairingReferenceTape z i.val = v i} := by
      ext z
      simp only [wordCylinder,Set.mem_ofPred_eq,Set.mem_iInter]
    change MeasurableSet (wordCylinder pairingReferenceTape v)
    rw [hv]
    exact MeasurableSet.iInter (fun i =>
      ((measurable_pi_apply i.val).comp pairingReferenceTape_measurable)
        (measurableSet_singleton (v i)))
  calc
    _ = ∑' b : Fin 2, pairingReferenceLaw
        (wordCylinder pairingReferenceTape (Fin.snoc w b)) := (tsum_fintype _).symm
    _ = pairingReferenceLaw (⋃ b : Fin 2,
        wordCylinder pairingReferenceTape (Fin.snoc w b)) := (measure_iUnion hd hm).symm
    _ = _ := congrArg pairingReferenceLaw he

private theorem reference_flag_row {q k n : ℕ} (G : AdaptiveMultiheadGambler (Fin 2) (Fin q) k)
    (w : Fin n → Fin 2) :
    (∑ b : Fin 2, pairingReferenceLaw (wordCylinder pairingReferenceTape (Fin.snoc w b)) *
        ENNReal.ofReal (flagFactor G (List.ofFn w) b)) =
        pairingReferenceLaw (wordCylinder pairingReferenceTape w) := by
  by_cases h : n%4 < 2
  · have he (b : Fin 2) : flagFactor G (List.ofFn w) b = G.factor (G.finiteBetState (List.ofFn w)) b := by
      simp [flagFactor,h]
    simp_rw [wordCylinder_refExtension w _ h,he,mul_assoc]
    rw [← Finset.mul_sum,← Finset.mul_sum,
      ← ENNReal.ofReal_sum_of_nonneg (fun b _ => G.factor_nonneg _ b)]
    simp only [G.sum_factor,Fintype.card_fin,Nat.cast_ofNat,ENNReal.ofReal_ofNat]
    rw [ENNReal.inv_mul_cancel (by norm_num) (by norm_num),mul_one]
  · simp_rw [flagFactor,List.length_ofFn,ite_eq_right h,ENNReal.ofReal_one,mul_one]
    exact wordCylinder_extensionSum w

/-- Reference expected normalized flag-only capital at each cutoff. -/
theorem pairingFlagCapital_reference_mean {q k : ℕ} (G : AdaptiveMultiheadGambler (Fin 2) (Fin q) k)
    (n : ℕ) :
    (∑ w : Fin n → Fin 2, pairingReferenceLaw (wordCylinder pairingReferenceTape w) *
        ENNReal.ofReal (pairingFlagCapital G (List.ofFn w))) = 1 := by
  have H := weightedReplayTree_mean
    (fun _ w => pairingReferenceLaw (wordCylinder pairingReferenceTape w))
    (flagFactor G) (flagFactor_nonneg G) (fun _ w => reference_flag_row G w) n
  have h0 : wordCylinder pairingReferenceTape (Fin.elim0 : Fin 0 → Fin 2) = Set.univ := by
    ext z
    simp [wordCylinder]
  rw [h0,measure_univ] at H
  exact H

private theorem actual_word_comparison {n : ℕ} (w : Fin n → Fin 2) :
    pairingReferenceLaw (wordCylinder pairedProductTape w) ≤
      (2 : ℝ≥0∞)*((n+1 : ℕ) : ℝ≥0∞)*pairingReferenceLaw (wordCylinder pairingReferenceTape w) := by
  let v (i : ℕ) := if h : i < n then w ⟨i,h⟩ else 0
  have hp (x : PairingReferenceSpace → ℕ → Fin 2) :
      {z | ∀ t < n, x z t = v t} = wordCylinder x w := by
    ext z
    constructor
    · intro h i
      simpa only [v,dite_eq_left i.isLt] using h i.val i.isLt
    · intro h t ht
      simpa only [v,dite_eq_left ht] using h ⟨t,ht⟩
  simpa only [hp] using pairedProduct_cylinder_le n v

/-- Exponential flag-only capital gains have summable probabilities
under the actual paired tape, for every positive rate. -/
theorem pairingFlagCapital_ae_subexponential {q k : ℕ} (G : AdaptiveMultiheadGambler (Fin 2) (Fin q) k)
    (c : ℝ) (hc : 0 < c) :
    ∀ᵐ z ∂pairingReferenceLaw, ∀ᶠ n : ℕ in atTop,
      pairingFlagCapital G (prefixList (pairedProductTape z) n) < Real.exp (c*(n : ℝ)) := by
  let E (n : ℕ) : Set PairingReferenceSpace :=
    {z | Real.exp (c*(n : ℝ)) ≤ pairingFlagCapital G (prefixList (pairedProductTape z) n)}
  have hbound (n : ℕ) : pairingReferenceLaw (E n) ≤
      ENNReal.ofReal (2*((n : ℝ)+1)*Real.exp (-c*(n : ℝ))) := by
    let T := Real.exp (c*(n : ℝ))
    let B := (Finset.univ : Finset (Fin n → Fin 2)).filter
      (fun w => T ≤ pairingFlagCapital G (List.ofFn w))
    let p : ℝ≥0∞ := 2*((n+1 : ℕ) : ℝ≥0∞)
    have hsub : E n ⊆ ⋃ w ∈ B, wordCylinder pairedProductTape w := by
      intro z hz
      let w : Fin n → Fin 2 := fun i => pairedProductTape z i.val
      exact Set.mem_iUnion.mpr ⟨w,Set.mem_iUnion.mpr ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_univ _,hz⟩,fun _ => rfl⟩⟩
    have hmass : (∑ w ∈ B, pairingReferenceLaw (wordCylinder pairingReferenceTape w)) *
        ENNReal.ofReal T ≤ 1 := by
      rw [Finset.sum_mul]
      calc
        _ ≤ ∑ w ∈ B, pairingReferenceLaw (wordCylinder pairingReferenceTape w) *
            ENNReal.ofReal (pairingFlagCapital G (List.ofFn w)) :=
          Finset.sum_le_sum (fun w hw => mul_le_mul_right (ENNReal.ofReal_le_ofReal (Finset.mem_filter.mp hw).2) _)
        _ ≤ _ := (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ B)
          (fun _ _ _ => zero_le)).trans_eq (pairingFlagCapital_reference_mean G n)
    have hT₀ : ENNReal.ofReal T ≠ 0 := by positivity
    have hT₁ : ENNReal.ofReal T ≠ ∞ := ENNReal.ofReal_ne_top
    have hm : (∑ w ∈ B, pairingReferenceLaw (wordCylinder pairingReferenceTape w)) ≤
        (ENNReal.ofReal T)⁻¹ := by
      have H := mul_le_mul_left hmass ((ENNReal.ofReal T)⁻¹)
      rwa [mul_assoc,ENNReal.mul_inv_cancel hT₀ hT₁,mul_one,one_mul] at H
    calc
      _ ≤ ∑ w ∈ B, pairingReferenceLaw (wordCylinder pairedProductTape w) :=
        (measure_mono hsub).trans (measure_biUnion_finset_le _ _)
      _ ≤ ∑ w ∈ B, p*pairingReferenceLaw (wordCylinder pairingReferenceTape w) :=
        Finset.sum_le_sum (fun w _ => actual_word_comparison w)
      _ ≤ p*(ENNReal.ofReal T)⁻¹ := by rw [← Finset.mul_sum]; exact mul_le_mul_right hm _
      _ = _ := by
        have hp : p = ENNReal.ofReal (2*((n : ℝ)+1)) := by
          rw [show (n : ℝ)+1 = ((n+1 : ℕ) : ℝ) by simp,
            ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_ofNat,ENNReal.ofReal_natCast]
        rw [hp]
        unfold T
        rw [← ENNReal.ofReal_inv_of_pos (Real.exp_pos _),
          ← ENNReal.ofReal_mul (by positivity),← Real.exp_neg,
          show -(c*(n : ℝ)) = -c*(n : ℝ) by ring]

  let r := Real.exp (-c)
  have hr : ‖r‖ < 1 := by
    rw [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),← Real.exp_zero]
    exact Real.exp_lt_exp.mpr (by linarith)
  have hs : Summable (fun n : ℕ => 2*((n : ℝ)+1)*Real.exp (-c*(n : ℝ))) := by
    have H := (summable_pow_mul_geometric_of_norm_lt_one 1 hr).add
      (summable_geometric_of_norm_lt_one hr)
    exact (H.mul_left 2).congr (fun n => by
      rw [show -c*(n : ℝ) = (n : ℝ)*(-c) by ring,Real.exp_nat_mul]
      dsimp [r]
      ring)
  have he : (∑' n, pairingReferenceLaw (E n)) ≠ ∞ :=
    ne_top_of_le_ne_top hs.tsum_ofReal_ne_top (tsum_le_tsum hbound)
  filter_upwards [ae_eventually_notMem (μ := pairingReferenceLaw) he] with z hz
  exact hz.mono (fun _ h => lt_of_not_ge h)

end
end Agafonov.Algthermo.Heads
