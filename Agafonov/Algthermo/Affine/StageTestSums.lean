module
public import Agafonov.Algthermo.Affine.AffineTestOrder
public import Agafonov.Algthermo.Affine.PhaseMesh
public import Agafonov.Algthermo.Affine.PullbackContexts
public import Agafonov.Algthermo.Affine.ResidualBlocks
@[expose] public section

/-!
# Conditional variance and affine moments on one stage

A long late block retains positive variance and a small adjacent drop.
The refined context determines lower factors and the phase mesh transfers
the estimate to every parameter cutoff (note 35, §§3.4.1–3.4.5).
-/

namespace Agafonov.Algthermo.Affine

section
open Agafonov.Algthermo Filter
open scoped Classical
noncomputable section

/-- Iterate a fixed list of affine pullbacks. -/
def pastPartitionChain (C : AffinePastPartition) (L : List PastForm)
    (A : ℕ) (hA : 0 < A) : ℕ → AffinePastPartition
  | 0 => C
  | j + 1 => (pastPartitionChain C L A hA j).refine L A hA

/-- The unnormalized conditional variance of an indicator. -/
def pastStageError {B : Type*} (P : ℕ → Prop) (z : ℕ → B)
    (C : AffinePastPartition) (N : ℕ) : ℝ := by
  classical
  exact empiricalFiberSquaredError (Finset.Icc 1 N) (fun t => if P t then 1 else 0)
    (C.observe z N)

private theorem sample_card (N : ℕ) : (Finset.Icc 1 N).card = N := by
  rw [Nat.card_Icc]
  omega

private theorem exists_cut_shift_bound (L : Finset (ℝ × ℝ)) :
    ∃ B : ℕ, ∀ q ∈ L, |q.2| ≤ (B : ℝ) := by
  classical
  induction L using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert p L hp ih =>
    obtain ⟨B, hB⟩ := ih
    obtain ⟨K, hK⟩ := exists_nat_gt |p.2|
    refine ⟨max B K, ?_⟩
    intro q hq
    rcases Finset.mem_insert.mp hq with rfl | hmem
    · exact hK.le.trans (by exact_mod_cast le_max_right B K)
    · exact (hB q hmem).trans (by exact_mod_cast le_max_left B K)

/-- Arbitrarily long exact samples attain at least three quarters of
a positive bound on the nominal upper limiting variance. -/
theorem frequently_exactPastStageError_ge {B : Type*} (P : ℕ → Prop)
    (z : ℕ → B) (C : AffinePastPartition) (κ : ℝ) (hκ : 0 < κ)
    (h : κ ≤ limsup (fun N =>
      empiricalFiberSquaredError (Finset.Icc 1 N) (fun t => if P t then 1 else 0)
        (C.nominal.observe z N) / (N : ℝ)) atTop) :
    ∃ᶠ N : ℕ in atTop, 3 * κ * (N : ℝ) / 4 ≤ pastStageError P z C N := by
  classical
  let v : ℕ → ℝ := fun t => if P t then 1 else 0
  let V : ℕ → ℝ := fun N =>
    empiricalFiberSquaredError (Finset.Icc 1 N) v (C.nominal.observe z N) / (N : ℝ)
  obtain ⟨B, hB⟩ := exists_cut_shift_bound C.pairs
  let cost := (insert 0 (insert 1 (nominalPhaseCuts C.pairs))).card * (2 * B + 1)
  have hV : (atTop : Filter ℕ).IsBoundedUnder (· ≥ ·) V :=
    Filter.isBoundedUnder_of ⟨0, fun N => div_nonneg
      (empiricalFiberSquaredError_nonneg _ _ _) (Nat.cast_nonneg _)⟩
  have hh : 7 * κ / 8 < limsup V atTop := lt_of_lt_of_le (by linarith) h
  have hf : ∃ᶠ N : ℕ in atTop, 7 * κ / 8 < V N :=
    frequently_lt_of_lt_limsup hV.isCobounded_flip hh
  obtain ⟨K, hK⟩ := exists_nat_gt ((cost : ℝ) / (κ / 8))
  refine (hf.and_eventually (eventually_ge_atTop (max 1 K))).mono ?_
  rintro N ⟨hVlarge, hN⟩
  have hp : 0 < (N : ℝ) := by
    exact_mod_cast (show 1 ≤ N from (le_max_left 1 K).trans hN)
  have hNK : (K : ℝ) ≤ N := by exact_mod_cast (le_max_right 1 K).trans hN
  have hcost := (div_lt_iff₀ (by positivity : 0 < κ / 8)).mp (hK.trans_le hNK)
  have hV' := (lt_div_iff₀ hp).mp hVlarge
  have hv (t : ℕ) (_ : t ∈ Finset.Icc 1 N) : 0 ≤ v t ∧ v t ≤ 1 := by
    unfold v
    split <;> norm_num
  have herror := exactPastVariance_error C.nominal C.pairs z v N B rfl hB hv
  change |pastStageError P z C N -
    empiricalFiberSquaredError (Finset.Icc 1 N) v (C.nominal.observe z N)| ≤ (cost : ℝ) at herror
  linarith [(abs_le.mp herror).1]

private theorem chain_step_error_le {B : Type*} (P : ℕ → Prop)
    (z : ℕ → B) (C : AffinePastPartition) (L : List PastForm)
    (A : ℕ) (hA : 0 < A) (N j : ℕ) :
    pastStageError P z (pastPartitionChain C L A hA (j + 1)) N ≤
      pastStageError P z (pastPartitionChain C L A hA j) N := by
  classical
  let D := pastPartitionChain C L A hA j
  obtain ⟨f, hf⟩ := exists_context_projection (Finset.Icc 1 N) (D.observe z N)
    ((D.refine L A hA).observe z N)
    (fun s _ t _ e => D.refine_observe_eq L A hA z N s t e)
  exact empiricalFiberSquaredError_refinement_le (Finset.Icc 1 N)
    (fun t => if P t then 1 else 0) (D.observe z N) ((D.refine L A hA).observe z N) f hf

/-- Beyond any prescribed cutoff there is a sample and an adjacent
context pair with large retained variance and a small drop. -/
theorem exists_pastStage_of_limsup {B : Type*} (P : ℕ → Prop)
    (z : ℕ → B) (C : AffinePastPartition) (L : List PastForm)
    (A : ℕ) (hA : 0 < A) (κ : ℝ) (hκ : 0 < κ)
    (h : ∀ D : PastContext, κ ≤ limsup (fun N =>
      empiricalFiberSquaredError (Finset.Icc 1 N) (fun t => if P t then 1 else 0)
        (D.observe z N) / (N : ℝ)) atTop)
    (m K : ℕ) (hm : 0 < m) :
    ∃ N ≥ K, ∃ j < m,
      3 * κ * (N : ℝ) / 4 ≤ pastStageError P z (pastPartitionChain C L A hA j) N ∧
      pastStageError P z (pastPartitionChain C L A hA j) N -
        pastStageError P z (pastPartitionChain C L A hA (j + 1)) N ≤
          (N : ℝ) / (4 * (m : ℝ)) := by
  classical
  let D := pastPartitionChain C L A hA
  obtain ⟨N, hN, hNK⟩ := ((frequently_exactPastStageError_ge P z (D m) κ hκ
    (h (D m).nominal)).and_eventually (eventually_ge_atTop K)).exists
  obtain ⟨j, hj, hdrop⟩ := exists_empiricalVariance_drop (Finset.Icc 1 N) P
    (fun j => (D j).observe z N) m hm
  let E (i : ℕ) := pastStageError P z (D i) N
  have hstep (i : ℕ) : E (i + 1) ≤ E i := chain_step_error_le P z C L A hA N i
  have hmono : Antitone E := antitone_nat_of_succ_le hstep
  refine ⟨N, hNK, j, hj, ?_, ?_⟩
  · exact hN.trans (hmono hj.le)
  · simpa only [D, pastStageError, sample_card] using hdrop

end

end

section
open Agafonov.Algthermo
open scoped Classical
noncomputable section

/-- The residual on the late block of an exact past sample. -/
def stageResidual {B : Type*} (P : ℕ → Prop) (z : ℕ → B)
    (C : AffinePastPartition) (κ : ℝ) (N t : ℕ) : ℝ := by
  classical
  let v : ℕ → ℝ := fun t => if P t then 1 else 0
  exact if t ∈ Finset.Icc 1 N ∧ κ * (N : ℝ) < (t : ℝ) then
    v t - empiricalFiberMean (Finset.Icc 1 N) v (C.observe z N) (C.observe z N t) else 0

/-- The stage residual is bounded by one at every physical address. -/
theorem stageResidual_abs_le {B : Type*} (P : ℕ → Prop) (z : ℕ → B)
    (C : AffinePastPartition) (κ : ℝ) (N t : ℕ) :
    |stageResidual P z C κ N t| ≤ 1 := by
  classical
  unfold stageResidual
  split
  · rename_i ht
    let v : ℕ → ℝ := fun u => if P u then 1 else 0
    have hv (u : ℕ) (_ : u ∈ Finset.Icc 1 N) : 0 ≤ v u ∧ v u ≤ 1 := by
      unfold v
      split <;> norm_num
    exact empiricalCentered_abs_le (Finset.Icc 1 N) v (C.observe z N) hv t ht.1
  · norm_num

/-- The late block contributes at least half of the variance bound. -/
theorem stageResidual_correlation {B : Type*} (P : ℕ → Prop) (z : ℕ → B)
    (C : AffinePastPartition) (κ : ℝ) (N : ℕ)
    (hcut : (κ, 0) ∈ C.pairs)
    (hκ : 0 ≤ κ)
    (hlarge : 3 * κ * (N : ℝ) / 4 ≤ pastStageError P z C N) :
    κ * (N : ℝ) / 2 ≤
      ∑ t ∈ Finset.Icc 1 N, stageResidual P z C κ N t * (if P t then 1 else 0) := by
  classical
  let I := Finset.Icc 1 N
  let c := C.observe z N
  let cut := κ * (N : ℝ)
  let early : ℕ × Finset ℝ × List (Option B) → Prop := fun x => cut ∉ x.2.1
  let : DecidablePred (fun t : ℕ => early (c t)) := fun _ => Classical.propDecidable _
  have hcut' : cut ∈ exactPhaseCuts C.pairs N := by
    unfold exactPhaseCuts
    exact Finset.mem_image.mpr ⟨(κ, 0), hcut, by simp [cut, mul_comm]⟩
  have early_iff (t : ℕ) : early (c t) ↔ (t : ℝ) ≤ cut := by
    simp only [early, c, AffinePastPartition.observe, exactPastObservation, cutTrace,
      Finset.mem_filter, hcut', true_and, not_lt]
  have hcard : I.card = N := by
    dsimp [I]
    rw [Nat.card_Icc]
    omega
  have hbound : ((I.filter (fun t => early (c t))).card : ℝ) ≤ κ * I.card := by
    have hsub : I.filter (fun t => early (c t)) ⊆ Finset.Icc 1 (Nat.floor cut) := by
      intro t ht
      obtain ⟨hI, hE⟩ := Finset.mem_filter.mp ht
      refine Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hI).1, ?_⟩
      exact Nat.le_floor ((early_iff t).mp hE)
    have hfloor : (Finset.Icc 1 (Nat.floor cut)).card = Nat.floor cut := by
      rw [Nat.card_Icc]
      omega
    rw [hcard]
    calc
      _ ≤ ((Finset.Icc 1 (Nat.floor cut)).card : ℝ) := by exact_mod_cast Finset.card_le_card hsub
      _ = (Nat.floor cut : ℝ) := by rw [hfloor]
      _ ≤ cut := Nat.floor_le (mul_nonneg hκ (Nat.cast_nonneg N))
  have hlarge' : 3 * κ * (I.card : ℝ) / 4 ≤ pastStageError P z C N := by
    rw [hcard]
    exact hlarge
  have H := block_residual_correlation I P c early κ hlarge' hbound
  rw [hcard] at H
  apply H.trans_eq
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro t ht
  have he := not_congr (early_iff t)
  rw [not_le] at he
  by_cases hh : κ * (N : ℝ) < (t : ℝ)
  · have hp := he.mpr hh
    simp only [ite_eq_left hp, stageResidual, ite_eq_left (And.intro ht hh), c, I]
  · have hp : ¬ ¬ early (c t) := fun h => hh (he.mp h)
    have hlate : ¬ (t ∈ Finset.Icc 1 N ∧ κ * (N : ℝ) < (t : ℝ)) := fun h => hh h.2
    simp only [ite_eq_right hp, stageResidual, ite_eq_right hlate, zero_mul]

/-- On the finite sample, an exact observation and the indicator value
specify the residual, including whether the address belongs to the late block. -/
theorem stageResidual_eq_of_observe {B : Type*} (P : ℕ → Prop) (z : ℕ → B)
    (C : AffinePastPartition) (κ : ℝ) (N s t : ℕ)
    (hcut : (κ, 0) ∈ C.pairs)
    (hs : s ∈ Finset.Icc 1 N) (ht : t ∈ Finset.Icc 1 N)
    (hP : P s ↔ P t) (h : C.observe z N s = C.observe z N t) :
    stageResidual P z C κ N s = stageResidual P z C κ N t := by
  classical
  have htrace := congrArg (fun x => x.2.1) h
  change cutTrace (exactPhaseCuts C.pairs N) s = cutTrace (exactPhaseCuts C.pairs N) t at htrace
  have hmem : κ * (N : ℝ) ∈ exactPhaseCuts C.pairs N := by
    unfold exactPhaseCuts
    exact Finset.mem_image.mpr ⟨(κ, 0), hcut, by simp [mul_comm]⟩
  have hearly := (cutTrace_eq_iff _ _ _).mp htrace _ hmem
  have hlate : κ * (N : ℝ) < (s : ℝ) ↔ κ * (N : ℝ) < (t : ℝ) := by
    simpa only [not_le] using not_congr hearly
  simp only [stageResidual, hs, ht, true_and, hlate, h, hP]

end

end

section
open Agafonov.Algthermo
noncomputable section

/-- The truncated weight is constant off a mesh-sized neighborhood of the cutoff. -/
theorem prefix_weight_agreement {D : Type*} {m N T : ℕ} (hm : 0 < m) (hN : 0 < N)
    (d : ℕ → D) (u : ℕ → ℝ)
    (hphase : ∀ s t, d s = d t → phaseCutAgreement (exactPhaseCuts (phaseMesh m) N) s t)
    (hu : ∀ s ∈ Finset.Icc 1 N, ∀ t ∈ Finset.Icc 1 N, d s = d t → u s = u t)
    {s t : ℕ} (hs : s ∈ Finset.Icc 1 N) (ht : t ∈ Finset.Icc 1 N)
    (hsT : (Nat.ceil ((N : ℝ) / (m : ℝ)) : ℝ) < |(s : ℝ) - (T : ℝ)|)
    (htT : (Nat.ceil ((N : ℝ) / (m : ℝ)) : ℝ) < |(t : ℝ) - (T : ℝ)|)
    (he : d s = d t) :
    (if s < T then u s else 0) = (if t < T then u t else 0) := by
  have hR : (N : ℝ) / (m : ℝ) ≤ (Nat.ceil ((N : ℝ) / (m : ℝ)) : ℝ) := Nat.le_ceil _
  have hnear (s t : ℕ) (hs : s ∈ Finset.Icc 1 N)
      (hsl : s < T) (htl : T ≤ t) (h : d s = d t) :
      |(s : ℝ) - (T : ℝ)| ≤ (Nat.ceil ((N : ℝ) / (m : ℝ)) : ℝ) := by
    have H := phaseMesh_distance hm hN (Finset.mem_Icc.mp hs).2 (hphase s t h)
    have hst : (s : ℝ) ≤ T := by exact_mod_cast hsl.le
    have htt : (T : ℝ) ≤ t := by exact_mod_cast htl
    rw [abs_of_nonpos (sub_nonpos.mpr hst)]
    linarith
  by_cases h₁ : s < T
  · have h₂ : t < T := lt_of_not_ge fun hh => (not_le_of_gt hsT) (hnear s t hs h₁ hh he)
    simpa only [ite_eq_left h₁, ite_eq_left h₂] using hu s hs t ht he
  · have h₂ : ¬t < T := fun hh => (not_le_of_gt htT) (hnear t s ht hh (le_of_not_gt h₁) he.symm)
    simp only [ite_eq_right h₁, ite_eq_right h₂]

/-- A bounded fine-fiber test on a prefix is controlled by the
width of a mesh cell and the adjacent variance drop. -/
theorem prefix_residual_test_bound {C D : Type*} {m N T : ℕ} (hm : 0 < m) (hN : 0 < N)
    (v : ℕ → ℝ) (c : ℕ → C) (d : ℕ → D) (u : ℕ → ℝ)
    (hcd : ∀ s ∈ Finset.Icc 1 N, ∀ t ∈ Finset.Icc 1 N, d s = d t → c s = c t)
    (hphase : ∀ s t, d s = d t → phaseCutAgreement (exactPhaseCuts (phaseMesh m) N) s t)
    (hu : ∀ s ∈ Finset.Icc 1 N, ∀ t ∈ Finset.Icc 1 N, d s = d t → u s = u t)
    (hv : ∀ t ∈ Finset.Icc 1 N, 0 ≤ v t ∧ v t ≤ 1)
    (hub : ∀ t ∈ Finset.Icc 1 N, |u t| ≤ 1) :
    |∑ t ∈ Finset.Icc 1 N, (v t - empiricalFiberMean (Finset.Icc 1 N) v c (c t)) *
      (if t < T then u t else 0)| ≤
      2 * ((2 * Nat.ceil ((N : ℝ) / (m : ℝ)) + 1 : ℕ) : ℝ) +
        Real.sqrt (((Finset.Icc 1 N).card : ℝ) *
          (empiricalFiberSquaredError (Finset.Icc 1 N) v c -
            empiricalFiberSquaredError (Finset.Icc 1 N) v d)) := by
  classical
  let I := Finset.Icc 1 N
  let R := Nat.ceil ((N : ℝ) / (m : ℝ))
  let E := I.filter fun (s : ℕ) => |(s : ℝ) - (T : ℝ)| ≤ (R : ℝ)
  let W := fun s => if s < T then u s else 0
  have hE : E ⊆ I := Finset.filter_subset _ _
  have hB : (E.card : ℝ) ≤ ((2 * R + 1 : ℕ) : ℝ) := by
    have hcard : E.card ≤ 2 * R + 1 := integerNeighborhood_card I (T : ℝ) R
    exact_mod_cast hcard
  have hW (t : ℕ) (ht : t ∈ I) : |W t| ≤ 1 := by
    unfold W
    split
    · exact hub t ht
    · norm_num
  have hfar (s : ℕ) (hs : s ∈ I) (hE : s ∉ E) :
      (R : ℝ) < |(s : ℝ) - (T : ℝ)| := by
    exact lt_of_not_ge fun h => hE (Finset.mem_filter.mpr ⟨hs, h⟩)
  have hconst (s : ℕ) (hs : s ∈ I) (hsE : s ∉ E)
      (t : ℕ) (ht : t ∈ I) (htE : t ∉ E) (h : d s = d t) : W s = W t :=
    prefix_weight_agreement hm hN d u hphase hu hs ht (hfar s hs hsE) (hfar t ht htE) h
  exact (block_residual_test_bound I E v c d W hcd hv hW hE hconst).trans
    (add_le_add (mul_le_mul_of_nonneg_left hB (by norm_num)) le_rfl)

end

end

section
open Agafonov.Algthermo
noncomputable section

/-- Unclipped affine cells inherit the congruence of their parameters. -/
theorem affineCell_modeq {a : AffineForm} {M s t : ℕ}
    (hs : (a.cell s : ℤ) = integerAddress a s)
    (ht : (a.cell t : ℤ) = integerAddress a t)
    (h : s ≡ t [MOD M]) :
    a.cell s ≡ a.cell t [MOD M] := by
  apply Int.natCast_modEq_iff.mp
  rw [hs, ht]
  exact ((Int.natCast_modEq_iff.mpr h).mul_left (a.slope : ℤ)).add_right a.offset

/-- Equal refined top observations force equal earlier residuals. -/
theorem lowerResidual_eq_of_refine {B : Type*}
    (z : ℕ → B) (P : B → Prop) (C : AffinePastPartition)
    (L : List PastForm) (A : ℕ) (hA : 0 < A) (κ : ℝ) (N : ℕ)
    (hcut : (κ, 0) ∈ C.pairs) {a b : AffineForm}
    (hb : b.slope < a.slope ∨ b.slope = a.slope ∧ b.offset < a.offset)
    (hL : lowerPastForm b a hb ∈ L)
    (hdiv : a.slope ∣ A) {s t : ℕ}
    (hsa : (a.cell s : ℤ) = integerAddress a s)
    (hta : (a.cell t : ℤ) = integerAddress a t)
    (hsb : (b.cell s : ℤ) = integerAddress b s)
    (htb : (b.cell t : ℤ) = integerAddress b t)
    (hbs : b.cell s < a.cell s) (hbt : b.cell t < a.cell t)
    (hsI : b.cell s ∈ Finset.Icc 1 N) (htI : b.cell t ∈ Finset.Icc 1 N)
    (hbefore : ∀ p ∈ C.forms,
      p.slope * (b.cell s : ℚ) + p.offset < (b.cell s : ℚ) ∧
      p.slope * (b.cell t : ℚ) + p.offset < (b.cell t : ℚ))
    (H : (C.refine L A hA).observe z N (a.cell s) =
      (C.refine L A hA).observe z N (a.cell t)) :
    stageResidual (P ∘ z) z C κ N (b.cell s) =
      stageResidual (P ∘ z) z C κ N (b.cell t) := by
  have hm : a.cell s ≡ a.cell t [MOD A * C.modulus] := congrArg Prod.fst H
  have hp := affine_parameter_modeq hsa hta
    (Nat.ModEq.of_dvd (mul_dvd_mul hdiv (dvd_refl C.modulus)) hm)
  have hc := affineCell_modeq hsb htb hp
  have eq (u : ℕ) (hu₁ : (a.cell u : ℤ) = integerAddress a u)
      (hu₂ : (b.cell u : ℤ) = integerAddress b u) :
      (lowerPastForm b a hb).slope * (a.cell u : ℚ) + (lowerPastForm b a hb).offset =
        (b.cell u : ℚ) := by
    unfold integerAddress at hu₁ hu₂
    have hu₁' : (a.cell u : ℚ) = (a.slope : ℚ) * (u : ℚ) + (a.offset : ℚ) := by
      exact_mod_cast hu₁
    have hu₂' : (b.cell u : ℚ) = (b.slope : ℚ) * (u : ℚ) + (b.offset : ℚ) := by
      exact_mod_cast hu₂
    have ha : (a.slope : ℚ) ≠ 0 := by exact_mod_cast a.positive.ne'
    rw [hu₁', hu₂']
    dsimp only [lowerPastForm]
    (field_simp [ha]; ring)
  obtain ⟨hobs, hz⟩ := C.refine_observe_pullback L A hA z N
    (a.cell s) (a.cell t) (b.cell s) (b.cell t) (lowerPastForm b a hb) hL
    (eq s hsa hsb) (eq t hta htb) hbs hbt hc hbefore H
  exact stageResidual_eq_of_observe (P ∘ z) z C κ N _ _ hcut hsI htI
    (by simp only [Function.comp_apply, hz]) hobs

end

end

section

open Agafonov.Algthermo
noncomputable section

/-- The residual stage's top-cell domain for one affine test. -/
def stageTopCell (a : AffineForm) (κ : ℝ) (N K t : ℕ) : Prop :=
  κ * (N : ℝ) < (t : ℝ) ∧ ∃ n ≥ K, a.cell n = t

/-- The earlier product as a function of the top physical cell. -/
def stageLowerWeight (a : AffineForm) (S : Finset AffineForm)
    (κ : ℝ) (N K : ℕ) (w : ℕ → ℝ) (t : ℕ) : ℝ := by
  classical
  exact if ht : stageTopCell a κ N K t then
    ∏ b ∈ S, w (b.cell (Classical.choose ht.2)) else 0

private theorem cell_modeq_tail {a : AffineForm} {K n : ℕ}
    (hK : ∀ n ≥ K, (a.cell n : ℤ) = integerAddress a n) (hn : K ≤ n) :
    a.cell K ≡ a.cell n [MOD a.slope] := by
  have H := affineCell_add_of_unclipped a K (n - K) (hK _ le_rfl) (hK _ (by omega))
  rw [Nat.add_sub_of_le hn] at H
  apply (Nat.modEq_iff_dvd' (by omega)).mpr
  exact ⟨n - K, by omega⟩

/-- Equal top residues and the exact lower phase boundary determine
eligibility on the sample. -/
theorem stageTopCell_agreement {a : AffineForm} {N K s t : ℕ} {κ : ℝ}
    (hK : ∀ n ≥ K, (a.cell n : ℤ) = integerAddress a n)
    (hstart : (a.cell K : ℝ) ≤ κ * (N : ℝ))
    (hphase : (s : ℝ) ≤ κ * (N : ℝ) ↔ (t : ℝ) ≤ κ * (N : ℝ))
    (hmod : s ≡ t [MOD a.slope]) :
    stageTopCell a κ N K s ↔ stageTopCell a κ N K t := by
  have transfer (x y : ℕ)
      (hxy : (x : ℝ) ≤ κ * (N : ℝ) ↔ (y : ℝ) ≤ κ * (N : ℝ))
      (hm : x ≡ y [MOD a.slope]) (h : stageTopCell a κ N K x) :
      stageTopCell a κ N K y := by
    obtain ⟨hx, n, hn, hnx⟩ := h
    have hy : κ * (N : ℝ) < (y : ℝ) :=
      lt_of_not_ge fun hy => hx.not_ge (hxy.mpr hy)
    have hxmod := cell_modeq_tail hK hn
    rw [hnx] at hxmod
    have hr := hxmod.trans hm
    have hge : a.cell K ≤ y := by exact_mod_cast hstart.trans hy.le
    exact ⟨hy, exists_affineCell_of_modeq hK hge hr⟩
  exact ⟨transfer s t hphase hmod, transfer t s hphase.symm hmod.symm⟩

/-- Finite-stage hypotheses for a test with one top cell and finitely
many lower cells. They are eventual affine inequalities, fixed before
choosing the horizon N. -/
structure StageTestGeometry (a : AffineForm) (S : Finset AffineForm)
    (C : AffinePastPartition) (L : List PastForm) (A K : ℕ) : Prop where
  unclippedTop : ∀ n ≥ K, (a.cell n : ℤ) = integerAddress a n
  slopeDivides : a.slope ∣ A
  lowerOrder : ∀ b ∈ S, b.slope < a.slope ∨ b.slope = a.slope ∧ b.offset < a.offset
  lowerPresent : ∀ b (hb : b ∈ S), lowerPastForm b a (lowerOrder b hb) ∈ L
  lowerLocation : ∀ b ∈ S, ∀ n ≥ K,
    (b.cell n : ℤ) = integerAddress b n ∧ 0 < b.cell n ∧ b.cell n < a.cell n
  lowerPast : ∀ b ∈ S, ∀ n ≥ K, ∀ p ∈ C.forms,
    p.slope * (b.cell n : ℚ) + p.offset < (b.cell n : ℚ)

/-- The current stage's lower product is constant on a refined
top-observation fiber. -/
theorem stageLowerWeight_agreement {B : Type*}
    (z : ℕ → B) (P : B → Prop) (C : AffinePastPartition)
    (L : List PastForm) (A : ℕ) (hA : 0 < A) (κ : ℝ)
    (a : AffineForm) (S : Finset AffineForm) (K N s t : ℕ)
    (G : StageTestGeometry a S C L A K)
    (hcut : (κ, 0) ∈ C.pairs)
    (hstart : (a.cell K : ℝ) ≤ κ * (N : ℝ))
    (hs : s ∈ Finset.Icc 1 N) (ht : t ∈ Finset.Icc 1 N)
    (H : (C.refine L A hA).observe z N s = (C.refine L A hA).observe z N t) :
    stageLowerWeight a S κ N K (stageResidual (P ∘ z) z C κ N) s =
      stageLowerWeight a S κ N K (stageResidual (P ∘ z) z C κ N) t := by
  classical
  have hc := C.refine_observe_eq L A hA z N s t H
  have hcut' : κ * (N : ℝ) ∈ exactPhaseCuts C.pairs N := by
    exact Finset.mem_image.mpr ⟨(κ, 0), hcut, by simp [mul_comm]⟩
  have hphase := (cutTrace_eq_iff _ _ _).mp (congrArg (fun x => x.2.1) hc) _ hcut'
  have hmod : s ≡ t [MOD a.slope] := Nat.ModEq.of_dvd
    (G.slopeDivides.trans (dvd_mul_right A C.modulus)) (congrArg Prod.fst H)
  have he := stageTopCell_agreement G.unclippedTop hstart hphase hmod
  by_cases h : stageTopCell a κ N K s
  · have h' := he.mp h
    simp only [stageLowerWeight, dite_eq_left h, dite_eq_left h']
    apply Finset.prod_congr rfl
    intro b hb
    let n := Classical.choose h.2
    let n' := Classical.choose h'.2
    obtain ⟨hn, hnEq⟩ := Classical.choose_spec h.2
    obtain ⟨hn', hnEq'⟩ := Classical.choose_spec h'.2
    obtain ⟨hbz, hb0, hba⟩ := G.lowerLocation b hb n hn
    obtain ⟨hbz', hb0', hba'⟩ := G.lowerLocation b hb n' hn'
    have hns : b.cell n ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr
      ⟨hb0, hba.le.trans (hnEq ▸ (Finset.mem_Icc.mp hs).2)⟩
    have hnt : b.cell n' ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr
      ⟨hb0', hba'.le.trans (hnEq' ▸ (Finset.mem_Icc.mp ht).2)⟩
    exact lowerResidual_eq_of_refine z P C L A hA κ N hcut (G.lowerOrder b hb)
      (G.lowerPresent b hb) G.slopeDivides (G.unclippedTop n hn) (G.unclippedTop n' hn')
      hbz hbz' hba hba' hns hnt
      (fun p hp => ⟨G.lowerPast b hb n hn p hp, G.lowerPast b hb n' hn' p hp⟩)
      (hnEq.symm ▸ hnEq'.symm ▸ H)
  · simp only [stageLowerWeight, dite_eq_right h, dite_eq_right (fun h' => h (he.mpr h'))]

end

end

section
open Agafonov.Algthermo
noncomputable section

/-- Clipping negative addresses preserves monotonicity. -/
theorem affineCell_monotone (a : AffineForm) : Monotone a.cell := by
  intro s t hst
  have h : (s : ℤ) ≤ (t : ℤ) := by exact_mod_cast hst
  have h' := add_le_add (mul_le_mul_of_nonneg_left h (Int.natCast_nonneg a.slope))
    (le_refl a.offset)
  unfold AffineForm.cell
  omega

/-- Sum the residual product over an arbitrary testing prefix by
transporting it to the top physical coordinate. -/
theorem stageTestSum_reindex {B : Type*} (z : ℕ → B) (P : B → Prop)
    (C : AffinePastPartition) (κ : ℝ) (a : AffineForm)
    (S : Finset AffineForm) (K N M : ℕ)
    (hK : ∀ n ≥ K, (a.cell n : ℤ) = integerAddress a n)
    (hstart : (a.cell K : ℝ) ≤ κ * (N : ℝ)) :
    (∑ n ∈ Finset.range M, stageResidual (P ∘ z) z C κ N (a.cell n) *
      ∏ b ∈ S, stageResidual (P ∘ z) z C κ N (b.cell n)) =
    ∑ t ∈ Finset.Icc 1 N,
      (if t < a.cell M then stageResidual (P ∘ z) z C κ N t *
        stageLowerWeight a S κ N K (stageResidual (P ∘ z) z C κ N) t else 0) := by
  classical
  let w := stageResidual (P ∘ z) z C κ N
  let V : ℕ → Prop := fun t => t ∈ Finset.Icc 1 N ∧ κ * (N : ℝ) < (t : ℝ)
  let I := (Finset.range M).filter (fun n => V (a.cell n))
  let J := (Finset.Icc 1 N).filter (fun t => t < a.cell M ∧ stageTopCell a κ N K t)
  have hmono := affineCell_strictMonoOn a hK
  have hk (n : ℕ) (hn : n ∈ I) : K ≤ n := by
    apply le_of_not_gt
    intro hlt
    have hab : (a.cell n : ℝ) ≤ a.cell K := by exact_mod_cast affineCell_monotone a hlt.le
    exact ((Finset.mem_filter.mp hn).2.2.not_ge (hab.trans hstart))
  have he₁ : (∑ n ∈ Finset.range M, w (a.cell n) * ∏ b ∈ S, w (b.cell n)) =
      ∑ n ∈ I, w (a.cell n) * ∏ b ∈ S, w (b.cell n) := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro n _
    by_cases h : V (a.cell n)
    · rw [ite_eq_left h]
    · rw [ite_eq_right h]
      change ¬ (a.cell n ∈ Finset.Icc 1 N ∧ κ * (N : ℝ) < (a.cell n : ℝ)) at h
      have hw : w (a.cell n) = 0 := by simp only [w, stageResidual, ite_eq_right h]
      rw [hw, zero_mul]
  have he₂ : (∑ t ∈ Finset.Icc 1 N,
        (if t < a.cell M then w t * stageLowerWeight a S κ N K w t else 0)) =
      ∑ t ∈ J, w t * stageLowerWeight a S κ N K w t := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro t _
    by_cases h : t < a.cell M
    · rw [ite_eq_left h]
      by_cases hh : stageTopCell a κ N K t
      · rw [ite_eq_left ⟨h, hh⟩]
      · simp [h, hh, stageLowerWeight]
    · simp [h]
  rw [he₁, he₂]
  refine Finset.sum_bij (fun n _ => a.cell n) ?_ ?_ ?_ ?_
  · intro n hn
    obtain ⟨hnM, hnV, hnκ⟩ := Finset.mem_filter.mp hn
    have hM := Finset.mem_range.mp hnM
    exact Finset.mem_filter.mpr
      ⟨hnV, hmono (hk n hn) ((hk n hn).trans hM.le) hM, hnκ, n, hk n hn, rfl⟩
  · intro n hn n' hn' hh
    exact hmono.injOn (hk n hn) (hk n' hn') hh
  · intro t ht
    obtain ⟨htI, htM, htκ, n, hn, hnt⟩ := Finset.mem_filter.mp ht
    have hnM : n < M := by
      apply lt_of_not_ge
      intro hMn
      exact htM.not_ge (hnt ▸ affineCell_monotone a hMn)
    refine ⟨n, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hnM, ?_⟩, hnt⟩
    exact hnt.symm ▸ ⟨htI, htκ⟩
  · intro n hn
    have htop : stageTopCell a κ N K (a.cell n) :=
      ⟨(Finset.mem_filter.mp hn).2.2, n, hk n hn, rfl⟩
    have hspec := Classical.choose_spec htop.2
    have he := hmono.injOn hspec.1 (hk n hn) hspec.2
    simp only [stageLowerWeight, dite_eq_left htop, he]

end

end

section
open Agafonov.Algthermo Filter
noncomputable section

/-- A finite affine test indexed by its top and lower coordinates. -/
structure OrderedAffineTest where
  top : AffineForm
  lower : Finset AffineForm
  precedes : ∀ b ∈ lower, b.slope < top.slope ∨ b.slope = top.slope ∧ b.offset < top.offset

/-- Choose the greatest coordinate of a nonempty test. -/
def orderAffineTest (S : Finset AffineForm) (hS : S.Nonempty) : OrderedAffineTest := by
  classical
  let a := Classical.choose (exists_top_affineForm S hS)
  have Ha := Classical.choose_spec (exists_top_affineForm S hS)
  exact ⟨a, S.erase a, fun b hb => Ha.2 b (Finset.mem_erase.mp hb).2 (Finset.mem_erase.mp hb).1⟩

/-- The lower reads of a test expressed in its top coordinate. -/
def OrderedAffineTest.pastForms (f : OrderedAffineTest) : List PastForm :=
  f.lower.attach.toList.map (fun b => lowerPastForm b.1 f.top (f.precedes b.1 b.2))

/-- Every lower coordinate supplies a read in the stage form list. -/
theorem OrderedAffineTest.lower_mem_pastForms (f : OrderedAffineTest) {b : AffineForm}
    (hb : b ∈ f.lower) : lowerPastForm b f.top (f.precedes b hb) ∈ f.pastForms := by
  classical
  exact List.mem_map.mpr ⟨⟨b, hb⟩, by simp, rfl⟩

/-- An affine address eventually exceeds any fixed cutoff. -/
theorem tendsto_affineCell (a : AffineForm) : Tendsto a.cell atTop atTop := by
  refine tendsto_atTop.2 fun K => ?_
  filter_upwards [eventually_cell_cast a, eventually_ge_atTop (K + a.offset.natAbs)]
    with n ha hn
  have hstep : (1 : ℤ) ≤ a.slope := by exact_mod_cast a.positive
  have hmul : (n : ℤ) ≤ (a.slope : ℤ) * (n : ℤ) := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hstep (Int.natCast_nonneg n)
  have hn' : (K : ℤ) + (a.offset.natAbs : ℤ) ≤ n := by exact_mod_cast hn
  have hmin : -(a.offset.natAbs : ℤ) ≤ a.offset := by omega
  unfold integerAddress at ha
  omega

/-- A fixed context admits a cutoff beyond which the lower addresses
are valid and exceed the preceding physical horizon. -/
theorem exists_stageTestGeometry (f : OrderedAffineTest) (C : AffinePastPartition)
    (L : List PastForm) (A U : ℕ) (hA : f.top.slope ∣ A)
    (hL : f.pastForms ⊆ L) :
    ∃ K, StageTestGeometry f.top f.lower C L A K ∧
      ∀ b ∈ f.lower, ∀ n ≥ K, U < b.cell n := by
  classical
  have hpast (b : AffineForm) :
      ∀ᶠ n in atTop, ∀ p ∈ C.forms,
        p.slope * (b.cell n : ℚ) + p.offset < (b.cell n : ℚ) := by
    simp only [← List.mem_toFinset]
    apply (eventually_all_finset _).mpr
    intro p _
    exact (tendsto_affineCell b).eventually (eventually_pastForm_below p)
  have hh : ∀ᶠ n in atTop, ∀ b ∈ f.lower,
      (b.cell n : ℤ) = integerAddress b n ∧ 0 < b.cell n ∧ b.cell n < f.top.cell n ∧
        U < b.cell n ∧
        ∀ p ∈ C.forms, p.slope * (b.cell n : ℚ) + p.offset < (b.cell n : ℚ) := by
    apply (eventually_all_finset _).mpr
    intro b hb
    filter_upwards [eventually_cell_cast b, eventually_cell_cast f.top,
      eventually_integerAddress_lt (f.precedes b hb),
      (tendsto_affineCell b).eventually (eventually_ge_atTop (U + 1)), hpast b]
      with n hbz haz hlt hU hp
    have hlt' : (b.cell n : ℤ) < f.top.cell n := by simpa only [hbz, haz] using hlt
    exact ⟨hbz, by omega, by exact_mod_cast hlt', by omega, hp⟩
  obtain ⟨K, hK⟩ := eventually_atTop.mp ((eventually_cell_cast f.top).and hh)
  refine ⟨K, ⟨fun n hn => (hK n hn).1, hA, f.precedes, ?_, ?_, ?_⟩, ?_⟩
  · exact fun b hb => hL (f.lower_mem_pastForms hb)
  · intro b hb n hn
    obtain ⟨h₁, h₂, h₃, _⟩ := (hK n hn).2 b hb
    exact ⟨h₁, h₂, h₃⟩
  · exact fun b hb n hn => ((hK n hn).2 b hb).2.2.2.2
  · exact fun b hb n hn => ((hK n hn).2 b hb).2.2.2.1

end

end

end Agafonov.Algthermo.Affine
