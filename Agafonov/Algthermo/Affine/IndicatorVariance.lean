module
public import Agafonov.Algthermo.Affine.IndicatorEntropy
public import Agafonov.Algthermo.Affine.ResidualBlocks
public import Agafonov.Algthermo.BinaryContextVariance
@[expose] public section

/-!
# From finite-alphabet entropy to indicator variance

Refine the contexts for all symbol indicators at once. Positive
entropy then forces a positive variance floor for at least one
symbol (note 35, Theorem D).
-/

namespace Agafonov.Algthermo.Affine
open Agafonov.Algthermo Filter
noncomputable section

private theorem conditional_upperLimit_nonnegative {A C : Type*} (z : ℕ → A)
    (c : ℕ → ℕ → C) :
    0 ≤ limsup (fun N => conditionalBits z (c N) N) atTop := by
  let f := fun N => conditionalBits z (c N) N
  change 0 ≤ limsup f atTop
  by_cases hb : (atTop : Filter ℕ).IsBoundedUnder (· ≤ ·) f
  · exact le_limsup_of_frequently_le
      (Eventually.of_forall fun N => conditionalBits_nonnegative z (c N) N).frequently hb
  · have he : {a : ℝ | ∀ᶠ N in atTop, f N ≤ a} = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro a ha
      exact hb ⟨a, ha⟩
    rw [limsup_eq, he, Real.sInf_empty]

/-- Affine past entropy is nonnegative for the full context infimum. -/
theorem pastEntropy_nonnegative {A : Type*} (z : ℕ → A) : 0 ≤ pastEntropy z := by
  let : Nonempty PastContext := ⟨⟨[], 1, by decide, ∅, by simp⟩⟩
  exact le_ciInf (fun C => conditional_upperLimit_nonnegative z (C.observe z))

private theorem pastEntropy_le_context {A : Type*} (z : ℕ → A) (C : PastContext) :
    pastEntropy z ≤ limsup (fun N => conditionalBits z (C.observe z N) N) atTop := by
  unfold pastEntropy
  apply ciInf_le
  refine ⟨0, ?_⟩
  rintro _ ⟨D, rfl⟩
  exact conditional_upperLimit_nonnegative z (D.observe z)

/-- Empirical variance of one symbol relative to the full mask's past. -/
def pastIndicatorVariance {k : ℕ} (z : ℕ → Fin k) (a : Fin k)
    (C : PastContext) (N : ℕ) : ℝ :=
  empiricalFiberSquaredError (Finset.Icc 1 N)
    (fun t => @ite ℝ (z t = a) (Classical.propDecidable _) 1 0)
    (C.observe z N) / (N : ℝ)

private theorem pastIndicatorVariance_le {k : ℕ} (z : ℕ → Fin k) (a : Fin k)
    (C : PastContext) (N : ℕ) : pastIndicatorVariance z a C N ≤ 1 / 4 := by
  by_cases hN : N = 0
  · subst N
    norm_num [pastIndicatorVariance]
  · have H := empiricalFiberSquaredError_binary_le (Finset.Icc 1 N)
      (fun t => z t = a) (C.observe z N)
    have hh : (Finset.Icc 1 N).card = N := by rw [Nat.card_Icc]; omega
    rw [hh] at H
    exact (div_le_iff₀ (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN))).mpr
      (by simpa only [div_eq_mul_inv, one_mul, mul_comm] using H)

private theorem pastIndicatorVariance_refine {k : ℕ} (z : ℕ → Fin k)
    (a : Fin k) {C D : PastContext} (hCD : D.Refines C) (N : ℕ) :
    pastIndicatorVariance z a D N ≤ pastIndicatorVariance z a C N := by
  unfold pastIndicatorVariance
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact empiricalFiberSquaredError_refinement_le (Finset.Icc 1 N)
    (fun t => @ite ℝ (z t = a) (Classical.propDecidable _) 1 0) (C.observe z N) (D.observe z N)
    (C.projectObservation D) (fun t _ =>
      pastObservationProjection C D hCD.1 hCD.2.1 hCD.2.2 z N t)

/-- Positive finite-alphabet past entropy forces one symbol's
conditional variance limsup to stay positive under every context. -/
theorem exists_indicatorVariance_floor {k : ℕ} (z : ℕ → Fin k)
    (hη : 0 < pastEntropy z) :
    ∃ a : Fin k, ∃ κ > 0, PastVarianceLowerBound z (fun x => x = a) κ := by
  classical
  let η := pastEntropy z
  have hk : (0 : ℝ) < k := by exact_mod_cast Nat.zero_lt_of_lt (z 0).isLt
  let ρ := η / (2 * (k : ℝ))
  let κ := (ρ / 2) ^ 2
  have hρ : 0 < ρ := div_pos hη (by positivity)
  have hκ : 0 < κ := pow_pos (by positivity) _
  by_contra hn
  have exists_bad (a : Fin k) : ∃ C, limsup (pastIndicatorVariance z a C) atTop < κ := by
    by_contra! h
    exact hn ⟨a, κ, hκ, h⟩
  choose C hC using exists_bad
  obtain ⟨D, hD⟩ := exists_pastContext_refining_list (List.ofFn C)
  have hRef (a : Fin k) : D.Refines (C a) := hD _ (List.mem_ofFn.mpr ⟨a, rfl⟩)
  let zₐ (a : Fin k) (t : ℕ) : Bool := decide (z t = a)
  have hval (a : Fin k) : binaryMaskValue (zₐ a) =
      (fun t => @ite ℝ (z t = a) (Classical.propDecidable _) 1 0) := by
    funext t
    by_cases ht : z t = a <;> simp [binaryMaskValue, zₐ, ht]
  have hterm (a : Fin k) : ∀ᶠ N in atTop, conditionalBits (zₐ a) (D.observe z N) N ≤ ρ := by
    have hbdd : (atTop : Filter ℕ).IsBoundedUnder (· ≤ ·) (pastIndicatorVariance z a (C a)) :=
      Filter.isBoundedUnder_of ⟨1/4, pastIndicatorVariance_le z a (C a)⟩
    filter_upwards [eventually_lt_of_limsup_lt (hC a) hbdd] with N hN
    let H := conditionalBits (zₐ a) (D.observe z N) N
    have hV := (pastIndicatorVariance_refine z a (hRef a) N).trans_lt hN
    have hH : H ^ 2 ≤ 4 * pastIndicatorVariance z a D N := by
      simpa only [H, pastIndicatorVariance, hval] using
        conditionalBits_sq_le_binaryVariance (zₐ a) (D.observe z N) N
    have hsq : H^2 < ρ^2 := by dsimp only [κ] at hV; nlinarith
    exact le_of_not_gt (fun hl =>
      (not_le_of_gt hsq) ((sq_le_sq₀ hρ.le (hρ.le.trans hl.le)).mpr hl.le))
  have hsum : ∀ᶠ N in atTop, conditionalBits z (D.observe z N) N ≤ η / 2 := by
    filter_upwards [(eventually_all_finset (Finset.univ : Finset (Fin k))).mpr
      (fun a _ => hterm a)] with N hN
    calc
      _ ≤ ∑ a, conditionalBits (zₐ a) (D.observe z N) N :=
        conditionalBits_le_sum_indicators z (D.observe z N) N
      _ ≤ ∑ _a : Fin k, ρ := Finset.sum_le_sum hN
      _ = η / 2 := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ρ]
        field_simp [hk.ne']
  have hlower : (atTop : Filter ℕ).IsBoundedUnder (· ≥ ·)
      (fun N => conditionalBits z (D.observe z N) N) :=
    Filter.isBoundedUnder_of ⟨0, fun N => conditionalBits_nonnegative z (D.observe z N) N⟩
  have hh := (pastEntropy_le_context z D).trans (limsup_le_of_le hlower.isCobounded_flip hsum)
  exact (not_le_of_gt (show η / 2 < η by linarith)) hh

end

end Agafonov.Algthermo.Affine
