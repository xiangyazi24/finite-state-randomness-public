import Agafonov.MultiheadHierarchyCommon
import Agafonov.MultiheadHierarchyChaining
import Agafonov.MultiheadEventualAvoidance
import Agafonov.MultiheadPredimension
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Geometric summability and capital decay

The geometric estimates in items 4.2 and 5.2 of Huang, Li, Lutz, and
Lutz, *Multi-Head Finite-State Dimension*, Theorem 5.1.
-/

namespace Agafonov

open Filter Topology
open MultiheadHierarchyChaining

/-- A depth makes the inverse prime power smaller than any prescribed
positive rational threshold (Theorem 5.1, item 4.2). -/
theorem choose_depth (p : ℕ) (hp : 2 ≤ p) (eta : ℚ) (he : 0 < eta) :
    ∃ d : ℕ, ((p : ℝ)⁻¹) ^ (d + 1) < (eta : ℝ) / 2 := by
  have hpNat : 1 < p := by omega
  have hpReal : (1 : ℝ) < (p : ℝ) := by
    exact_mod_cast hpNat
  have hpPos : (0 : ℝ) < (p : ℝ) := by linarith
  let r : ℝ := (p : ℝ)⁻¹
  have hrPos : 0 < r := by
    dsimp [r]
    exact inv_pos.mpr hpPos
  have hrLt : r < 1 := by
    dsimp [r]
    exact (inv_lt_one₀ hpPos).mpr hpReal
  have hlim : Tendsto (fun m : ℕ => r ^ m) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hrPos.le hrLt
  have heta : (0 : ℝ) < (eta : ℝ) := by
    exact_mod_cast he
  have hsmall : ∀ᶠ m : ℕ in atTop, r ^ m < (eta : ℝ) / 2 :=
    hlim.eventually (gt_mem_nhds (div_pos heta (by norm_num)))
  obtain ⟨m, hm⟩ := Filter.eventually_atTop.mp hsmall
  refine ⟨m, ?_⟩
  change r ^ (m + 1) < (eta : ℝ) / 2
  exact hm (m + 1) (by omega)

/-- A nonnegative sequence dominated eventually by a geometric tail is
summable (Theorem 5.1, item 4.2). -/
theorem summable_of_geometric_bound
    (f : ℕ → ℝ) (g eta eps B : ℝ) (n0 : ℕ)
    (hg : g < 1) (he : 0 < eta) (heps : eps < eta / 2)
    (hB : 0 ≤ B) (L : ℕ → ℕ)
    (hL : ∀ n, n0 ≤ n → (1 - g) * (n : ℝ) ≤ (L n : ℝ))
    (hf : ∀ n, 0 ≤ f n)
    (hbound : ∀ n, n0 ≤ n →
      f n ≤ B * (2 : ℝ) ^ (1 - (eta - eps) * (L n : ℝ))) :
    Summable f := by
  have ha : 0 < eta - eps := by linarith
  have hgap : 0 < 1 - g := by linarith
  let c : ℝ := (eta - eps) * (1 - g)
  have hc : 0 < c := by
    dsimp [c]
    exact mul_pos ha hgap
  let r : ℝ := (2 : ℝ) ^ (-c)
  have hrPos : 0 < r := by
    dsimp [r]
    exact Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) _
  have hrLt : r < 1 := by
    dsimp [r]
    exact Real.rpow_lt_one_of_one_lt_of_neg
      (by norm_num : (1 : ℝ) < 2) (by linarith [hc])
  have hrpow (m : ℕ) :
      r ^ m = (2 : ℝ) ^ (-c * (m : ℝ)) := by
    dsimp [r]
    rw [← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2) (-c) m]
  have hpow (m : ℕ) :
      (2 : ℝ) ^ (1 - c * (m : ℝ)) = 2 * r ^ m := by
    calc
      (2 : ℝ) ^ (1 - c * (m : ℝ)) =
          (2 : ℝ) ^ (1 + (-c * (m : ℝ))) := by
            congr 1
            ring
      _ = (2 : ℝ) ^ (1 : ℝ) * (2 : ℝ) ^ (-c * (m : ℝ)) :=
        Real.rpow_add (by norm_num : (0 : ℝ) < 2) 1 (-c * (m : ℝ))
      _ = 2 * r ^ m := by
        rw [Real.rpow_one, ← hrpow m]
  have hgeomBase : Summable (fun n : ℕ => r ^ n) :=
    summable_geometric_of_lt_one hrPos.le hrLt
  have hgeom : Summable (fun n : ℕ => (2 * B) * r ^ (n + n0)) := by
    exact (summable_nat_add_iff n0).2 (hgeomBase.mul_left (2 * B))
  have htailBound (n : ℕ) :
      f (n + n0) ≤ (2 * B) * r ^ (n + n0) := by
    have hscale :
        (eta - eps) * (1 - g) * ((n + n0 : ℕ) : ℝ) ≤
          (eta - eps) * (L (n + n0) : ℝ) := by
      calc
        (eta - eps) * (1 - g) * ((n + n0 : ℕ) : ℝ) =
            (eta - eps) * ((1 - g) * ((n + n0 : ℕ) : ℝ)) := by
              ring
        _ ≤ (eta - eps) * (L (n + n0) : ℝ) :=
          mul_le_mul_of_nonneg_left (hL (n + n0) (by omega)) ha.le
    have hexp :
        1 - (eta - eps) * (L (n + n0) : ℝ) ≤
          1 - c * ((n + n0 : ℕ) : ℝ) := by
      dsimp [c]
      linarith [hscale]
    have hpowle :
        (2 : ℝ) ^ (1 - (eta - eps) * (L (n + n0) : ℝ)) ≤
          (2 : ℝ) ^ (1 - c * ((n + n0 : ℕ) : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le
        (by norm_num : (1 : ℝ) ≤ 2) hexp
    calc
      f (n + n0) ≤
          B * (2 : ℝ) ^ (1 - (eta - eps) * (L (n + n0) : ℝ)) :=
        hbound (n + n0) (by omega)
      _ ≤ B * (2 : ℝ) ^ (1 - c * ((n + n0 : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_left hpowle hB
      _ = (2 * B) * r ^ (n + n0) := by
        rw [hpow (n + n0)]
        ring
  have htail : Summable (fun n : ℕ => f (n + n0)) :=
    Summable.of_nonneg_of_le
      (fun n => hf (n + n0))
      (fun n => htailBound n)
      hgeom
  exact (summable_nat_add_iff n0).mp htail

/-- The forbidden-prefix fraction version of the geometric summability
estimate (Theorem 5.1, item 4.2). -/
theorem summable_bad_of_geometric
    (N : ℕ → ℕ) (Bad : (n : ℕ) → Finset (Fin (N n) → Bool))
    (g eta eps B : ℝ) (n0 : ℕ) (hg : g < 1)
    (he : 0 < eta) (heps : eps < eta / 2) (hB : 0 ≤ B)
    (L : ℕ → ℕ)
    (hL : ∀ n, n0 ≤ n → (1 - g) * (n : ℝ) ≤ (L n : ℝ))
    (hbad : ∀ n, n0 ≤ n →
      MultiheadEventualAvoidance.fraction (N n) (Bad n) ≤
        B * (2 : ℝ) ^ (1 - (eta - eps) * (L n : ℝ))) :
    Summable (fun n =>
      MultiheadEventualAvoidance.fraction (N n) (Bad n)) := by
  apply summable_of_geometric_bound
    (f := fun n => MultiheadEventualAvoidance.fraction (N n) (Bad n))
    g eta eps B n0 hg he heps hB L hL
  · intro n
    unfold MultiheadEventualAvoidance.fraction
    exact div_nonneg (Nat.cast_nonneg _) (pow_nonneg (by norm_num) _)
  · exact hbad

/-- A capital recurrence with a positive entropy margin rules out both
success notions on the fixed stream (Theorem 5.1, item 5.2). -/
theorem noSuccess_of_capitalRec
    {t q k : ℕ} (G : MultiheadGambler (Fin 2) (Fin t) (Fin q) k)
    (Y : ℕ → Fin 2) (s gamma eta : ℝ) (n0 : ℕ)
    (hg0 : 0 ≤ gamma) (hg1 : gamma < 1)
    (hs : s < 1) (he : 0 < eta) (he' : eta < 1 - s)
    (hrec : CapitalRec gamma eta n0
      (fun N => G.finiteCapital 1 (prefixList Y N))) :
    ¬ Multihead.Success (G.gale 1 s) Y ∧
      ¬ Multihead.StrongSuccess (G.gale 1 s) Y := by
  let D : ℕ → ℝ := fun N => G.finiteCapital 1 (prefixList Y N)
  have hD : ∀ N, 0 ≤ D N := by
    intro N
    exact G.finiteCapital_nonneg 1 (by norm_num) (prefixList Y N)
  have hrec' : ∀ n, n0 ≤ n →
      D (n + 1) ≤ D (⌊gamma * (n : ℝ)⌋₊ + 1) *
        (2 : ℝ) ^ (eta * ((n : ℝ) - (⌊gamma * (n : ℝ)⌋₊ : ℝ))) := by
    intro n hn
    change
      G.finiteCapital 1 (prefixList Y (n + 1)) ≤
        G.finiteCapital 1 (prefixList Y (⌊gamma * (n : ℝ)⌋₊ + 1)) *
          (2 : ℝ) ^ (eta * ((n : ℝ) - (⌊gamma * (n : ℝ)⌋₊ : ℝ)))
    exact hrec n hn
  have hpart :=
    backwardPartitionBound_nonneg gamma eta n0 D hD hg0 hg1 hrec'
  have hlog : Real.logb (2 : ℝ) (2 : ℝ) = 1 :=
    Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)
  have hEta :
      eta < (1 - s) * Real.logb (2 : ℝ) (2 : ℝ) := by
    rw [hlog, mul_one]
    exact he'
  have hzero' :=
    rescaledCapitalTendsToZero 2 (by decide) s eta
      (backwardPartitionConstant D eta n0)
      hs he hEta hpart.1 D hD hpart.2
  have hvaluesCard :
      (fun N : ℕ => G.gale 1 s (prefixList Y N)) =
        (fun N : ℕ =>
          (Fintype.card (Fin 2) : ℝ) ^ ((s - 1) * (N : ℝ)) * D N) := by
    funext N
    change
      (Fintype.card (Fin 2) : ℝ) ^
          ((s - 1) * ((prefixList Y N).length : ℝ)) *
        G.finiteCapital 1 (prefixList Y N) =
      (Fintype.card (Fin 2) : ℝ) ^ ((s - 1) * (N : ℝ)) *
        G.finiteCapital 1 (prefixList Y N)
    rw [prefix_length]
  have hvalues : (fun N : ℕ => G.gale 1 s (prefixList Y N)) =
      (fun N : ℕ => (2 : ℝ) ^ ((s - 1) * (N : ℝ)) * D N) := by
    rw [Fintype.card_fin] at hvaluesCard
    exact hvaluesCard
  have hzero :
      Tendsto (fun N : ℕ => G.gale 1 s (prefixList Y N)) atTop (𝓝 0) := by
    rw [hvalues]
    exact hzero'
  exact tendstoZero_noSuccess (G.gale 1 s) Y hzero

/-- If every gambler at every positive rational margin has a recurrence
on some member of a set, the set has predimensions at least one
(Theorems 5.1 and 6.1). -/
theorem lower_dimensions_of_set_recurrences
    (h : ℕ) (hh : 1 ≤ h) (X : Set (ℕ → Fin 2))
    (H : ∀ (t q : ℕ)
      (G : MultiheadGambler (Fin 2) (Fin t) (Fin q) (h - 1))
      (eta : ℚ), 0 < eta →
        ∃ Y ∈ X, ∃ (gamma : ℝ) (n0 : ℕ),
          0 ≤ gamma ∧ gamma < 1 ∧
            CapitalRec gamma (eta : ℝ) n0
              (fun N => G.finiteCapital 1 (prefixList Y N))) :
    Multihead.successParameters h X ⊆ Set.Ici 1 ∧
      1 ≤ Multihead.dimH h X ∧
      1 ≤ Multihead.DimH h X := by
  have hparameter :
      Multihead.successParameters h X ⊆ Set.Ici (1 : ℝ) := by
    intro s hs
    change 1 ≤ s
    by_contra hnot
    have hslt : s < 1 := lt_of_not_ge hnot
    rcases hs with ⟨_, _, t, q, _ht, _hq, G, c0, hc0, hsucc⟩
    obtain ⟨eta, hEta0, hEta1⟩ :=
      exists_rat_btwn (show (0 : ℝ) < 1 - s by linarith)
    have hEtaQ : 0 < eta := by
      exact_mod_cast hEta0
    obtain ⟨Y, hYX, gamma, n0, hg0, hg1, hrec⟩ := H t q G eta hEtaQ
    have hno :=
      noSuccess_of_capitalRec G Y s gamma (eta : ℝ) n0
        hg0 hg1 hslt hEta0 hEta1 hrec
    have hsuccY : Multihead.Success (G.gale c0 s) Y :=
      hsucc Y hYX
    by_cases hcpos : 0 < c0
    · have hsuccScaled := hsuccY
      rw [← mul_one c0] at hsuccScaled
      have hscaled : Multihead.Success (G.gale 1 s) Y :=
        (Multihead.success_initial_scale_iff G c0 1 s hcpos Y).mp hsuccScaled
      exact (hno.1 hscaled).elim
    · have hc0zero : c0 = 0 :=
        le_antisymm (le_of_not_gt hcpos) hc0
      have hsuccZero : Multihead.Success (G.gale 0 s) Y := by
        rw [← hc0zero]
        exact hsuccY
      exact (Multihead.zeroCapital_not_success G s Y) hsuccZero
  have hstrongParameter :
      Multihead.strongSuccessParameters h X ⊆
        Set.Ici (1 : ℝ) := by
    intro s hs
    exact hparameter
      ((Multihead.strongParameters_subset X) hs)
  have hdim : 1 ≤ Multihead.dimH h X := by
    refine le_csInf
      (Multihead.parameters_nonempty (b := 2) (h := h) (by decide) (by omega)
        X) ?_
    intro s hs
    exact hparameter hs
  have hDim : 1 ≤ Multihead.DimH h X := by
    refine le_csInf
      (Multihead.strongParameters_nonempty (b := 2) (h := h) (by decide) (by omega)
        X) ?_
    intro s hs
    exact hstrongParameter hs
  exact ⟨hparameter, hdim, hDim⟩

/-- A recurrence at every positive rational margin forces both
singleton predimensions to be at least one (Theorem 5.1, item 5.3). -/
theorem lower_dimensions_of_recurrences
    (h : ℕ) (hh : 1 ≤ h) (Y : ℕ → Fin 2)
    (H : ∀ (t q : ℕ)
      (G : MultiheadGambler (Fin 2) (Fin t) (Fin q) (h - 1))
      (eta : ℚ), 0 < eta →
        ∃ (gamma : ℝ) (n0 : ℕ),
          0 ≤ gamma ∧ gamma < 1 ∧
            CapitalRec gamma (eta : ℝ) n0
              (fun N => G.finiteCapital 1 (prefixList Y N))) :
    Multihead.successParameters h ({Y} : Set (ℕ → Fin 2)) ⊆ Set.Ici 1 ∧
      1 ≤ Multihead.dimH h ({Y} : Set (ℕ → Fin 2)) ∧
      1 ≤ Multihead.DimH h ({Y} : Set (ℕ → Fin 2)) :=
  lower_dimensions_of_set_recurrences h hh {Y}
    (fun t q G eta heta => ⟨Y, Set.mem_singleton Y, H t q G eta heta⟩)

#print axioms Agafonov.choose_depth
#print axioms Agafonov.summable_of_geometric_bound
#print axioms Agafonov.summable_bad_of_geometric
#print axioms Agafonov.noSuccess_of_capitalRec
#print axioms Agafonov.lower_dimensions_of_set_recurrences
#print axioms Agafonov.lower_dimensions_of_recurrences
