module
public import Agafonov.AlgthermoLeaves.VisibleOptimalityStageRate
@[expose] public section

/-!
# Ordinary success of the visible macro gambler

For Theorem 7.9 of *Pushdown dimension is at least half of finite-state dimension*,
a stage-end log-loss rate strictly below the target exponent yields
ordinary success along those stage endpoints.
-/

namespace Agafonov.Algthermo.Storage

open Filter Topology
open scoped Topology

/-- A stage-end cost rate strictly below s gives ordinary success. -/
theorem visibleMacroGambler_succeeds_of_stageRate
    (ε : ℚ) (hε : 0 < ε) (hε' : ε < 1)
    (G : PushdownGambler)
    (hpos : ∀ j : ℕ,
      0 < G.wordMass
        (prefixList visibleWitnessTape (visibleHorizon j)))
    (hcost :
      Tendsto
        (fun j : ℕ =>
          logBits
            (1 / G.wordMass
              (prefixList visibleWitnessTape (visibleHorizon j))) /
            (visibleHorizon j : ℝ))
        atTop (𝓝 (visibleMacroRate ε)))
    (s : ℝ) (hs : visibleMacroRate ε < s) :
    succeeds false G.wordMass s visibleWitnessTape := by
  have hε_domain : 0 < ε ∧ ε < 1 := ⟨hε, hε'⟩
  refine hε_domain.elim (fun _ _ => ?_)
  change Multihead.Success (gale G.wordMass s) visibleWitnessTape
  let u : ℝ := (visibleMacroRate ε + s) / 2
  have hru : visibleMacroRate ε < u := by
    dsimp [u]
    linarith
  have hus : u < s := by
    dsimp [u]
    linarith
  have hH : Tendsto
      (fun j : ℕ => (visibleHorizon j : ℝ)) atTop atTop := by
    exact (tendsto_natCast_atTop_atTop (R := ℝ)).comp
      visibleHorizon_tendsto
  have hHpos : ∀ᶠ j : ℕ in atTop,
      0 < (visibleHorizon j : ℝ) :=
    hH.eventually (eventually_gt_atTop 0)
  have hcostEvent : ∀ᶠ j : ℕ in atTop,
      logBits
        (1 / G.wordMass
          (prefixList visibleWitnessTape (visibleHorizon j))) /
        (visibleHorizon j : ℝ) < u :=
    hcost.eventually (eventually_lt_nhds hru)
  have hcostBound : ∀ᶠ j : ℕ in atTop,
      logBits
        (1 / G.wordMass
          (prefixList visibleWitnessTape (visibleHorizon j))) <
        u * (visibleHorizon j : ℝ) := by
    filter_upwards [hcostEvent, hHpos] with j hc hHj
    exact (div_lt_iff₀ hHj).mp hc
  have hlin : Tendsto
      (fun j : ℕ =>
        ((s - u) * (visibleHorizon j : ℝ)) * Real.log 2)
      atTop atTop := by
    have hscaled :=
      hH.const_mul_atTop (sub_pos.mpr hus)
    exact hscaled.atTop_mul_const
      (Real.log_pos (by norm_num : (1 : ℝ) < 2))
  have hpow : Tendsto
      (fun j : ℕ =>
        Real.exp (((s - u) * (visibleHorizon j : ℝ)) * Real.log 2))
      atTop atTop :=
    Real.tendsto_exp_atTop.comp hlin
  have hstageLower (j : ℕ)
      (hc :
        logBits
          (1 / G.wordMass
            (prefixList visibleWitnessTape (visibleHorizon j))) <
          u * (visibleHorizon j : ℝ)) :
      Real.exp (((s - u) * (visibleHorizon j : ℝ)) * Real.log 2) ≤
        gale G.wordMass s
          (prefixList visibleWitnessTape (visibleHorizon j)) := by
    let μ : ℝ :=
      G.wordMass (prefixList visibleWitnessTape (visibleHorizon j))
    let p : ℝ := (2 : ℝ) ^ (u * (visibleHorizon j : ℝ))
    let a : ℝ := (2 : ℝ) ^ (s * (visibleHorizon j : ℝ))
    have hμpos : 0 < μ := by
      dsimp [μ]
      exact hpos j
    have hcost' :
        Real.log (1 / μ) / Real.log 2 <
          u * (visibleHorizon j : ℝ) := by
      simpa [μ, logBits] using hc
    have hlog :
        Real.log (1 / μ) <
          (u * (visibleHorizon j : ℝ)) * Real.log 2 :=
      (div_lt_iff₀
        (Real.log_pos (by norm_num : (1 : ℝ) < 2))).mp hcost'
    have hdiv : 1 / μ ≤ p := by
      apply le_of_lt
      calc
        1 / μ =
            Real.exp (Real.log (1 / μ)) := by
          rw [Real.exp_log (div_pos (by norm_num : (0 : ℝ) < 1) hμpos)]
        _ <
            Real.exp
              ((u * (visibleHorizon j : ℝ)) * Real.log 2) :=
          Real.exp_lt_exp.mpr hlog
        _ = p := by
          dsimp [p]
          rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
          congr 1
          ring
    have hp : 0 < p :=
      Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) _
    have hprod : 1 ≤ p * μ :=
      (div_le_iff₀ hμpos).mp hdiv
    have hμlower : 1 / p ≤ μ := by
      apply (div_le_iff₀ hp).2
      simpa [mul_comm] using hprod
    have ha : 0 ≤ a :=
      (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) _).le
    have hquot :
        a / p =
          Real.exp
            (((s - u) * (visibleHorizon j : ℝ)) * Real.log 2) := by
      dsimp [a, p]
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2),
        Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2),
        ← Real.exp_sub]
      congr 1
      ring
    have hmul : a / p ≤ a * μ := by
      calc
        a / p = a * (1 / p) := by ring
        _ ≤ a * μ := mul_le_mul_of_nonneg_left hμlower ha
    unfold gale
    rw [prefix_length]
    change
      Real.exp (((s - u) * (visibleHorizon j : ℝ)) * Real.log 2) ≤
        a * μ
    calc
      Real.exp (((s - u) * (visibleHorizon j : ℝ)) * Real.log 2) =
          a / p := hquot.symm
      _ ≤ a * μ := hmul
  intro B
  obtain ⟨J, hJ⟩ :=
    (Filter.tendsto_atTop_atTop.mp hpow) B
  have hgood : ∀ᶠ j : ℕ in atTop,
      (logBits
        (1 / G.wordMass
          (prefixList visibleWitnessTape (visibleHorizon j))) <
          u * (visibleHorizon j : ℝ)) ∧ J ≤ j := by
    filter_upwards [hcostBound, eventually_ge_atTop J] with j hc hj
    exact ⟨hc, hj⟩
  obtain ⟨j, hjgood⟩ := hgood.exists
  rcases hjgood with ⟨hc, hj⟩
  refine ⟨visibleHorizon j, ?_⟩
  calc
    B ≤ Real.exp
        (((s - u) * (visibleHorizon j : ℝ)) * Real.log 2) :=
      hJ j hj
    _ ≤ gale G.wordMass s
        (prefixList visibleWitnessTape (visibleHorizon j)) :=
      hstageLower j hc

end Agafonov.Algthermo.Storage
