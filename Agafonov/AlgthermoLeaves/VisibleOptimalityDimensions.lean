module
public import Agafonov.AlgthermoLeaves.VisibleOptimalityEntropy
public import Agafonov.AlgthermoLeaves.VisibleOptimalityMachine
public import Agafonov.AlgthermoLeaves.VisibleOptimalityFairClass
public import Agafonov.Algthermo.PushdownHalfBarrier
@[expose] public section

/-!
# Visible-class dimensions

The fair visible gambler makes every visible-class dimension finite.
The half-barrier supplies the universal lower bound; the macro gambler
supplies the sharp upper bound on the witness.
-/

namespace Agafonov.Algthermo.Storage

open Filter Topology

/-- Every visible class contains a finite-success exponent on every tape. -/
theorem visible_extendedDim_ne_top
    (action : Bit → StackAction) (x : Tape) :
    extendedDim false (visibleMasses action) x ≠ ⊤ := by
  let G : PushdownGambler := fairVisibleGambler action
  have hmem : G.wordMass ∈ visibleMasses action :=
    ⟨G, fairVisibleGambler_visible action, rfl⟩
  have hmass : G.wordMass = (fairPushdownGambler .early).wordMass := by
    funext w
    rw [fairVisibleGambler_wordMass, fairPushdown_mass]
    calc
      (1 / 2 : ℝ) ^ w.length = ((2 : ℝ) ^ w.length)⁻¹ := by
        rw [show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num, inv_pow]
      _ = (2 : ℝ) ^ (-(w.length : ℝ)) := by
        rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
          Real.rpow_natCast]
  have hwin : succeeds false G.wordMass 2 x := by
    simpa only [succeeds, hmass] using
      (fairPushdown_success .early x 2 (by norm_num) false)
  have hle : extendedDim false (visibleMasses action) x ≤ ENNReal.ofReal 2 := by
    unfold extendedDim
    exact sInf_le ⟨2, G.wordMass, hmem, by norm_num, hwin, rfl⟩
  exact ne_of_lt (hle.trans_lt (by simp))

/-- The half-barrier lower bound for every visible action class. -/
theorem visible_dimension_lower
    (action : Bit → StackAction) (x : Tape) :
    fsDim false x / 2 ≤ dimension false (visibleMasses action) x := by
  have hA : ∀ μ ∈ visibleMasses action, ∃ G : PushdownGambler, μ = G.wordMass := by
    intro μ hμ
    rcases hμ with ⟨G, _hvisible, rfl⟩
    exact ⟨G, rfl⟩
  have hbarrier :
      ENNReal.ofReal (fsDim false x) ≤
        2 * extendedDim false (visibleMasses action) x :=
    halfBarrier_holds.1 (visibleMasses action) hA x false
  have htop :
      (2 : ENNReal) * extendedDim false (visibleMasses action) x ≠ ⊤ :=
    ENNReal.mul_ne_top (by norm_num) (visible_extendedDim_ne_top action x)
  have hreal := (ENNReal.ofReal_le_iff_le_toReal htop).mp hbarrier
  have hreal' :
      fsDim false x ≤ 2 * dimension false (visibleMasses action) x := by
    simpa [dimension, ENNReal.toReal_mul] using hreal
  linarith

/-- Rational macro parameters yield visible success rates arbitrarily close to one sixth. -/
theorem visibleWitness_dimension_upper :
    dimension false (visibleMasses binaryAction) visibleWitnessTape ≤
      (1 / 6 : ℝ) := by
  let eps : ℕ → ℚ := fun n => (n + 2 : ℚ)⁻¹
  have heps : Tendsto (fun n : ℕ => (eps n : ℝ)) atTop (𝓝 0) := by
    have hnat : Tendsto (fun n : ℕ => ((n + 2 : ℕ) : ℝ)) atTop atTop :=
      (tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 2)
    simpa [eps, Function.comp_def] using tendsto_inv_atTop_zero.comp hnat
  have hinvC : ContinuousAt (fun x : ℝ => (1 - x)⁻¹) 0 := by
    have hsub : ContinuousAt (fun x : ℝ => 1 - x) 0 :=
      continuousAt_const.sub continuousAt_id
    exact hsub.inv₀ (by
      norm_num)
  have hinv : Tendsto (fun n : ℕ => (1 - (eps n : ℝ))⁻¹)
      atTop (𝓝 1) := by
    simpa only [Function.comp_def, sub_zero, inv_one] using hinvC.tendsto.comp heps
  have hlogC : ContinuousAt logBits 1 := by
    unfold logBits
    exact (Real.continuousAt_log (by positivity)).div_const (Real.log 2)
  have hlog : Tendsto
      (fun n : ℕ => logBits (1 / (1 - (eps n : ℝ))))
      atTop (𝓝 0) := by
    simpa only [Function.comp_def, logBits, one_div, Real.log_one, zero_div] using
      hlogC.tendsto.comp hinv
  have hrate : Tendsto (fun n : ℕ => visibleMacroRate (eps n))
      atTop (𝓝 (1 / 6 : ℝ)) := by
    have hone : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1) :=
      tendsto_const_nhds
    have h := (hone.add (hlog.const_mul 2)).div_const 6
    simpa [visibleMacroRate] using h
  apply le_of_forall_pos_le_add
  intro δ hδ
  have hsmall : ∀ᶠ n : ℕ in atTop,
      visibleMacroRate (eps n) < (1 / 6 : ℝ) + δ :=
    hrate.eventually
      (Iio_mem_nhds (show (1 / 6 : ℝ) < (1 / 6 : ℝ) + δ by linarith))
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hsmall
  have hεpos : 0 < eps N := by
    dsimp [eps]
    positivity
  have hεlt : eps N < 1 := by
    change ((N : ℚ) + 2)⁻¹ < 1
    rw [inv_eq_one_div]
    apply (div_lt_iff₀ (by positivity : (0 : ℚ) < (N : ℚ) + 2)).2
    have hN' : (1 : ℚ) < (N : ℚ) + 2 := by
      exact_mod_cast (show 1 < N + 2 by omega)
    nlinarith
  have hrateε : visibleMacroRate (eps N) < (1 / 6 : ℝ) + δ :=
    hN N le_rfl
  obtain ⟨G, hVisible, hpos, hcost⟩ :=
    exists_visibleMacroGambler_stageRate (eps N) hεpos hεlt
  have hsuccess : succeeds false G.wordMass ((1 / 6 : ℝ) + δ) visibleWitnessTape :=
    visibleMacroGambler_succeeds_of_stageRate
      (eps N) hεpos hεlt G hpos hcost ((1 / 6 : ℝ) + δ) hrateε
  have hmem : G.wordMass ∈ visibleMasses binaryAction :=
    ⟨G, hVisible, rfl⟩
  have hle :
      extendedDim false (visibleMasses binaryAction) visibleWitnessTape ≤
        ENNReal.ofReal ((1 / 6 : ℝ) + δ) := by
    unfold extendedDim
    exact sInf_le
      ⟨(1 / 6 : ℝ) + δ, G.wordMass, hmem, by positivity, hsuccess, rfl⟩
  have hfinite : ENNReal.ofReal ((1 / 6 : ℝ) + δ) ≠ ⊤ := by
    simp
  have hreal := ENNReal.toReal_mono hfinite hle
  have hcast :
      (ENNReal.ofReal ((1 / 6 : ℝ) + δ)).toReal = (1 / 6 : ℝ) + δ :=
    ENNReal.toReal_ofReal (by positivity)
  change
    (extendedDim false (visibleMasses binaryAction) visibleWitnessTape).toReal ≤
      (1 / 6 : ℝ) + δ
  rw [hcast] at hreal
  exact hreal

/-- The witness has the exact ordinary finite-state dimension. -/
theorem visibleWitness_fsDim_eq :
    fsDim false visibleWitnessTape = (1 / 3 : ℝ) := by
  apply le_antisymm
  · have hbarrier :=
      visible_dimension_lower binaryAction visibleWitnessTape
    have hupper := visibleWitness_dimension_upper
    linarith
  · exact visibleWitness_fsDim_lower

/-- The witness has the exact binary-visible ordinary dimension. -/
theorem visibleWitness_visibleDim_eq :
    dimension false (visibleMasses binaryAction) visibleWitnessTape =
      (1 / 6 : ℝ) := by
  apply le_antisymm
  · exact visibleWitness_dimension_upper
  · have h := visible_dimension_lower binaryAction visibleWitnessTape
    rw [visibleWitness_fsDim_eq] at h
    norm_num at h ⊢
    exact h

end Agafonov.Algthermo.Storage
