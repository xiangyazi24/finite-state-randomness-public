import Agafonov.Algthermo.ReturnChannels
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Tactic.Ring

/-!
# Finite channel moments and bounded tilting

A shared deficit event provides a common covariance direction for
the centered channel energies. A bounded change of density then
lowers all their means, using a second moment of each energy and
a fourth moment of the common test.
-/

namespace Agafonov.Algthermo

open scoped BigOperators Classical
noncomputable section

/-- Integration against a finite real mass. -/
def channelMoment {Ω : Type*} [Fintype Ω]
    (μ X : Ω → ℝ) : ℝ :=
  ∑ ω, μ ω * X ω

private theorem channelMoment_const {Ω : Type*} [Fintype Ω]
    (μ : Ω → ℝ) (hmass : (∑ ω, μ ω) = 1) (a : ℝ) :
    channelMoment μ (fun _ => a) = a := by
  unfold channelMoment
  rw [← Finset.sum_mul, hmass, one_mul]

private theorem channelMoment_sub {Ω : Type*} [Fintype Ω]
    (μ X Y : Ω → ℝ) :
    channelMoment μ (fun ω => X ω - Y ω) =
      channelMoment μ X - channelMoment μ Y := by
  unfold channelMoment
  simp_rw [mul_sub]
  rw [Finset.sum_sub_distrib]

private theorem channelMoment_scale {Ω : Type*} [Fintype Ω]
    (μ X : Ω → ℝ) (a : ℝ) :
    channelMoment μ (fun ω => a * X ω) = a * channelMoment μ X := by
  unfold channelMoment
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro ω _
  ring

private theorem channelMoment_div {Ω : Type*} [Fintype Ω]
    (μ X : Ω → ℝ) (a : ℝ) :
    channelMoment μ (fun ω => X ω / a) = channelMoment μ X / a := by
  unfold channelMoment
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro ω _
  exact (mul_div_assoc _ _ _).symm

private theorem channelMoment_sum {Ω J : Type*} [Fintype Ω] [Fintype J]
    (μ : Ω → ℝ) (X : J → Ω → ℝ) :
    channelMoment μ (fun ω => ∑ j, X j ω) =
      ∑ j, channelMoment μ (X j) := by
  unfold channelMoment
  simp_rw [Finset.mul_sum]
  exact Finset.sum_comm

private theorem channelMoment_mono {Ω : Type*} [Fintype Ω]
    (μ : Ω → ℝ) (hμ : ∀ ω, 0 ≤ μ ω) {X Y : Ω → ℝ}
    (h : ∀ ω, X ω ≤ Y ω) : channelMoment μ X ≤ channelMoment μ Y :=
  Finset.sum_le_sum (fun ω _ => mul_le_mul_of_nonneg_left (h ω) (hμ ω))

private theorem channelMoment_nonneg {Ω : Type*} [Fintype Ω]
    (μ : Ω → ℝ) (hμ : ∀ ω, 0 ≤ μ ω) (X : Ω → ℝ)
    (hX : ∀ ω, 0 ≤ X ω) : 0 ≤ channelMoment μ X :=
  Finset.sum_nonneg (fun ω _ => mul_nonneg (hμ ω) (hX ω))

/-- Weighted Cauchy--Schwarz, allowing zero-mass outcomes. -/
theorem channelMoment_cauchySchwarz {Ω : Type*} [Fintype Ω]
    (μ X Y : Ω → ℝ) (hμ : ∀ ω, 0 ≤ μ ω) :
    (channelMoment μ (fun ω => X ω * Y ω))^2 ≤
      channelMoment μ (fun ω => (X ω)^2) *
        channelMoment μ (fun ω => (Y ω)^2) := by
  have hcross :
      (∑ ω, (Real.sqrt (μ ω) * X ω) * (Real.sqrt (μ ω) * Y ω)) =
        channelMoment μ (fun ω => X ω * Y ω) := by
    unfold channelMoment
    apply Finset.sum_congr rfl
    intro ω _
    calc
      _ = (Real.sqrt (μ ω))^2 * (X ω * Y ω) := by ring
      _ = _ := by rw [Real.sq_sqrt (hμ ω)]
  have hsquare (W : Ω → ℝ) :
      (∑ ω, (Real.sqrt (μ ω) * W ω)^2) =
        channelMoment μ (fun ω => (W ω)^2) := by
    unfold channelMoment
    apply Finset.sum_congr rfl
    intro ω _
    rw [mul_pow, Real.sq_sqrt (hμ ω)]
  have H := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset Ω)
    (fun ω => Real.sqrt (μ ω) * X ω)
    (fun ω => Real.sqrt (μ ω) * Y ω)
  rw [hcross, hsquare X, hsquare Y] at H
  exact H

/-- A centered count of the common exceptional word, with negative
sign, correlates positively with every centered energy for which
the conditional deficit estimate holds at each window. -/
theorem channelMoment_deficitCount {Ω J : Type*} [Fintype Ω] [Fintype J]
    (μ X : Ω → ℝ) (E : J → Ω → Prop) (p c : ℝ)
    (hmass : (∑ ω, μ ω) = 1)
    (hmean : channelMoment μ X = 0)
    (hp : ∀ j, channelMoment μ (fun ω => if E j ω then 1 else 0) = p)
    (hdef : ∀ j, channelMoment μ (fun ω => X ω * (if E j ω then 1 else 0)) ≤ -c) :
    let Z := fun ω => ∑ j : J, (p - (if E j ω then 1 else 0 : ℝ))
    channelMoment μ Z = 0 ∧
      (Fintype.card J : ℝ) * c ≤ channelMoment μ (fun ω => X ω * Z ω) := by
  classical
  let Z := fun ω => ∑ j : J, (p - (if E j ω then 1 else 0 : ℝ))
  change channelMoment μ Z = 0 ∧
    (Fintype.card J : ℝ) * c ≤ channelMoment μ (fun ω => X ω * Z ω)
  constructor
  · change channelMoment μ
      (fun ω => ∑ j : J, (p - (if E j ω then 1 else 0 : ℝ))) = 0
    rw [channelMoment_sum]
    apply Finset.sum_eq_zero
    intro j _
    rw [channelMoment_sub, channelMoment_const μ hmass, hp j, sub_self]
  · have hrow (j : J) :
        c ≤ channelMoment μ (fun ω => X ω * (p - (if E j ω then 1 else 0))) := by
      have H :
          channelMoment μ (fun ω => X ω * (p - (if E j ω then 1 else 0))) =
            p * channelMoment μ X -
              channelMoment μ (fun ω => X ω * (if E j ω then 1 else 0)) := by
        calc
          _ = channelMoment μ
              (fun ω => p * X ω - X ω * (if E j ω then 1 else 0)) := by
            apply congrArg (channelMoment μ)
            funext ω
            ring
          _ = _ := by rw [channelMoment_sub, channelMoment_scale]
      rw [H, hmean, mul_zero, zero_sub]
      simpa only [neg_neg] using neg_le_neg (hdef j)
    calc
      _ = ∑ _j : J, c := by simp
      _ ≤ ∑ j : J, channelMoment μ
          (fun ω => X ω * (p - (if E j ω then 1 else 0))) :=
        Finset.sum_le_sum (fun j _ => hrow j)
      _ = channelMoment μ
          (fun ω => ∑ j : J, X ω * (p - (if E j ω then 1 else 0))) :=
        (channelMoment_sum μ _).symm
      _ = _ := by
        apply congrArg (channelMoment μ)
        funext ω
        exact (Finset.mul_sum _ _ _).symm

/-- Keep a test on the bounded central region and discard its tails. -/
def channelCut (T z : ℝ) : ℝ :=
  if |z| ≤ T then z else 0

theorem channelCut_abs (T z : ℝ) (hT : 0 ≤ T) : |channelCut T z| ≤ T := by
  by_cases h : |z| ≤ T
  · rw [channelCut, if_pos h]
    exact h
  · rw [channelCut, if_neg h, abs_zero]
    exact hT

/-- Truncation retains at least half the prescribed positive
correlation when the energy second moment and test fourth moment
satisfy the indicated cutoff bound. -/
theorem channelMoment_cutCorrelation {Ω : Type*} [Fintype Ω]
    (μ X Z : Ω → ℝ) (V K δ T : ℝ)
    (hμ : ∀ ω, 0 ≤ μ ω) (hV : 0 ≤ V) (hδ : 0 < δ) (hT : 0 < T)
    (hX : channelMoment μ (fun ω => (X ω)^2) ≤ V)
    (hZ : channelMoment μ (fun ω => (Z ω)^4) ≤ K)
    (hc : δ ≤ channelMoment μ (fun ω => X ω * Z ω))
    (hsize : V * K ≤ (δ/2)^2 * T^2) :
    δ/2 ≤ channelMoment μ (fun ω => X ω * channelCut T (Z ω)) := by
  let U : Ω → ℝ := fun ω => channelCut T (Z ω)
  let R : Ω → ℝ := fun ω => Z ω - U ω
  have hpoint (ω : Ω) : T^2 * (R ω)^2 ≤ (Z ω)^4 := by
    by_cases h : |Z ω| ≤ T
    · have he : R ω = 0 := by
        change Z ω - channelCut T (Z ω) = 0
        rw [channelCut, if_pos h, sub_self]
      rw [he, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero]
      positivity
    · have he : R ω = Z ω := by
        change Z ω - channelCut T (Z ω) = Z ω
        rw [channelCut, if_neg h, sub_zero]
      have hs : T^2 ≤ (Z ω)^2 := by
        rw [← sq_abs (Z ω)]
        exact pow_le_pow_left₀ hT.le (lt_of_not_ge h).le 2
      rw [he]
      calc
        _ ≤ (Z ω)^2 * (Z ω)^2 := mul_le_mul_of_nonneg_right hs (sq_nonneg _)
        _ = _ := by ring
  have hR : T^2 * channelMoment μ (fun ω => (R ω)^2) ≤ K := by
    rw [← channelMoment_scale]
    exact (channelMoment_mono μ hμ hpoint).trans hZ
  have hRnon : 0 ≤ channelMoment μ (fun ω => (R ω)^2) :=
    channelMoment_nonneg μ hμ _ (fun ω => sq_nonneg (R ω))
  have hTpos : 0 < T^2 := sq_pos_of_pos hT
  have hcs := channelMoment_cauchySchwarz μ X R hμ
  have hsq :
      (channelMoment μ (fun ω => X ω * R ω))^2 * T^2 ≤ (δ/2)^2 * T^2 := by
    calc
      _ ≤ (channelMoment μ (fun ω => (X ω)^2) *
          channelMoment μ (fun ω => (R ω)^2)) * T^2 :=
        mul_le_mul_of_nonneg_right hcs hTpos.le
      _ = channelMoment μ (fun ω => (X ω)^2) *
          (T^2 * channelMoment μ (fun ω => (R ω)^2)) := by ring
      _ ≤ V * K := mul_le_mul hX hR (mul_nonneg hTpos.le hRnon) hV
      _ ≤ _ := hsize
  have herr : channelMoment μ (fun ω => X ω * R ω) ≤ δ/2 :=
    le_of_sq_le_sq (le_of_mul_le_mul_right hsq hTpos) (half_pos hδ).le
  have hsplit : channelMoment μ (fun ω => X ω * R ω) =
      channelMoment μ (fun ω => X ω * Z ω) -
        channelMoment μ (fun ω => X ω * U ω) := by
    change channelMoment μ (fun ω => X ω * (Z ω - U ω)) = _
    simp_rw [mul_sub]
    exact channelMoment_sub μ _ _
  calc
    δ/2 = δ - δ/2 := by ring
    _ ≤ channelMoment μ (fun ω => X ω * Z ω) -
        channelMoment μ (fun ω => X ω * R ω) := sub_le_sub hc herr
    _ = _ := by rw [hsplit]; ring

/-- The cutoff can be chosen solely in terms of uniform moment
bounds and a positive correlation margin. -/
theorem exists_channelCutoff (V K δ : ℝ) (hδ : 0 < δ) :
    ∃ T : ℝ, 0 < T ∧ V * K ≤ (δ/2)^2 * T^2 := by
  let T := max 1 (V*K/(δ/2)^2)
  have hhalf : 0 < δ/2 := half_pos hδ
  have hT₁ : 1 ≤ T := le_max_left _ _
  have hT : 0 < T := zero_lt_one.trans_le hT₁
  have H : V*K ≤ T*(δ/2)^2 :=
    (div_le_iff₀ (sq_pos_of_pos hhalf)).mp (le_max_right _ _)
  have hpow : T ≤ T^2 := by
    calc
      T = T*1 := (mul_one T).symm
      _ ≤ T*T := mul_le_mul_of_nonneg_left hT₁ hT.le
      _ = T^2 := (pow_two T).symm
  refine ⟨T, hT, ?_⟩
  calc
    _ ≤ T*(δ/2)^2 := H
    _ = (δ/2)^2*T := mul_comm _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left hpow (sq_nonneg _)

/-- One bounded density lowers every centered channel mean.
The same test and cutoff are used for all channels. -/
theorem channelMoment_commonTilt {Ω I : Type*} [Fintype Ω]
    (μ Z : Ω → ℝ) (X : I → Ω → ℝ) (V K δ T : ℝ)
    (hμ : ∀ ω, 0 ≤ μ ω) (hmass : (∑ ω, μ ω) = 1)
    (hV : 0 ≤ V) (hδ : 0 < δ) (hT : 0 < T)
    (hmean : ∀ i, channelMoment μ (X i) = 0)
    (hX : ∀ i, channelMoment μ (fun ω => (X i ω)^2) ≤ V)
    (hZ : channelMoment μ (fun ω => (Z ω)^4) ≤ K)
    (hc : ∀ i, δ ≤ channelMoment μ (fun ω => X i ω * Z ω))
    (hsize : V*K ≤ (δ/2)^2*T^2) :
    ∃ ρ : Ω → ℝ, (∀ ω, 1/2 ≤ ρ ω ∧ ρ ω ≤ 3/2) ∧
      channelMoment μ ρ = 1 ∧
      ∀ i, channelMoment μ (fun ω => ρ ω * X i ω) ≤ -(δ/2/(4*T)) := by
  let U : Ω → ℝ := fun ω => channelCut T (Z ω)
  let m := channelMoment μ U
  have hU (ω : Ω) : -T ≤ U ω ∧ U ω ≤ T :=
    abs_le.mp (channelCut_abs T (Z ω) hT.le)
  have hmlo : -T ≤ m := by
    calc
      _ = channelMoment μ (fun _ => -T) := (channelMoment_const μ hmass _).symm
      _ ≤ _ := channelMoment_mono μ hμ (fun ω => (hU ω).1)
  have hmhi : m ≤ T := by
    calc
      _ ≤ channelMoment μ (fun _ => T) := channelMoment_mono μ hμ (fun ω => (hU ω).2)
      _ = _ := channelMoment_const μ hmass _
  let ρ : Ω → ℝ := fun ω => 1 - (U ω - m)/(4*T)
  have hden : 0 < 4*T := mul_pos (by norm_num) hT
  refine ⟨ρ, ?_, ?_, ?_⟩
  · intro ω
    have hlo : -(1/2 : ℝ) ≤ (U ω - m)/(4*T) := by
      apply (le_div_iff₀ hden).mpr
      calc
        _ = -T-T := by ring
        _ ≤ _ := sub_le_sub (hU ω).1 hmhi
    have hhi : (U ω - m)/(4*T) ≤ 1/2 := by
      apply (div_le_iff₀ hden).mpr
      calc
        _ ≤ T-(-T) := sub_le_sub (hU ω).2 hmlo
        _ = _ := by ring
    constructor
    · change (1/2 : ℝ) ≤ 1-(U ω-m)/(4*T)
      calc
        _ = 1-1/2 := by norm_num
        _ ≤ _ := sub_le_sub_left hhi 1
    · change 1-(U ω-m)/(4*T) ≤ (3/2 : ℝ)
      calc
        _ ≤ 1-(-(1/2 : ℝ)) := sub_le_sub_left hlo 1
        _ = _ := by norm_num
  · change channelMoment μ (fun ω => 1 - (U ω-m)/(4*T)) = 1
    rw [channelMoment_sub, channelMoment_const μ hmass, channelMoment_div,
      channelMoment_sub, channelMoment_const μ hmass]
    change 1-(m-m)/(4*T) = 1
    rw [sub_self, zero_div, sub_zero]
  · intro i
    have hclip : δ/2 ≤ channelMoment μ (fun ω => X i ω * U ω) :=
      channelMoment_cutCorrelation μ (X i) Z V K δ T hμ hV hδ hT
        (hX i) hZ (hc i) hsize
    have he : channelMoment μ (fun ω => ρ ω * X i ω) =
        channelMoment μ (X i) -
          (channelMoment μ (fun ω => X i ω * U ω) -
            m * channelMoment μ (X i))/(4*T) := by
      calc
        _ = channelMoment μ
            (fun ω => X i ω - (X i ω * U ω - m * X i ω)/(4*T)) := by
          apply congrArg (channelMoment μ)
          funext ω
          dsimp only [ρ]
          ring
        _ = _ := by
          rw [channelMoment_sub, channelMoment_div, channelMoment_sub, channelMoment_scale]
    rw [he, hmean i, mul_zero, sub_zero, zero_sub]
    exact neg_le_neg (div_le_div_of_nonneg_right hclip hden.le)

/-- The log-density cost of the bounded tilt is at most log(3/2).
Only the normalized tilted mass and its pointwise density bounds
are used. -/
theorem channelMoment_tiltLogCost {Ω : Type*} [Fintype Ω]
    (μ ρ : Ω → ℝ) (hμ : ∀ ω, 0 ≤ μ ω)
    (hρ : ∀ ω, 1/2 ≤ ρ ω ∧ ρ ω ≤ 3/2)
    (hnorm : channelMoment μ ρ = 1) :
    (∑ ω, μ ω * ρ ω * Real.log (ρ ω)) ≤ Real.log (3/2 : ℝ) := by
  calc
    _ ≤ ∑ ω, (μ ω * ρ ω) * Real.log (3/2 : ℝ) := by
      apply Finset.sum_le_sum
      intro ω _
      have hp : 0 < ρ ω := (by norm_num : (0 : ℝ) < 1/2).trans_le (hρ ω).1
      exact mul_le_mul_of_nonneg_left (Real.log_le_log hp (hρ ω).2)
        (mul_nonneg (hμ ω) hp.le)
    _ = _ := by
      rw [← Finset.sum_mul]
      change channelMoment μ ρ * Real.log (3/2 : ℝ) = _
      rw [hnorm, one_mul]

end
end Agafonov.Algthermo

#print axioms Agafonov.Algthermo.channelMoment_cauchySchwarz
#print axioms Agafonov.Algthermo.channelMoment_deficitCount
#print axioms Agafonov.Algthermo.channelCut_abs
#print axioms Agafonov.Algthermo.channelMoment_cutCorrelation
#print axioms Agafonov.Algthermo.exists_channelCutoff
#print axioms Agafonov.Algthermo.channelMoment_commonTilt
#print axioms Agafonov.Algthermo.channelMoment_tiltLogCost
