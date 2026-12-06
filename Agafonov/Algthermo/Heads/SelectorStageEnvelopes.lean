module
public import Agafonov.Algthermo.Heads.SelectorStageSummability
@[expose] public section

/-!
# Polynomial interface envelopes for a geometric stage

The fixed interfaces of *Selection-based multi-head Kamae–Weiss*
(§3.14.14–15) have polynomial cardinalities in the stage horizon.
These inequalities bound their union costs by powers of the
square-root stage width.
-/

namespace Agafonov.Algthermo.Heads

open Filter Topology
open scoped Classical ENNReal

/-- The hidden source hole width is a fixed multiple of the
physical block length plus one. -/
def selectorPhysicalSourceWidth (D j : ℕ) : ℕ := D*(selectorPhysicalStageLength j+1)

/-- Bounds for every factor in the finite-interface union. -/
theorem selectorStage_envelopes (b B C j : ℕ) (hb : 2 ≤ b) :
    let z := selectorPhysicalStageRoot b j
    let W := corridorStageWidth (b^2) (j+1)
    let H := corridorStageStart (b^2) (j+1)+W
    let O := corridorStageStart (b^2) (j+2)
    H+2 ≤ (b^2+3)*z^2 ∧ O+1 ≤ (b^4+1)*z^2 ∧
      2*selectorPhysicalStageRadius C b j+1 ≤ (2*C+1)*z^2 ∧
      selectorPhysicalStageStride j*B ≤ B*z^14 ∧
      4*(W+1) ≤ 8*z^2 := by
  intro z W H O
  have hz : 1 ≤ z := (by omega : 1 ≤ j+1).trans (selectorStageIndex_le_root b j hb)
  have hz' : 1 ≤ z^2 := by simpa using Nat.pow_le_pow_left hz 2
  have hw : W = z^2 := selectorPhysicalStageWidth_eq b j
  have ha : corridorStageStart (b^2) (j+1) = b^2*W := by
    unfold W corridorStageStart corridorStageWidth
    rw [pow_succ']
  have hO : O = b^4*z^2 := by
    unfold O corridorStageStart
    rw [show j+2+1 = (j+1)+2 by omega,pow_add,← show W = (b^2)^(j+1) from rfl,hw,← pow_mul]
    norm_num
    ring
  have hr := selectorStageIndex_le_root b j hb
  refine ⟨?_,?_,?_,?_,?_⟩
  · rw [show H = b^2*W+W by unfold H; rw [ha],hw,Nat.add_mul]
    nlinarith only [hz']
  · rw [hO,Nat.add_mul,one_mul]
    omega
  · have H' := Nat.mul_le_mul_right (C*z) hr
    unfold selectorPhysicalStageRadius
    change 2*(C*(j+1)*z)+1 ≤ _
    nlinarith only [H',hz']
  · unfold selectorPhysicalStageStride
    rw [mul_comm B]
    exact Nat.mul_le_mul_right B (Nat.pow_le_pow_left hr _)
  · rw [hw]
    omega

/-- The quadratic block length, fixed access prefix, and minimum
clock cap all fit eventually in a geometric stage. -/
theorem selectorStage_eventually_large (b U H₀ n₀ : ℕ) (hb : 2 ≤ b) :
    ∀ᶠ j : ℕ in atTop,
      U ≤ corridorStageStart (b^2) j+corridorStageWidth (b^2) j ∧
      H₀ ≤ corridorStageWidth (b^2) (j+1) ∧ n₀ ≤ selectorPhysicalStageLength j ∧
      8*(selectorPhysicalStageLength j+1) ≤ corridorStageWidth (b^2) (j+1) := by
  have hroot : Tendsto (selectorPhysicalStageRoot b) atTop atTop := by
    have H : StrictMono (selectorPhysicalStageRoot b) := by
      intro i j hij
      exact pow_right_strictMono₀ (by omega : 1 < b) (by omega : i+1 < j+1)
    exact H.tendsto_atTop
  have hL : Tendsto selectorPhysicalStageLength atTop atTop := by
    apply tendsto_atTop.2
    intro a
    filter_upwards [eventually_ge_atTop a] with j hj
    exact hj.trans (by unfold selectorPhysicalStageLength; nlinarith)
  filter_upwards [hroot.eventually (eventually_ge_atTop (max U H₀)),hL.eventually (eventually_ge_atTop n₀),
    (tendsto_order.1 (selectorStage_poly_div_root_zero b 2 hb)).2 (1/16) (by norm_num)]
    with j hj hn hj'
  let z := selectorPhysicalStageRoot b j
  change max U H₀ ≤ z at hj
  have hz : 1 ≤ z := (by omega : 1 ≤ j+1).trans (selectorStageIndex_le_root b j hb)
  have hpow : z ≤ z^2 := by nlinarith
  have hstart : corridorStageStart (b^2) j = z^2 := by
    unfold corridorStageStart z selectorPhysicalStageRoot
    rw [← pow_mul,← pow_mul,mul_comm]
  have hsmall := (div_lt_iff₀ (by positivity : (0 : ℝ) < (z : ℝ))).mp hj'
  have hsmall' : 16*selectorPhysicalStageLength j ≤ z := by
    have H : (16 : ℝ)*(selectorPhysicalStageLength j : ℝ) ≤ z := by
      unfold selectorPhysicalStageLength
      push_cast
      linarith only [hsmall]
    exact_mod_cast H
  have hLpos : 1 ≤ selectorPhysicalStageLength j := by
    unfold selectorPhysicalStageLength
    have h : 0 < (j+1)^2 := by positivity
    omega
  have hU : U ≤ z := (le_max_left U H₀).trans hj
  have hH : H₀ ≤ z := (le_max_right U H₀).trans hj
  have hcharge : 8*(selectorPhysicalStageLength j+1) ≤ z := by omega
  rw [selectorPhysicalStageWidth_eq,hstart]
  change U ≤ z^2+corridorStageWidth (b^2) j ∧ H₀ ≤ z^2 ∧ n₀ ≤ selectorPhysicalStageLength j ∧
    8*(selectorPhysicalStageLength j+1) ≤ z^2
  exact ⟨(hU.trans hpow).trans (Nat.le_add_right _ _),hH.trans hpow,hn,hcharge.trans hpow⟩

end Agafonov.Algthermo.Heads
