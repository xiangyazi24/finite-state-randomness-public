import Agafonov.Algthermo.QuotaReplayCompiler
import Agafonov.Algthermo.QuotaRankTests

/-!
# Quota selection preservation

Adaptive preservation uses replay groups. Autonomous preservation
uses finite affine macros and the normality of their selected rank
coordinates. Both use the same finite aligned run quota.
-/

namespace Agafonov.Algthermo

open Filter Topology
open scoped Classical
noncomputable section

/-- Clocked selectors preserve joint normality with the product head
bound, without invoking adaptive replay to establish autonomy. -/
theorem quotaClocked_preservation {b g r : ℕ} (hb : 2 ≤ b)
    (hg : 0 < g) {Q : Type}
    (R : SelectionRule b (g-1) Q) (hF : R.finiteFlags) (x : ℕ → Fin b)
    (hq : HasQuota (fun n => R.accepts (R.run x n).1 = true)) :
    R.clocked → JointNormal (g*r) x →
      JointNormal r (output x (fun n => R.accepts (R.run x n).1 = true)) := by
  classical
  intro hc hx
  obtain ⟨A,hA,S,hS,hclock⟩ := quotaFiniteSimulation R hF x hq
  letI : Fintype A := hA
  let P : ℕ → Prop := fun n => R.accepts (R.run x n).1 = true
  let P' : ℕ → Prop := fun n => S.accepts (S.run x n).1 = true
  have he : P'=P := by
    funext n
    exact congrArg (fun v : Bool => v = true) (hS n).1
  have hq' : HasQuota P' := by rw [he]; exact hq
  have hc' : S.clocked := hclock hc
  change JointNormal r (output x P)
  rw [← he]
  intro s hs hsr a ha hstrict c w _hw
  have hheads : s*((g-1)+1) ≤ g*r := by
    rw [Nat.sub_add_cancel (show 1 ≤ g by omega)]
    calc
      s*g ≤ r*g := Nat.mul_le_mul_right g hsr
      _=g*r := Nat.mul_comm _ _
  obtain ⟨K,base,hK,I,hI,e,slot,hslot,C,hC,hmacro⟩ :=
    quotaClocked_macroNormal hb S x hc' hq' hx a ha hstrict hs hheads
  letI : Fintype I := hI
  exact quotaMacro_rankTest (by omega) (output x P') a ha K base hK
    e C hC slot hslot hmacro c w

/-- Run-wise positive aligned quotas preserve both adaptive levels,
and preserve joint affine normality under autonomous movement. -/
theorem quotaSelection : QuotaSelectionStatement := by
  intro b g r hb hg hr Q _ R hF x P hq
  obtain ⟨hD,hR⟩ := quotaAdaptivePreservation hb hg hr R hF x hq
  exact ⟨hD,hR,quotaClocked_preservation hb hg R hF x hq⟩

end
end Agafonov.Algthermo

#check (Agafonov.Algthermo.quotaSelection : Agafonov.Algthermo.QuotaSelectionStatement)
#print axioms Agafonov.Algthermo.quotaClocked_preservation
#print axioms Agafonov.Algthermo.quotaSelection
